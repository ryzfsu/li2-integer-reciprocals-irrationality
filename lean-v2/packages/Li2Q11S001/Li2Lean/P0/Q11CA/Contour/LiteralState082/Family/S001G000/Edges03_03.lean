/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G000.Coordinates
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
def q11EdgeS001G000082P03U : Rat := ((556453598439730967079 : Rat) / 312801730598902261250)
def q11EdgeS001G000082P03LogArgument : Rat := ((310135077664557658078723086392232581792241 : Rat) / 97844922665668227198507843530363251562500)
def q11EdgeS001G000082P03AtanArgument : Rat := ((185484532813243655693 : Rat) / 7412230493750000000)
theorem q11EdgeS001G000082P03U_exact : q11EdgeS001G000082X - pinnedEdge 3 = q11EdgeS001G000082P03U := by
  have hBridge1 : q11EdgeS001G000082X = N3.frac (3007818720256179521441) (1251206922395609045000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (312801730598902261250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007818720256179521441 : Int) * 32 - (20 : Int) * 1251206922395609045000) * (312801730598902261250 : Int) = (556453598439730967079 : Int) * 1251206922395609045000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G000082X - pinnedEdge 3) = N3.frac (556453598439730967079) (312801730598902261250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G000082P03U = N3.frac (556453598439730967079) (312801730598902261250) := rfl
  have hInt9 : (312801730598902261250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (312801730598902261250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (556453598439730967079 : Int) * 312801730598902261250 = (556453598439730967079 : Int) * 312801730598902261250 := rfl
  have hBridge12 : (q11EdgeS001G000082X - pinnedEdge 3) = q11EdgeS001G000082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G000082P03LogArgument_exact : q11EdgeS001G000082P03U ^ 2 + q11EdgeS001G000082Y ^ 2 = q11EdgeS001G000082P03LogArgument := by
  have hBridge1 : q11EdgeS001G000082P03U = N3.frac (556453598439730967079) (312801730598902261250) := rfl
  have hInt2 : (312801730598902261250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (312801730598902261250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (97844922665668227198507843530363251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (556453598439730967079 : Int) * (556453598439730967079 : Int) * (97844922665668227198507843530363251562500 : Int) = (309640607216525361759621523892232581792241 : Int) * 312801730598902261250 * 312801730598902261250 := rfl
  have hBridge6 : (q11EdgeS001G000082P03U * q11EdgeS001G000082P03U) = N3.frac (309640607216525361759621523892232581792241) (97844922665668227198507843530363251562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P03U ^ 2) = (q11EdgeS001G000082P03U * q11EdgeS001G000082P03U) := pow_two q11EdgeS001G000082P03U
  have hBridge8 : (q11EdgeS001G000082P03U ^ 2) = N3.frac (309640607216525361759621523892232581792241) (97844922665668227198507843530363251562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082Y = N3.frac (17789353185000000) (250241384479121809) := rfl
  have hInt10 : (250241384479121809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250241384479121809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62620750506027665407045019859432481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17789353185000000 : Int) * (17789353185000000 : Int) * (62620750506027665407045019859432481 : Int) = (316461086740669644225000000000000 : Int) * 250241384479121809 * 250241384479121809 := rfl
  have hBridge14 : (q11EdgeS001G000082Y * q11EdgeS001G000082Y) = N3.frac (316461086740669644225000000000000) (62620750506027665407045019859432481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G000082Y ^ 2) = (q11EdgeS001G000082Y * q11EdgeS001G000082Y) := pow_two q11EdgeS001G000082Y
  have hBridge16 : (q11EdgeS001G000082Y ^ 2) = N3.frac (316461086740669644225000000000000) (62620750506027665407045019859432481) := hBridge15.trans hBridge14
  have hInt17 : (97844922665668227198507843530363251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62620750506027665407045019859432481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (97844922665668227198507843530363251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((309640607216525361759621523892232581792241 : Int) * 62620750506027665407045019859432481 + (316461086740669644225000000000000 : Int) * 97844922665668227198507843530363251562500) * (97844922665668227198507843530363251562500 : Int) = (310135077664557658078723086392232581792241 : Int) * 97844922665668227198507843530363251562500 * 62620750506027665407045019859432481 := rfl
  have hBridge21 : ((q11EdgeS001G000082P03U ^ 2) + (q11EdgeS001G000082Y ^ 2)) = N3.frac (310135077664557658078723086392232581792241) (97844922665668227198507843530363251562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G000082P03LogArgument = N3.frac (310135077664557658078723086392232581792241) (97844922665668227198507843530363251562500) := rfl
  have hInt23 : (97844922665668227198507843530363251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97844922665668227198507843530363251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (310135077664557658078723086392232581792241 : Int) * 97844922665668227198507843530363251562500 = (310135077664557658078723086392232581792241 : Int) * 97844922665668227198507843530363251562500 := rfl
  have hBridge26 : ((q11EdgeS001G000082P03U ^ 2) + (q11EdgeS001G000082Y ^ 2)) = q11EdgeS001G000082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G000082P03AtanArgument_exact : q11EdgeS001G000082P03U / q11EdgeS001G000082Y = q11EdgeS001G000082P03AtanArgument := by
  have hBridge1 : q11EdgeS001G000082P03U = N3.frac (556453598439730967079) (312801730598902261250) := rfl
  have hBridge2 : q11EdgeS001G000082Y = N3.frac (17789353185000000) (250241384479121809) := rfl
  have hInt3 : (312801730598902261250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250241384479121809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7412230493750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (17789353185000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (556453598439730967079 : Int) * 250241384479121809 * (7412230493750000000 : Int) = (185484532813243655693 : Int) * 312801730598902261250 * (17789353185000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G000082P03U / q11EdgeS001G000082Y) = N3.frac (185484532813243655693) (7412230493750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G000082P03AtanArgument = N3.frac (185484532813243655693) (7412230493750000000) := rfl
  have hInt10 : (7412230493750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7412230493750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (185484532813243655693 : Int) * 7412230493750000000 = (185484532813243655693 : Int) * 7412230493750000000 := rfl
  have hBridge13 : (q11EdgeS001G000082P03U / q11EdgeS001G000082Y) = q11EdgeS001G000082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G000082P03LogK : Int := 2
def q11EdgeS001G000082P03LogDown : Rat := ((217817334553 : Rat) / 274877906944)
def q11EdgeS001G000082P03LogUp : Rat := ((871269338213 : Rat) / 1099511627776)
def q11EdgeS001G000082P03LogY : Rat := ((-57060572391 : Rat) / 492695241497)
theorem q11EdgeS001G000082P03LogK_exact : logRed q11EdgeS001G000082P03LogArgument = q11EdgeS001G000082P03LogK := by
  have hBridge1 : q11EdgeS001G000082P03LogArgument = N3.frac (310135077664557658078723086392232581792241) (97844922665668227198507843530363251562500) := rfl
  have hInt2 : (97844922665668227198507843530363251562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-30734018008674239376083078489193691888639 : Int) * 310135077664557658078723086392232581792241 + (97416368702477145147273411606653645162116 : Int) * 97844922665668227198507843530363251562500 = 1 := rfl
  have hBridge4 : q11EdgeS001G000082P03LogArgument.num = (310135077664557658078723086392232581792241 : Int) ∧ q11EdgeS001G000082P03LogArgument.den = (97844922665668227198507843530363251562500 : Nat) := N3.canonical hInt2 (-30734018008674239376083078489193691888639) (97416368702477145147273411606653645162116) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 310135077664557658078723086392232581792241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (310135077664557658078723086392232581792241 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 310135077664557658078723086392232581792241 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 97844922665668227198507843530363251562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (97844922665668227198507843530363251562500 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 97844922665668227198507843530363251562500 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (97844922665668227198507843530363251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (195689845331336454397015687060726503125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (310135077664557658078723086392232581792241 : Int) * 1 * (195689845331336454397015687060726503125000 : Int) = (310135077664557658078723086392232581792241 : Int) * 97844922665668227198507843530363251562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G000082P03LogArgument / pow2z (1 : Int)) = N3.frac (310135077664557658078723086392232581792241) (195689845331336454397015687060726503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (195689845331336454397015687060726503125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195689845331336454397015687060726503124999 rfl
  have hInt41 : (4 : Int) * 195689845331336454397015687060726503125000 < (310135077664557658078723086392232581792241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 147645851668327156648106510933791732876722 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G000082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (137 : Int) - 136 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G000082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G000082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 310135077664557658078723086392232581792241 : Int) - (Nat.log2 97844922665668227198507843530363251562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G000082P03LogArgument (1) he hBridge42
theorem q11EdgeS001G000082P03LogDown_exact : rdn (q11EdgeS001G000082P03LogArgument / pow2z q11EdgeS001G000082P03LogK) = q11EdgeS001G000082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G000082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G000082P03LogK]
  have hBridge8 : pow2z q11EdgeS001G000082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082P03LogArgument = N3.frac (310135077664557658078723086392232581792241) (97844922665668227198507843530363251562500) := rfl
  have hInt10 : (97844922665668227198507843530363251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (391379690662672908794031374121453006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (310135077664557658078723086392232581792241 : Int) * 1 * (391379690662672908794031374121453006250000 : Int) = (310135077664557658078723086392232581792241 : Int) * 97844922665668227198507843530363251562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082P03LogArgument / pow2z q11EdgeS001G000082P03LogK) = N3.frac (310135077664557658078723086392232581792241) (391379690662672908794031374121453006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (391379690662672908794031374121453006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (871269338212 : Int) * 391379690662672908794031374121453006250000 ≤ (310135077664557658078723086392232581792241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 109670161146507124310977541874561531886016 rfl
  have hInt18 : (310135077664557658078723086392232581792241 : Int) * 1099511627776 < ((871269338212 : Int)+1) * 391379690662672908794031374121453006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 281709529516165784483053832246891474363983 rfl
  have hBridge19 : (rdn (q11EdgeS001G000082P03LogArgument / pow2z q11EdgeS001G000082P03LogK)) = N3.frac (871269338212) 1099511627776 := root129_rdn_cert (871269338212 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G000082P03LogDown = N3.frac (217817334553) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (871269338212 : Int) * 274877906944 = (217817334553 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G000082P03LogArgument / pow2z q11EdgeS001G000082P03LogK)) = q11EdgeS001G000082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G000082P03LogUp_exact : rup (q11EdgeS001G000082P03LogArgument / pow2z q11EdgeS001G000082P03LogK) = q11EdgeS001G000082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G000082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G000082P03LogK]
  have hBridge8 : pow2z q11EdgeS001G000082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082P03LogArgument = N3.frac (310135077664557658078723086392232581792241) (97844922665668227198507843530363251562500) := rfl
  have hInt10 : (97844922665668227198507843530363251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (391379690662672908794031374121453006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (310135077664557658078723086392232581792241 : Int) * 1 * (391379690662672908794031374121453006250000 : Int) = (310135077664557658078723086392232581792241 : Int) * 97844922665668227198507843530363251562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082P03LogArgument / pow2z q11EdgeS001G000082P03LogK) = N3.frac (310135077664557658078723086392232581792241) (391379690662672908794031374121453006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (391379690662672908794031374121453006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((871269338213 : Int)-1) * 391379690662672908794031374121453006250000 < (310135077664557658078723086392232581792241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 109670161146507124310977541874561531886015 rfl
  have hInt18 : (310135077664557658078723086392232581792241 : Int) * 1099511627776 ≤ (871269338213 : Int) * 391379690662672908794031374121453006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 281709529516165784483053832246891474363984 rfl
  have hBridge19 : (rup (q11EdgeS001G000082P03LogArgument / pow2z q11EdgeS001G000082P03LogK)) = N3.frac (871269338213) 1099511627776 := root129_rup_cert (871269338213 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G000082P03LogUp = N3.frac (871269338213) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (871269338213 : Int) * 1099511627776 = (871269338213 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G000082P03LogArgument / pow2z q11EdgeS001G000082P03LogK)) = q11EdgeS001G000082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G000082P03LogY_exact : logCoordinate q11EdgeS001G000082P03LogDown = q11EdgeS001G000082P03LogY := by
  have hBridge1 : q11EdgeS001G000082P03LogDown = N3.frac (217817334553) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((217817334553 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-57060572391 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS001G000082P03LogDown - (1 : Rat)) = N3.frac (-57060572391) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((217817334553 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (492695241497 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS001G000082P03LogDown + (1 : Rat)) = N3.frac (492695241497) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (492695241497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (492695241497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-57060572391 : Int) * 274877906944 * (492695241497 : Int) = (-57060572391 : Int) * 274877906944 * (492695241497 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G000082P03LogDown - (1 : Rat)) / (q11EdgeS001G000082P03LogDown + (1 : Rat))) = N3.frac (-57060572391) (492695241497) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G000082P03LogDown = ((q11EdgeS001G000082P03LogDown - (1 : Rat)) / (q11EdgeS001G000082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G000082P03LogDown = N3.frac (-57060572391) (492695241497) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G000082P03LogY = N3.frac (-57060572391) (492695241497) := rfl
  have hInt23 : (492695241497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (492695241497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-57060572391 : Int) * 492695241497 = (-57060572391 : Int) * 492695241497 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G000082P03LogDown = q11EdgeS001G000082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G000082P03LogH0 : Rat := ((325984890581996676445464907484913472883828375257492890462406736435605597302755784186943411054633762496682492852364899148 : Rat) / 324522197275429728836383367618897676549821351120276188267249028969113689000197784960312317894282333796293601876992658865)
def q11EdgeS001G000082P03LogH1 : Rat := ((1347728092332480664935309846544367995918593474761030679956829692123318073057615525874675494047329 : Rat) / 4010596097528926295485258525160566816437209600750654861249717224423365772161864359005624089557955)
def q11EdgeS001G000082P03LogH2 : Rat := ((1112103844744048773798518685733170017931605406549124662303459623584973408 : Rat) / 5507201114115548875434856322821894917619381248127453885799949220582835665)
def q11EdgeS001G000082P03LogH3 : Rat := ((655031954378885935444808527856988019754103008855 : Rat) / 4537370012901947767506000638443030039494287192237)
def q11EdgeS001G000082P03LogH4 : Rat := ((2699537791225955621923028 : Rat) / 24032111498384927929299891)
def q11EdgeS001G000082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G000082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G000082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G000082P03LogP1 : Rat := ((3255908921588551456881 : Rat) / 242748600993787150801009)
def q11EdgeS001G000082P03LogP2 : Rat := ((10600942905679924119199182288198747602248161 : Rat) / 58926883284440880097480527771987403110315418081)
def q11EdgeS001G000082P03LogP3 : Rat := ((34515704583854126901753905698279704777930411170327041667453045841 : Rat) / 14304418478222204871259367072264662123686704540590789313766101871643729)
def q11EdgeS001G000082P03LogP4 : Rat := ((112379990489485512560188188327633141092564357509151385522930423912944129211381427881921 : Rat) / 3472377573618118004749141580225598975270311342641259620129625302531052616590358752385821722561)
def q11EdgeS001G000082P03LogP5 : Rat := ((365899013642752444171833894544210597338288462521206315951884197519966910700275673735779167503731638590948401 : Rat) / 842914798117999295678917837971162796233302210702016073421426049270425166234279960935876150374759308561801563316864049)
def q11EdgeS001G000082P03LogP6 : Rat := ((1191333862919888787524391280060824968916003524521698731209173909075246574921216015655168864066869799768227356563341364428047397281 : Rat) / 204616388000104859416737577962986180271717340954986698310845606815807665903577196065533931937592346953534047500119057751072378624048305025441)
theorem q11EdgeS001G000082P03LogH6_exact : hsum (q11EdgeS001G000082P03LogY ^ 2) 6 0 = q11EdgeS001G000082P03LogH6 := by
  have hBridge1 : q11EdgeS001G000082P03LogY = N3.frac (-57060572391) (492695241497) := rfl
  have hInt2 : (492695241497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (492695241497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (242748600993787150801009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57060572391 : Int) * (-57060572391 : Int) * (242748600993787150801009 : Int) = (3255908921588551456881 : Int) * 492695241497 * 492695241497 := rfl
  have hBridge6 : (q11EdgeS001G000082P03LogY * q11EdgeS001G000082P03LogY) = N3.frac (3255908921588551456881) (242748600993787150801009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P03LogY ^ 2) = (q11EdgeS001G000082P03LogY * q11EdgeS001G000082P03LogY) := pow_two q11EdgeS001G000082P03LogY
  have hBridge8 : (q11EdgeS001G000082P03LogY ^ 2) = N3.frac (3255908921588551456881) (242748600993787150801009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G000082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G000082P03LogH5_exact : hsum (q11EdgeS001G000082P03LogY ^ 2) 5 1 = q11EdgeS001G000082P03LogH5 := by
  have hBridge1 : q11EdgeS001G000082P03LogY = N3.frac (-57060572391) (492695241497) := rfl
  have hInt2 : (492695241497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (492695241497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (242748600993787150801009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57060572391 : Int) * (-57060572391 : Int) * (242748600993787150801009 : Int) = (3255908921588551456881 : Int) * 492695241497 * 492695241497 := rfl
  have hBridge6 : (q11EdgeS001G000082P03LogY * q11EdgeS001G000082P03LogY) = N3.frac (3255908921588551456881) (242748600993787150801009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P03LogY ^ 2) = (q11EdgeS001G000082P03LogY * q11EdgeS001G000082P03LogY) := pow_two q11EdgeS001G000082P03LogY
  have hBridge8 : (q11EdgeS001G000082P03LogY ^ 2) = N3.frac (3255908921588551456881) (242748600993787150801009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G000082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (242748600993787150801009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3255908921588551456881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 242748600993787150801009 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G000082P03LogY ^ 2) * q11EdgeS001G000082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G000082P03LogY ^ 2) * q11EdgeS001G000082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G000082P03LogY ^ 2) * q11EdgeS001G000082P03LogH6)) = q11EdgeS001G000082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G000082P03LogY ^ 2) 5 0 q11EdgeS001G000082P03LogH6 q11EdgeS001G000082P03LogH5 q11EdgeS001G000082P03LogH6_exact hBridge32
theorem q11EdgeS001G000082P03LogH4_exact : hsum (q11EdgeS001G000082P03LogY ^ 2) 4 2 = q11EdgeS001G000082P03LogH4 := by
  have hBridge1 : q11EdgeS001G000082P03LogY = N3.frac (-57060572391) (492695241497) := rfl
  have hInt2 : (492695241497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (492695241497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (242748600993787150801009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57060572391 : Int) * (-57060572391 : Int) * (242748600993787150801009 : Int) = (3255908921588551456881 : Int) * 492695241497 * 492695241497 := rfl
  have hBridge6 : (q11EdgeS001G000082P03LogY * q11EdgeS001G000082P03LogY) = N3.frac (3255908921588551456881) (242748600993787150801009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P03LogY ^ 2) = (q11EdgeS001G000082P03LogY * q11EdgeS001G000082P03LogY) := pow_two q11EdgeS001G000082P03LogY
  have hBridge8 : (q11EdgeS001G000082P03LogY ^ 2) = N3.frac (3255908921588551456881) (242748600993787150801009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082P03LogH4 = N3.frac (2699537791225955621923028) (24032111498384927929299891) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G000082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (242748600993787150801009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2670234610931658658811099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3255908921588551456881 : Int) * (1 : Int) * (2670234610931658658811099 : Int) = (3255908921588551456881 : Int) * 242748600993787150801009 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G000082P03LogY ^ 2) * q11EdgeS001G000082P03LogH5) = N3.frac (3255908921588551456881) (2670234610931658658811099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2670234610931658658811099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24032111498384927929299891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2670234610931658658811099 + (3255908921588551456881 : Int) * 9) * (24032111498384927929299891 : Int) = (2699537791225955621923028 : Int) * 9 * 2670234610931658658811099 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G000082P03LogY ^ 2) * q11EdgeS001G000082P03LogH5)) = N3.frac (2699537791225955621923028) (24032111498384927929299891) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24032111498384927929299891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24032111498384927929299891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2699537791225955621923028 : Int) * 24032111498384927929299891 = (2699537791225955621923028 : Int) * 24032111498384927929299891 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G000082P03LogY ^ 2) * q11EdgeS001G000082P03LogH5)) = q11EdgeS001G000082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G000082P03LogY ^ 2) 4 1 q11EdgeS001G000082P03LogH5 q11EdgeS001G000082P03LogH4 q11EdgeS001G000082P03LogH5_exact hBridge32
theorem q11EdgeS001G000082P03LogH3_exact : hsum (q11EdgeS001G000082P03LogY ^ 2) 3 3 = q11EdgeS001G000082P03LogH3 := by
  have hBridge1 : q11EdgeS001G000082P03LogY = N3.frac (-57060572391) (492695241497) := rfl
  have hInt2 : (492695241497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (492695241497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (242748600993787150801009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57060572391 : Int) * (-57060572391 : Int) * (242748600993787150801009 : Int) = (3255908921588551456881 : Int) * 492695241497 * 492695241497 := rfl
  have hBridge6 : (q11EdgeS001G000082P03LogY * q11EdgeS001G000082P03LogY) = N3.frac (3255908921588551456881) (242748600993787150801009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P03LogY ^ 2) = (q11EdgeS001G000082P03LogY * q11EdgeS001G000082P03LogY) := pow_two q11EdgeS001G000082P03LogY
  have hBridge8 : (q11EdgeS001G000082P03LogY ^ 2) = N3.frac (3255908921588551456881) (242748600993787150801009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082P03LogH3 = N3.frac (655031954378885935444808527856988019754103008855) (4537370012901947767506000638443030039494287192237) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G000082P03LogH4 = N3.frac (2699537791225955621923028) (24032111498384927929299891) := rfl
  have hInt19 : (242748600993787150801009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24032111498384927929299891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (648195716128849681072285805491861434213469598891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3255908921588551456881 : Int) * (2699537791225955621923028 : Int) * (648195716128849681072285805491861434213469598891 : Int) = (976605464290893481788960337875226505804772852 : Int) * 242748600993787150801009 * 24032111498384927929299891 := rfl
  have hBridge23 : ((q11EdgeS001G000082P03LogY ^ 2) * q11EdgeS001G000082P03LogH4) = N3.frac (976605464290893481788960337875226505804772852) (648195716128849681072285805491861434213469598891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (648195716128849681072285805491861434213469598891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4537370012901947767506000638443030039494287192237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 648195716128849681072285805491861434213469598891 + (976605464290893481788960337875226505804772852 : Int) * 7) * (4537370012901947767506000638443030039494287192237 : Int) = (655031954378885935444808527856988019754103008855 : Int) * 7 * 648195716128849681072285805491861434213469598891 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G000082P03LogY ^ 2) * q11EdgeS001G000082P03LogH4)) = N3.frac (655031954378885935444808527856988019754103008855) (4537370012901947767506000638443030039494287192237) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4537370012901947767506000638443030039494287192237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4537370012901947767506000638443030039494287192237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (655031954378885935444808527856988019754103008855 : Int) * 4537370012901947767506000638443030039494287192237 = (655031954378885935444808527856988019754103008855 : Int) * 4537370012901947767506000638443030039494287192237 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G000082P03LogY ^ 2) * q11EdgeS001G000082P03LogH4)) = q11EdgeS001G000082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G000082P03LogY ^ 2) 3 2 q11EdgeS001G000082P03LogH4 q11EdgeS001G000082P03LogH3 q11EdgeS001G000082P03LogH4_exact hBridge32
theorem q11EdgeS001G000082P03LogH2_exact : hsum (q11EdgeS001G000082P03LogY ^ 2) 2 4 = q11EdgeS001G000082P03LogH2 := by
  have hBridge1 : q11EdgeS001G000082P03LogY = N3.frac (-57060572391) (492695241497) := rfl
  have hInt2 : (492695241497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (492695241497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (242748600993787150801009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57060572391 : Int) * (-57060572391 : Int) * (242748600993787150801009 : Int) = (3255908921588551456881 : Int) * 492695241497 * 492695241497 := rfl
  have hBridge6 : (q11EdgeS001G000082P03LogY * q11EdgeS001G000082P03LogY) = N3.frac (3255908921588551456881) (242748600993787150801009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P03LogY ^ 2) = (q11EdgeS001G000082P03LogY * q11EdgeS001G000082P03LogY) := pow_two q11EdgeS001G000082P03LogY
  have hBridge8 : (q11EdgeS001G000082P03LogY ^ 2) = N3.frac (3255908921588551456881) (242748600993787150801009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082P03LogH2 = N3.frac (1112103844744048773798518685733170017931605406549124662303459623584973408) (5507201114115548875434856322821894917619381248127453885799949220582835665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G000082P03LogH3 = N3.frac (655031954378885935444808527856988019754103008855) (4537370012901947767506000638443030039494287192237) := rfl
  have hInt19 : (242748600993787150801009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4537370012901947767506000638443030039494287192237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1101440222823109775086971264564378983523876249625490777159989844116567133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3255908921588551456881 : Int) * (655031954378885935444808527856988019754103008855 : Int) * (1101440222823109775086971264564378983523876249625490777159989844116567133 : Int) = (2132724384187799742309484233758206881545831384726777028693955893681255 : Int) * 242748600993787150801009 * 4537370012901947767506000638443030039494287192237 := rfl
  have hBridge23 : ((q11EdgeS001G000082P03LogY ^ 2) * q11EdgeS001G000082P03LogH3) = N3.frac (2132724384187799742309484233758206881545831384726777028693955893681255) (1101440222823109775086971264564378983523876249625490777159989844116567133) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1101440222823109775086971264564378983523876249625490777159989844116567133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5507201114115548875434856322821894917619381248127453885799949220582835665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1101440222823109775086971264564378983523876249625490777159989844116567133 + (2132724384187799742309484233758206881545831384726777028693955893681255 : Int) * 5) * (5507201114115548875434856322821894917619381248127453885799949220582835665 : Int) = (1112103844744048773798518685733170017931605406549124662303459623584973408 : Int) * 5 * 1101440222823109775086971264564378983523876249625490777159989844116567133 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G000082P03LogY ^ 2) * q11EdgeS001G000082P03LogH3)) = N3.frac (1112103844744048773798518685733170017931605406549124662303459623584973408) (5507201114115548875434856322821894917619381248127453885799949220582835665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5507201114115548875434856322821894917619381248127453885799949220582835665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5507201114115548875434856322821894917619381248127453885799949220582835665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1112103844744048773798518685733170017931605406549124662303459623584973408 : Int) * 5507201114115548875434856322821894917619381248127453885799949220582835665 = (1112103844744048773798518685733170017931605406549124662303459623584973408 : Int) * 5507201114115548875434856322821894917619381248127453885799949220582835665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G000082P03LogY ^ 2) * q11EdgeS001G000082P03LogH3)) = q11EdgeS001G000082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G000082P03LogY ^ 2) 2 3 q11EdgeS001G000082P03LogH3 q11EdgeS001G000082P03LogH2 q11EdgeS001G000082P03LogH3_exact hBridge32
theorem q11EdgeS001G000082P03LogH1_exact : hsum (q11EdgeS001G000082P03LogY ^ 2) 1 5 = q11EdgeS001G000082P03LogH1 := by
  have hBridge1 : q11EdgeS001G000082P03LogY = N3.frac (-57060572391) (492695241497) := rfl
  have hInt2 : (492695241497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (492695241497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (242748600993787150801009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57060572391 : Int) * (-57060572391 : Int) * (242748600993787150801009 : Int) = (3255908921588551456881 : Int) * 492695241497 * 492695241497 := rfl
  have hBridge6 : (q11EdgeS001G000082P03LogY * q11EdgeS001G000082P03LogY) = N3.frac (3255908921588551456881) (242748600993787150801009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P03LogY ^ 2) = (q11EdgeS001G000082P03LogY * q11EdgeS001G000082P03LogY) := pow_two q11EdgeS001G000082P03LogY
  have hBridge8 : (q11EdgeS001G000082P03LogY ^ 2) = N3.frac (3255908921588551456881) (242748600993787150801009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082P03LogH1 = N3.frac (1347728092332480664935309846544367995918593474761030679956829692123318073057615525874675494047329) (4010596097528926295485258525160566816437209600750654861249717224423365772161864359005624089557955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G000082P03LogH2 = N3.frac (1112103844744048773798518685733170017931605406549124662303459623584973408) (5507201114115548875434856322821894917619381248127453885799949220582835665) := rfl
  have hInt19 : (242748600993787150801009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5507201114115548875434856322821894917619381248127453885799949220582835665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1336865365842975431828419508386855605479069866916884953749905741474455257387288119668541363185985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3255908921588551456881 : Int) * (1112103844744048773798518685733170017931605406549124662303459623584973408 : Int) * (1336865365842975431828419508386855605479069866916884953749905741474455257387288119668541363185985 : Int) = (3620908829835077702296779385837463479841202614715242068974650216287605223442468735378043620448 : Int) * 242748600993787150801009 * 5507201114115548875434856322821894917619381248127453885799949220582835665 := rfl
  have hBridge23 : ((q11EdgeS001G000082P03LogY ^ 2) * q11EdgeS001G000082P03LogH2) = N3.frac (3620908829835077702296779385837463479841202614715242068974650216287605223442468735378043620448) (1336865365842975431828419508386855605479069866916884953749905741474455257387288119668541363185985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1336865365842975431828419508386855605479069866916884953749905741474455257387288119668541363185985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4010596097528926295485258525160566816437209600750654861249717224423365772161864359005624089557955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1336865365842975431828419508386855605479069866916884953749905741474455257387288119668541363185985 + (3620908829835077702296779385837463479841202614715242068974650216287605223442468735378043620448 : Int) * 3) * (4010596097528926295485258525160566816437209600750654861249717224423365772161864359005624089557955 : Int) = (1347728092332480664935309846544367995918593474761030679956829692123318073057615525874675494047329 : Int) * 3 * 1336865365842975431828419508386855605479069866916884953749905741474455257387288119668541363185985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G000082P03LogY ^ 2) * q11EdgeS001G000082P03LogH2)) = N3.frac (1347728092332480664935309846544367995918593474761030679956829692123318073057615525874675494047329) (4010596097528926295485258525160566816437209600750654861249717224423365772161864359005624089557955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4010596097528926295485258525160566816437209600750654861249717224423365772161864359005624089557955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4010596097528926295485258525160566816437209600750654861249717224423365772161864359005624089557955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1347728092332480664935309846544367995918593474761030679956829692123318073057615525874675494047329 : Int) * 4010596097528926295485258525160566816437209600750654861249717224423365772161864359005624089557955 = (1347728092332480664935309846544367995918593474761030679956829692123318073057615525874675494047329 : Int) * 4010596097528926295485258525160566816437209600750654861249717224423365772161864359005624089557955 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G000082P03LogY ^ 2) * q11EdgeS001G000082P03LogH2)) = q11EdgeS001G000082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G000082P03LogY ^ 2) 1 4 q11EdgeS001G000082P03LogH2 q11EdgeS001G000082P03LogH1 q11EdgeS001G000082P03LogH2_exact hBridge32
theorem q11EdgeS001G000082P03LogH0_exact : hsum (q11EdgeS001G000082P03LogY ^ 2) 0 6 = q11EdgeS001G000082P03LogH0 := by
  have hBridge1 : q11EdgeS001G000082P03LogY = N3.frac (-57060572391) (492695241497) := rfl
  have hInt2 : (492695241497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (492695241497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (242748600993787150801009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57060572391 : Int) * (-57060572391 : Int) * (242748600993787150801009 : Int) = (3255908921588551456881 : Int) * 492695241497 * 492695241497 := rfl
  have hBridge6 : (q11EdgeS001G000082P03LogY * q11EdgeS001G000082P03LogY) = N3.frac (3255908921588551456881) (242748600993787150801009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P03LogY ^ 2) = (q11EdgeS001G000082P03LogY * q11EdgeS001G000082P03LogY) := pow_two q11EdgeS001G000082P03LogY
  have hBridge8 : (q11EdgeS001G000082P03LogY ^ 2) = N3.frac (3255908921588551456881) (242748600993787150801009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082P03LogH0 = N3.frac (325984890581996676445464907484913472883828375257492890462406736435605597302755784186943411054633762496682492852364899148) (324522197275429728836383367618897676549821351120276188267249028969113689000197784960312317894282333796293601876992658865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G000082P03LogH1 = N3.frac (1347728092332480664935309846544367995918593474761030679956829692123318073057615525874675494047329) (4010596097528926295485258525160566816437209600750654861249717224423365772161864359005624089557955) := rfl
  have hInt19 : (242748600993787150801009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4010596097528926295485258525160566816437209600750654861249717224423365772161864359005624089557955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (324522197275429728836383367618897676549821351120276188267249028969113689000197784960312317894282333796293601876992658865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3255908921588551456881 : Int) * (1347728092332480664935309846544367995918593474761030679956829692123318073057615525874675494047329 : Int) * (324522197275429728836383367618897676549821351120276188267249028969113689000197784960312317894282333796293601876992658865 : Int) = (1462693306566947609081539866015796334007024137216702195157707466491908302557999226631093160351428700388890975372240283 : Int) * 242748600993787150801009 * 4010596097528926295485258525160566816437209600750654861249717224423365772161864359005624089557955 := rfl
  have hBridge23 : ((q11EdgeS001G000082P03LogY ^ 2) * q11EdgeS001G000082P03LogH1) = N3.frac (1462693306566947609081539866015796334007024137216702195157707466491908302557999226631093160351428700388890975372240283) (324522197275429728836383367618897676549821351120276188267249028969113689000197784960312317894282333796293601876992658865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (324522197275429728836383367618897676549821351120276188267249028969113689000197784960312317894282333796293601876992658865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (324522197275429728836383367618897676549821351120276188267249028969113689000197784960312317894282333796293601876992658865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 324522197275429728836383367618897676549821351120276188267249028969113689000197784960312317894282333796293601876992658865 + (1462693306566947609081539866015796334007024137216702195157707466491908302557999226631093160351428700388890975372240283 : Int) * 1) * (324522197275429728836383367618897676549821351120276188267249028969113689000197784960312317894282333796293601876992658865 : Int) = (325984890581996676445464907484913472883828375257492890462406736435605597302755784186943411054633762496682492852364899148 : Int) * 1 * 324522197275429728836383367618897676549821351120276188267249028969113689000197784960312317894282333796293601876992658865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G000082P03LogY ^ 2) * q11EdgeS001G000082P03LogH1)) = N3.frac (325984890581996676445464907484913472883828375257492890462406736435605597302755784186943411054633762496682492852364899148) (324522197275429728836383367618897676549821351120276188267249028969113689000197784960312317894282333796293601876992658865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (324522197275429728836383367618897676549821351120276188267249028969113689000197784960312317894282333796293601876992658865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (324522197275429728836383367618897676549821351120276188267249028969113689000197784960312317894282333796293601876992658865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (325984890581996676445464907484913472883828375257492890462406736435605597302755784186943411054633762496682492852364899148 : Int) * 324522197275429728836383367618897676549821351120276188267249028969113689000197784960312317894282333796293601876992658865 = (325984890581996676445464907484913472883828375257492890462406736435605597302755784186943411054633762496682492852364899148 : Int) * 324522197275429728836383367618897676549821351120276188267249028969113689000197784960312317894282333796293601876992658865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G000082P03LogY ^ 2) * q11EdgeS001G000082P03LogH1)) = q11EdgeS001G000082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G000082P03LogY ^ 2) 0 5 q11EdgeS001G000082P03LogH1 q11EdgeS001G000082P03LogH0 q11EdgeS001G000082P03LogH1_exact hBridge32
theorem q11EdgeS001G000082P03LogP0_exact : (q11EdgeS001G000082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G000082P03LogP0 := by
  have hBridge1 : q11EdgeS001G000082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G000082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G000082P03LogP1_exact : (q11EdgeS001G000082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G000082P03LogP1 := by
  have hBridge1 : q11EdgeS001G000082P03LogP1 = N3.frac (3255908921588551456881) (242748600993787150801009) := rfl
  have hBridge2 : q11EdgeS001G000082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G000082P03LogY = N3.frac (-57060572391) (492695241497) := rfl
  have hInt4 : (492695241497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (492695241497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (242748600993787150801009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-57060572391 : Int) * (-57060572391 : Int) * (242748600993787150801009 : Int) = (3255908921588551456881 : Int) * 492695241497 * 492695241497 := rfl
  have hBridge8 : (q11EdgeS001G000082P03LogY * q11EdgeS001G000082P03LogY) = N3.frac (3255908921588551456881) (242748600993787150801009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082P03LogY ^ 2) = (q11EdgeS001G000082P03LogY * q11EdgeS001G000082P03LogY) := pow_two q11EdgeS001G000082P03LogY
  have hBridge10 : (q11EdgeS001G000082P03LogY ^ 2) = N3.frac (3255908921588551456881) (242748600993787150801009) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (242748600993787150801009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (242748600993787150801009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3255908921588551456881 : Int) * (242748600993787150801009 : Int) = (3255908921588551456881 : Int) * 1 * 242748600993787150801009 := rfl
  have hBridge15 : (q11EdgeS001G000082P03LogP0 * (q11EdgeS001G000082P03LogY ^ 2)) = N3.frac (3255908921588551456881) (242748600993787150801009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (242748600993787150801009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (242748600993787150801009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3255908921588551456881 : Int) * 242748600993787150801009 = (3255908921588551456881 : Int) * 242748600993787150801009 := rfl
  have hBridge19 : (q11EdgeS001G000082P03LogP0 * (q11EdgeS001G000082P03LogY ^ 2)) = q11EdgeS001G000082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082P03LogY ^ 2) 0 q11EdgeS001G000082P03LogP0 q11EdgeS001G000082P03LogP1 q11EdgeS001G000082P03LogP0_exact hBridge19
theorem q11EdgeS001G000082P03LogP2_exact : (q11EdgeS001G000082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G000082P03LogP2 := by
  have hBridge1 : q11EdgeS001G000082P03LogP2 = N3.frac (10600942905679924119199182288198747602248161) (58926883284440880097480527771987403110315418081) := rfl
  have hBridge2 : q11EdgeS001G000082P03LogP1 = N3.frac (3255908921588551456881) (242748600993787150801009) := rfl
  have hBridge3 : q11EdgeS001G000082P03LogY = N3.frac (-57060572391) (492695241497) := rfl
  have hInt4 : (492695241497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (492695241497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (242748600993787150801009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-57060572391 : Int) * (-57060572391 : Int) * (242748600993787150801009 : Int) = (3255908921588551456881 : Int) * 492695241497 * 492695241497 := rfl
  have hBridge8 : (q11EdgeS001G000082P03LogY * q11EdgeS001G000082P03LogY) = N3.frac (3255908921588551456881) (242748600993787150801009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082P03LogY ^ 2) = (q11EdgeS001G000082P03LogY * q11EdgeS001G000082P03LogY) := pow_two q11EdgeS001G000082P03LogY
  have hBridge10 : (q11EdgeS001G000082P03LogY ^ 2) = N3.frac (3255908921588551456881) (242748600993787150801009) := hBridge9.trans hBridge8
  have hInt11 : (242748600993787150801009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (242748600993787150801009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (58926883284440880097480527771987403110315418081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3255908921588551456881 : Int) * (3255908921588551456881 : Int) * (58926883284440880097480527771987403110315418081 : Int) = (10600942905679924119199182288198747602248161 : Int) * 242748600993787150801009 * 242748600993787150801009 := rfl
  have hBridge15 : (q11EdgeS001G000082P03LogP1 * (q11EdgeS001G000082P03LogY ^ 2)) = N3.frac (10600942905679924119199182288198747602248161) (58926883284440880097480527771987403110315418081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (58926883284440880097480527771987403110315418081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (58926883284440880097480527771987403110315418081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10600942905679924119199182288198747602248161 : Int) * 58926883284440880097480527771987403110315418081 = (10600942905679924119199182288198747602248161 : Int) * 58926883284440880097480527771987403110315418081 := rfl
  have hBridge19 : (q11EdgeS001G000082P03LogP1 * (q11EdgeS001G000082P03LogY ^ 2)) = q11EdgeS001G000082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082P03LogY ^ 2) 1 q11EdgeS001G000082P03LogP1 q11EdgeS001G000082P03LogP2 q11EdgeS001G000082P03LogP1_exact hBridge19
theorem q11EdgeS001G000082P03LogP3_exact : (q11EdgeS001G000082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G000082P03LogP3 := by
  have hBridge1 : q11EdgeS001G000082P03LogP3 = N3.frac (34515704583854126901753905698279704777930411170327041667453045841) (14304418478222204871259367072264662123686704540590789313766101871643729) := rfl
  have hBridge2 : q11EdgeS001G000082P03LogP2 = N3.frac (10600942905679924119199182288198747602248161) (58926883284440880097480527771987403110315418081) := rfl
  have hBridge3 : q11EdgeS001G000082P03LogY = N3.frac (-57060572391) (492695241497) := rfl
  have hInt4 : (492695241497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (492695241497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (242748600993787150801009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-57060572391 : Int) * (-57060572391 : Int) * (242748600993787150801009 : Int) = (3255908921588551456881 : Int) * 492695241497 * 492695241497 := rfl
  have hBridge8 : (q11EdgeS001G000082P03LogY * q11EdgeS001G000082P03LogY) = N3.frac (3255908921588551456881) (242748600993787150801009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082P03LogY ^ 2) = (q11EdgeS001G000082P03LogY * q11EdgeS001G000082P03LogY) := pow_two q11EdgeS001G000082P03LogY
  have hBridge10 : (q11EdgeS001G000082P03LogY ^ 2) = N3.frac (3255908921588551456881) (242748600993787150801009) := hBridge9.trans hBridge8
  have hInt11 : (58926883284440880097480527771987403110315418081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (242748600993787150801009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14304418478222204871259367072264662123686704540590789313766101871643729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10600942905679924119199182288198747602248161 : Int) * (3255908921588551456881 : Int) * (14304418478222204871259367072264662123686704540590789313766101871643729 : Int) = (34515704583854126901753905698279704777930411170327041667453045841 : Int) * 58926883284440880097480527771987403110315418081 * 242748600993787150801009 := rfl
  have hBridge15 : (q11EdgeS001G000082P03LogP2 * (q11EdgeS001G000082P03LogY ^ 2)) = N3.frac (34515704583854126901753905698279704777930411170327041667453045841) (14304418478222204871259367072264662123686704540590789313766101871643729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14304418478222204871259367072264662123686704540590789313766101871643729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14304418478222204871259367072264662123686704540590789313766101871643729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34515704583854126901753905698279704777930411170327041667453045841 : Int) * 14304418478222204871259367072264662123686704540590789313766101871643729 = (34515704583854126901753905698279704777930411170327041667453045841 : Int) * 14304418478222204871259367072264662123686704540590789313766101871643729 := rfl
  have hBridge19 : (q11EdgeS001G000082P03LogP2 * (q11EdgeS001G000082P03LogY ^ 2)) = q11EdgeS001G000082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082P03LogY ^ 2) 2 q11EdgeS001G000082P03LogP2 q11EdgeS001G000082P03LogP3 q11EdgeS001G000082P03LogP2_exact hBridge19
theorem q11EdgeS001G000082P03LogP4_exact : (q11EdgeS001G000082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G000082P03LogP4 := by
  have hBridge1 : q11EdgeS001G000082P03LogP4 = N3.frac (112379990489485512560188188327633141092564357509151385522930423912944129211381427881921) (3472377573618118004749141580225598975270311342641259620129625302531052616590358752385821722561) := rfl
  have hBridge2 : q11EdgeS001G000082P03LogP3 = N3.frac (34515704583854126901753905698279704777930411170327041667453045841) (14304418478222204871259367072264662123686704540590789313766101871643729) := rfl
  have hBridge3 : q11EdgeS001G000082P03LogY = N3.frac (-57060572391) (492695241497) := rfl
  have hInt4 : (492695241497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (492695241497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (242748600993787150801009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-57060572391 : Int) * (-57060572391 : Int) * (242748600993787150801009 : Int) = (3255908921588551456881 : Int) * 492695241497 * 492695241497 := rfl
  have hBridge8 : (q11EdgeS001G000082P03LogY * q11EdgeS001G000082P03LogY) = N3.frac (3255908921588551456881) (242748600993787150801009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082P03LogY ^ 2) = (q11EdgeS001G000082P03LogY * q11EdgeS001G000082P03LogY) := pow_two q11EdgeS001G000082P03LogY
  have hBridge10 : (q11EdgeS001G000082P03LogY ^ 2) = N3.frac (3255908921588551456881) (242748600993787150801009) := hBridge9.trans hBridge8
  have hInt11 : (14304418478222204871259367072264662123686704540590789313766101871643729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (242748600993787150801009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3472377573618118004749141580225598975270311342641259620129625302531052616590358752385821722561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34515704583854126901753905698279704777930411170327041667453045841 : Int) * (3255908921588551456881 : Int) * (3472377573618118004749141580225598975270311342641259620129625302531052616590358752385821722561 : Int) = (112379990489485512560188188327633141092564357509151385522930423912944129211381427881921 : Int) * 14304418478222204871259367072264662123686704540590789313766101871643729 * 242748600993787150801009 := rfl
  have hBridge15 : (q11EdgeS001G000082P03LogP3 * (q11EdgeS001G000082P03LogY ^ 2)) = N3.frac (112379990489485512560188188327633141092564357509151385522930423912944129211381427881921) (3472377573618118004749141580225598975270311342641259620129625302531052616590358752385821722561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3472377573618118004749141580225598975270311342641259620129625302531052616590358752385821722561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3472377573618118004749141580225598975270311342641259620129625302531052616590358752385821722561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (112379990489485512560188188327633141092564357509151385522930423912944129211381427881921 : Int) * 3472377573618118004749141580225598975270311342641259620129625302531052616590358752385821722561 = (112379990489485512560188188327633141092564357509151385522930423912944129211381427881921 : Int) * 3472377573618118004749141580225598975270311342641259620129625302531052616590358752385821722561 := rfl
  have hBridge19 : (q11EdgeS001G000082P03LogP3 * (q11EdgeS001G000082P03LogY ^ 2)) = q11EdgeS001G000082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082P03LogY ^ 2) 3 q11EdgeS001G000082P03LogP3 q11EdgeS001G000082P03LogP4 q11EdgeS001G000082P03LogP3_exact hBridge19
theorem q11EdgeS001G000082P03LogP5_exact : (q11EdgeS001G000082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G000082P03LogP5 := by
  have hBridge1 : q11EdgeS001G000082P03LogP5 = N3.frac (365899013642752444171833894544210597338288462521206315951884197519966910700275673735779167503731638590948401) (842914798117999295678917837971162796233302210702016073421426049270425166234279960935876150374759308561801563316864049) := rfl
  have hBridge2 : q11EdgeS001G000082P03LogP4 = N3.frac (112379990489485512560188188327633141092564357509151385522930423912944129211381427881921) (3472377573618118004749141580225598975270311342641259620129625302531052616590358752385821722561) := rfl
  have hBridge3 : q11EdgeS001G000082P03LogY = N3.frac (-57060572391) (492695241497) := rfl
  have hInt4 : (492695241497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (492695241497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (242748600993787150801009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-57060572391 : Int) * (-57060572391 : Int) * (242748600993787150801009 : Int) = (3255908921588551456881 : Int) * 492695241497 * 492695241497 := rfl
  have hBridge8 : (q11EdgeS001G000082P03LogY * q11EdgeS001G000082P03LogY) = N3.frac (3255908921588551456881) (242748600993787150801009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082P03LogY ^ 2) = (q11EdgeS001G000082P03LogY * q11EdgeS001G000082P03LogY) := pow_two q11EdgeS001G000082P03LogY
  have hBridge10 : (q11EdgeS001G000082P03LogY ^ 2) = N3.frac (3255908921588551456881) (242748600993787150801009) := hBridge9.trans hBridge8
  have hInt11 : (3472377573618118004749141580225598975270311342641259620129625302531052616590358752385821722561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (242748600993787150801009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (842914798117999295678917837971162796233302210702016073421426049270425166234279960935876150374759308561801563316864049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (112379990489485512560188188327633141092564357509151385522930423912944129211381427881921 : Int) * (3255908921588551456881 : Int) * (842914798117999295678917837971162796233302210702016073421426049270425166234279960935876150374759308561801563316864049 : Int) = (365899013642752444171833894544210597338288462521206315951884197519966910700275673735779167503731638590948401 : Int) * 3472377573618118004749141580225598975270311342641259620129625302531052616590358752385821722561 * 242748600993787150801009 := rfl
  have hBridge15 : (q11EdgeS001G000082P03LogP4 * (q11EdgeS001G000082P03LogY ^ 2)) = N3.frac (365899013642752444171833894544210597338288462521206315951884197519966910700275673735779167503731638590948401) (842914798117999295678917837971162796233302210702016073421426049270425166234279960935876150374759308561801563316864049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (842914798117999295678917837971162796233302210702016073421426049270425166234279960935876150374759308561801563316864049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (842914798117999295678917837971162796233302210702016073421426049270425166234279960935876150374759308561801563316864049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (365899013642752444171833894544210597338288462521206315951884197519966910700275673735779167503731638590948401 : Int) * 842914798117999295678917837971162796233302210702016073421426049270425166234279960935876150374759308561801563316864049 = (365899013642752444171833894544210597338288462521206315951884197519966910700275673735779167503731638590948401 : Int) * 842914798117999295678917837971162796233302210702016073421426049270425166234279960935876150374759308561801563316864049 := rfl
  have hBridge19 : (q11EdgeS001G000082P03LogP4 * (q11EdgeS001G000082P03LogY ^ 2)) = q11EdgeS001G000082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082P03LogY ^ 2) 4 q11EdgeS001G000082P03LogP4 q11EdgeS001G000082P03LogP5 q11EdgeS001G000082P03LogP4_exact hBridge19
theorem q11EdgeS001G000082P03LogP6_exact : (q11EdgeS001G000082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G000082P03LogP6 := by
  have hBridge1 : q11EdgeS001G000082P03LogP6 = N3.frac (1191333862919888787524391280060824968916003524521698731209173909075246574921216015655168864066869799768227356563341364428047397281) (204616388000104859416737577962986180271717340954986698310845606815807665903577196065533931937592346953534047500119057751072378624048305025441) := rfl
  have hBridge2 : q11EdgeS001G000082P03LogP5 = N3.frac (365899013642752444171833894544210597338288462521206315951884197519966910700275673735779167503731638590948401) (842914798117999295678917837971162796233302210702016073421426049270425166234279960935876150374759308561801563316864049) := rfl
  have hBridge3 : q11EdgeS001G000082P03LogY = N3.frac (-57060572391) (492695241497) := rfl
  have hInt4 : (492695241497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (492695241497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (242748600993787150801009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-57060572391 : Int) * (-57060572391 : Int) * (242748600993787150801009 : Int) = (3255908921588551456881 : Int) * 492695241497 * 492695241497 := rfl
  have hBridge8 : (q11EdgeS001G000082P03LogY * q11EdgeS001G000082P03LogY) = N3.frac (3255908921588551456881) (242748600993787150801009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082P03LogY ^ 2) = (q11EdgeS001G000082P03LogY * q11EdgeS001G000082P03LogY) := pow_two q11EdgeS001G000082P03LogY
  have hBridge10 : (q11EdgeS001G000082P03LogY ^ 2) = N3.frac (3255908921588551456881) (242748600993787150801009) := hBridge9.trans hBridge8
  have hInt11 : (842914798117999295678917837971162796233302210702016073421426049270425166234279960935876150374759308561801563316864049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (242748600993787150801009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (204616388000104859416737577962986180271717340954986698310845606815807665903577196065533931937592346953534047500119057751072378624048305025441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (365899013642752444171833894544210597338288462521206315951884197519966910700275673735779167503731638590948401 : Int) * (3255908921588551456881 : Int) * (204616388000104859416737577962986180271717340954986698310845606815807665903577196065533931937592346953534047500119057751072378624048305025441 : Int) = (1191333862919888787524391280060824968916003524521698731209173909075246574921216015655168864066869799768227356563341364428047397281 : Int) * 842914798117999295678917837971162796233302210702016073421426049270425166234279960935876150374759308561801563316864049 * 242748600993787150801009 := rfl
  have hBridge15 : (q11EdgeS001G000082P03LogP5 * (q11EdgeS001G000082P03LogY ^ 2)) = N3.frac (1191333862919888787524391280060824968916003524521698731209173909075246574921216015655168864066869799768227356563341364428047397281) (204616388000104859416737577962986180271717340954986698310845606815807665903577196065533931937592346953534047500119057751072378624048305025441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (204616388000104859416737577962986180271717340954986698310845606815807665903577196065533931937592346953534047500119057751072378624048305025441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (204616388000104859416737577962986180271717340954986698310845606815807665903577196065533931937592346953534047500119057751072378624048305025441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1191333862919888787524391280060824968916003524521698731209173909075246574921216015655168864066869799768227356563341364428047397281 : Int) * 204616388000104859416737577962986180271717340954986698310845606815807665903577196065533931937592346953534047500119057751072378624048305025441 = (1191333862919888787524391280060824968916003524521698731209173909075246574921216015655168864066869799768227356563341364428047397281 : Int) * 204616388000104859416737577962986180271717340954986698310845606815807665903577196065533931937592346953534047500119057751072378624048305025441 := rfl
  have hBridge19 : (q11EdgeS001G000082P03LogP5 * (q11EdgeS001G000082P03LogY ^ 2)) = q11EdgeS001G000082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082P03LogY ^ 2) 5 q11EdgeS001G000082P03LogP5 q11EdgeS001G000082P03LogP6 q11EdgeS001G000082P03LogP5_exact hBridge19
def q11EdgeS001G000082P03LogPositive : QI := ⟨((634211574397 : Rat) / 549755813888), ((1268423148799 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G000082P03LogPositive_exact : logPos q11EdgeS001G000082P03LogArgument q11EdgeS001G000082P03LogK = q11EdgeS001G000082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G000082P03LogArgument q11EdgeS001G000082P03LogK q11EdgeS001G000082P03LogDown q11EdgeS001G000082P03LogUp q11EdgeS001G000082P03LogY q11EdgeS001G000082P03LogH0 q11EdgeS001G000082P03LogP6 q11EdgeS001G000082P03LogPositive
    q11EdgeS001G000082P03LogDown_exact q11EdgeS001G000082P03LogUp_exact q11EdgeS001G000082P03LogY_exact q11EdgeS001G000082P03LogH0_exact q11EdgeS001G000082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082P03LogDown = N3.frac (217817334553) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G000082P03LogUp = N3.frac (871269338213) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G000082P03LogY = N3.frac (-57060572391) (492695241497) := rfl
  have hBridge7 : q11EdgeS001G000082P03LogH0 = N3.frac (325984890581996676445464907484913472883828375257492890462406736435605597302755784186943411054633762496682492852364899148) (324522197275429728836383367618897676549821351120276188267249028969113689000197784960312317894282333796293601876992658865) := rfl
  have hBridge8 : q11EdgeS001G000082P03LogP6 = N3.frac (1191333862919888787524391280060824968916003524521698731209173909075246574921216015655168864066869799768227356563341364428047397281) (204616388000104859416737577962986180271717340954986698310845606815807665903577196065533931937592346953534047500119057751072378624048305025441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (217817334553 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 217817334552 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G000082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (492695241497 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 492695241496 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-57060572391 : Int) * 1 < (0 : Int) * 492695241497 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57060572390 rfl
  have hBridge16 : q11EdgeS001G000082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G000082P03LogY) = N3.frac (57060572391) (492695241497) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-57060572391) (492695241497))
  have hInt18 : (492695241497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (324522197275429728836383367618897676549821351120276188267249028969113689000197784960312317894282333796293601876992658865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (159890542357754925673495128109066920608646424342411308071670898303776217956001000141785552025467268965265640980300870547587312920905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-57060572391 : Int) * (325984890581996676445464907484913472883828375257492890462406736435605597302755784186943411054633762496682492852364899148 : Int) * (159890542357754925673495128109066920608646424342411308071670898303776217956001000141785552025467268965265640980300870547587312920905 : Int) = (-18600884447426235477637854917193022959858904539600086341397993048469930494818690767393057583503399460934652280744707403381868222868 : Int) * 492695241497 * 324522197275429728836383367618897676549821351120276188267249028969113689000197784960312317894282333796293601876992658865 := rfl
  have hBridge22 : (q11EdgeS001G000082P03LogY * q11EdgeS001G000082P03LogH0) = N3.frac (-18600884447426235477637854917193022959858904539600086341397993048469930494818690767393057583503399460934652280744707403381868222868) (159890542357754925673495128109066920608646424342411308071670898303776217956001000141785552025467268965265640980300870547587312920905) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (159890542357754925673495128109066920608646424342411308071670898303776217956001000141785552025467268965265640980300870547587312920905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (159890542357754925673495128109066920608646424342411308071670898303776217956001000141785552025467268965265640980300870547587312920905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-18600884447426235477637854917193022959858904539600086341397993048469930494818690767393057583503399460934652280744707403381868222868 : Int) * (159890542357754925673495128109066920608646424342411308071670898303776217956001000141785552025467268965265640980300870547587312920905 : Int) = (-37201768894852470955275709834386045919717809079200172682795986096939860989637381534786115167006798921869304561489414806763736445736 : Int) * 1 * 159890542357754925673495128109066920608646424342411308071670898303776217956001000141785552025467268965265640980300870547587312920905 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G000082P03LogY * q11EdgeS001G000082P03LogH0)) = N3.frac (-37201768894852470955275709834386045919717809079200172682795986096939860989637381534786115167006798921869304561489414806763736445736) (159890542357754925673495128109066920608646424342411308071670898303776217956001000141785552025467268965265640980300870547587312920905) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (492695241497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (204616388000104859416737577962986180271717340954986698310845606815807665903577196065533931937592346953534047500119057751072378624048305025441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (100813520699955516571652755538348341416247352380739859930684758224395867149466859331690358834240022515010469770683028294916695296901700216303172223925177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (57060572391 : Int) * (1191333862919888787524391280060824968916003524521698731209173909075246574921216015655168864066869799768227356563341364428047397281 : Int) * (100813520699955516571652755538348341416247352380739859930684758224395867149466859331690358834240022515010469770683028294916695296901700216303172223925177 : Int) = (67978192126989984794204746314119858022011943909381534102453918802096559054466851583040352261416862874446612100929108901791310823331637068871 : Int) * 492695241497 * 204616388000104859416737577962986180271717340954986698310845606815807665903577196065533931937592346953534047500119057751072378624048305025441 := rfl
  have hBridge32 : ((-q11EdgeS001G000082P03LogY) * q11EdgeS001G000082P03LogP6) = N3.frac (67978192126989984794204746314119858022011943909381534102453918802096559054466851583040352261416862874446612100929108901791310823331637068871) (100813520699955516571652755538348341416247352380739859930684758224395867149466859331690358834240022515010469770683028294916695296901700216303172223925177) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (492695241497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (492695241497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (242748600993787150801009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-57060572391 : Int) * (-57060572391 : Int) * (242748600993787150801009 : Int) = (3255908921588551456881 : Int) * 492695241497 * 492695241497 := rfl
  have hBridge37 : (q11EdgeS001G000082P03LogY * q11EdgeS001G000082P03LogY) = N3.frac (3255908921588551456881) (242748600993787150801009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G000082P03LogY ^ 2) = (q11EdgeS001G000082P03LogY * q11EdgeS001G000082P03LogY) := pow_two q11EdgeS001G000082P03LogY
  have hBridge39 : (q11EdgeS001G000082P03LogY ^ 2) = N3.frac (3255908921588551456881) (242748600993787150801009) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (242748600993787150801009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (242748600993787150801009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 242748600993787150801009 - (3255908921588551456881 : Int) * 1) * (242748600993787150801009 : Int) = (239492692072198599344128 : Int) * 1 * 242748600993787150801009 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G000082P03LogY ^ 2)) = N3.frac (239492692072198599344128) (242748600993787150801009) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (100813520699955516571652755538348341416247352380739859930684758224395867149466859331690358834240022515010469770683028294916695296901700216303172223925177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (242748600993787150801009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (99461341366604227097163990283611099142035566111802322910180939775238829284554543678110186303593868035979871274145801905139853578594977478244326319325184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (239492692072198599344128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (67978192126989984794204746314119858022011943909381534102453918802096559054466851583040352261416862874446612100929108901791310823331637068871 : Int) * 242748600993787150801009 * (99461341366604227097163990283611099142035566111802322910180939775238829284554543678110186303593868035979871274145801905139853578594977478244326319325184 : Int) = (67978192126989984794204746314119858022011943909381534102453918802096559054466851583040352261416862874446612100929108901791310823331637068871 : Int) * 100813520699955516571652755538348341416247352380739859930684758224395867149466859331690358834240022515010469770683028294916695296901700216303172223925177 * (239492692072198599344128 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G000082P03LogY) * q11EdgeS001G000082P03LogP6) / ((1 : Rat) - (q11EdgeS001G000082P03LogY ^ 2))) = N3.frac (67978192126989984794204746314119858022011943909381534102453918802096559054466851583040352261416862874446612100929108901791310823331637068871) (99461341366604227097163990283611099142035566111802322910180939775238829284554543678110186303593868035979871274145801905139853578594977478244326319325184) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (99461341366604227097163990283611099142035566111802322910180939775238829284554543678110186303593868035979871274145801905139853578594977478244326319325184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (49730670683302113548581995141805549571017783055901161455090469887619414642277271839055093151796934017989935637072900952569926789297488739122163159662592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (67978192126989984794204746314119858022011943909381534102453918802096559054466851583040352261416862874446612100929108901791310823331637068871 : Int) * (49730670683302113548581995141805549571017783055901161455090469887619414642277271839055093151796934017989935637072900952569926789297488739122163159662592 : Int) = (67978192126989984794204746314119858022011943909381534102453918802096559054466851583040352261416862874446612100929108901791310823331637068871 : Int) * 1 * 99461341366604227097163990283611099142035566111802322910180939775238829284554543678110186303593868035979871274145801905139853578594977478244326319325184 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G000082P03LogY) * q11EdgeS001G000082P03LogP6) / ((1 : Rat) - (q11EdgeS001G000082P03LogY ^ 2)))) = N3.frac (67978192126989984794204746314119858022011943909381534102453918802096559054466851583040352261416862874446612100929108901791310823331637068871) (49730670683302113548581995141805549571017783055901161455090469887619414642277271839055093151796934017989935637072900952569926789297488739122163159662592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G000082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G000082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G000082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G000082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((871269338213 : Int) * 274877906944 - (217817334553 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS001G000082P03LogUp - q11EdgeS001G000082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (871269338212 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (217817334553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (871269338212 : Int) = (1 : Int) * 1099511627776 * (217817334553 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G000082P03LogUp - q11EdgeS001G000082P03LogDown) / q11EdgeS001G000082P03LogDown) = N3.frac (1) (871269338212) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (159890542357754925673495128109066920608646424342411308071670898303776217956001000141785552025467268965265640980300870547587312920905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (49730670683302113548581995141805549571017783055901161455090469887619414642277271839055093151796934017989935637072900952569926789297488739122163159662592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2735186887581616245172009732799305226405978068074563880029975843819067805325249951148030123348831370989446460039009552391345973411361880651718973781442560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-37201768894852470955275709834386045919717809079200172682795986096939860989637381534786115167006798921869304561489414806763736445736 : Int) * 49730670683302113548581995141805549571017783055901161455090469887619414642277271839055093151796934017989935637072900952569926789297488739122163159662592 - (67978192126989984794204746314119858022011943909381534102453918802096559054466851583040352261416862874446612100929108901791310823331637068871 : Int) * 159890542357754925673495128109066920608646424342411308071670898303776217956001000141785552025467268965265640980300870547587312920905) * (2735186887581616245172009732799305226405978068074563880029975843819067805325249951148030123348831370989446460039009552391345973411361880651718973781442560 : Int) = (-636396555894881573371490762831886785205787162988395232900448520676609172285672015167375056340670645703991896559835237337364828981188050332523941428947777 : Int) * 159890542357754925673495128109066920608646424342411308071670898303776217956001000141785552025467268965265640980300870547587312920905 * 49730670683302113548581995141805549571017783055901161455090469887619414642277271839055093151796934017989935637072900952569926789297488739122163159662592 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G000082P03LogY * q11EdgeS001G000082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G000082P03LogY) * q11EdgeS001G000082P03LogP6) / ((1 : Rat) - (q11EdgeS001G000082P03LogY ^ 2))))) = N3.frac (-636396555894881573371490762831886785205787162988395232900448520676609172285672015167375056340670645703991896559835237337364828981188050332523941428947777) (2735186887581616245172009732799305226405978068074563880029975843819067805325249951148030123348831370989446460039009552391345973411361880651718973781442560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G000082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2735186887581616245172009732799305226405978068074563880029975843819067805325249951148030123348831370989446460039009552391345973411361880651718973781442560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (260847748525773643986893628387384913101766402060943973544118484861285000355267520060351383528597962473816534046078639258513066617141902985736749056000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-636396555894881573371490762831886785205787162988395232900448520676609172285672015167375056340670645703991896559835237337364828981188050332523941428947777 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 2735186887581616245172009732799305226405978068074563880029975843819067805325249951148030123348831370989446460039009552391345973411361880651718973781442560) * (260847748525773643986893628387384913101766402060943973544118484861285000355267520060351383528597962473816534046078639258513066617141902985736749056000000000000000000000 : Int) = (300920257851464958491827217683838511135046789187632559758937716007942120447054589856540206642610008246130129530171672453411070458953349251155029563810875832168648680079 : Int) * 2735186887581616245172009732799305226405978068074563880029975843819067805325249951148030123348831370989446460039009552391345973411361880651718973781442560 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G000082P03LogY * q11EdgeS001G000082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G000082P03LogY) * q11EdgeS001G000082P03LogP6) / ((1 : Rat) - (q11EdgeS001G000082P03LogY ^ 2))))) + ((q11EdgeS001G000082P03LogK : Rat) * L2.lo)) = N3.frac (300920257851464958491827217683838511135046789187632559758937716007942120447054589856540206642610008246130129530171672453411070458953349251155029563810875832168648680079) (260847748525773643986893628387384913101766402060943973544118484861285000355267520060351383528597962473816534046078639258513066617141902985736749056000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (159890542357754925673495128109066920608646424342411308071670898303776217956001000141785552025467268965265640980300870547587312920905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (49730670683302113548581995141805549571017783055901161455090469887619414642277271839055093151796934017989935637072900952569926789297488739122163159662592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2735186887581616245172009732799305226405978068074563880029975843819067805325249951148030123348831370989446460039009552391345973411361880651718973781442560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-37201768894852470955275709834386045919717809079200172682795986096939860989637381534786115167006798921869304561489414806763736445736 : Int) * 49730670683302113548581995141805549571017783055901161455090469887619414642277271839055093151796934017989935637072900952569926789297488739122163159662592 + (67978192126989984794204746314119858022011943909381534102453918802096559054466851583040352261416862874446612100929108901791310823331637068871 : Int) * 159890542357754925673495128109066920608646424342411308071670898303776217956001000141785552025467268965265640980300870547587312920905) * (2735186887581616245172009732799305226405978068074563880029975843819067805325249951148030123348831370989446460039009552391345973411361880651718973781442560 : Int) = (-636396555887403972237521864504524263111233978605973919070416551925339241217441393671383702666536206955236041643646110006262627001991006141957461351371967 : Int) * 159890542357754925673495128109066920608646424342411308071670898303776217956001000141785552025467268965265640980300870547587312920905 * 49730670683302113548581995141805549571017783055901161455090469887619414642277271839055093151796934017989935637072900952569926789297488739122163159662592 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G000082P03LogY * q11EdgeS001G000082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G000082P03LogY) * q11EdgeS001G000082P03LogP6) / ((1 : Rat) - (q11EdgeS001G000082P03LogY ^ 2))))) = N3.frac (-636396555887403972237521864504524263111233978605973919070416551925339241217441393671383702666536206955236041643646110006262627001991006141957461351371967) (2735186887581616245172009732799305226405978068074563880029975843819067805325249951148030123348831370989446460039009552391345973411361880651718973781442560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2735186887581616245172009732799305226405978068074563880029975843819067805325249951148030123348831370989446460039009552391345973411361880651718973781442560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (871269338212 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2735186887581616245172009732799305226405978068074563880029975843819067805325249951148030123348831370989446460039009552391345973411361880651718973781442560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-636396555887403972237521864504524263111233978605973919070416551925339241217441393671383702666536206955236041643646110006262627001991006141957461351371967 : Int) * 871269338212 + (1 : Int) * 2735186887581616245172009732799305226405978068074563880029975843819067805325249951148030123348831370989446460039009552391345973411361880651718973781442560) * (2735186887581616245172009732799305226405978068074563880029975843819067805325249951148030123348831370989446460039009552391345973411361880651718973781442560 : Int) = (-636396555884264659550133246731950218086119588914135908522402861073003664841260087479732995180583016971260322881020959432718080171169442161615494678353087 : Int) * 2735186887581616245172009732799305226405978068074563880029975843819067805325249951148030123348831370989446460039009552391345973411361880651718973781442560 * 871269338212 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G000082P03LogY * q11EdgeS001G000082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G000082P03LogY) * q11EdgeS001G000082P03LogP6) / ((1 : Rat) - (q11EdgeS001G000082P03LogY ^ 2))))) + ((q11EdgeS001G000082P03LogUp - q11EdgeS001G000082P03LogDown) / q11EdgeS001G000082P03LogDown)) = N3.frac (-636396555884264659550133246731950218086119588914135908522402861073003664841260087479732995180583016971260322881020959432718080171169442161615494678353087) (2735186887581616245172009732799305226405978068074563880029975843819067805325249951148030123348831370989446460039009552391345973411361880651718973781442560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G000082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2735186887581616245172009732799305226405978068074563880029975843819067805325249951148030123348831370989446460039009552391345973411361880651718973781442560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (260847748525773643986893628387384913101766402060943973544118484861285000355267520060351383528597962473816534046078639258513066617141902985736749056000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-636396555884264659550133246731950218086119588914135908522402861073003664841260087479732995180583016971260322881020959432718080171169442161615494678353087 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 2735186887581616245172009732799305226405978068074563880029975843819067805325249951148030123348831370989446460039009552391345973411361880651718973781442560) * (260847748525773643986893628387384913101766402060943973544118484861285000355267520060351383528597962473816534046078639258513066617141902985736749056000000000000000000000 : Int) = (300920257852477466295441632840689306843704205868908684220193515848845844660127545882167361638598675604054365248470769576235323706223611709545374059337896645281235459441 : Int) * 2735186887581616245172009732799305226405978068074563880029975843819067805325249951148030123348831370989446460039009552391345973411361880651718973781442560 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G000082P03LogY * q11EdgeS001G000082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G000082P03LogY) * q11EdgeS001G000082P03LogP6) / ((1 : Rat) - (q11EdgeS001G000082P03LogY ^ 2))))) + ((q11EdgeS001G000082P03LogUp - q11EdgeS001G000082P03LogDown) / q11EdgeS001G000082P03LogDown)) + ((q11EdgeS001G000082P03LogK : Rat) * L2.hi)) = N3.frac (300920257852477466295441632840689306843704205868908684220193515848845844660127545882167361638598675604054365248470769576235323706223611709545374059337896645281235459441) (260847748525773643986893628387384913101766402060943973544118484861285000355267520060351383528597962473816534046078639258513066617141902985736749056000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (260847748525773643986893628387384913101766402060943973544118484861285000355267520060351383528597962473816534046078639258513066617141902985736749056000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1268423148794 : Int) * 260847748525773643986893628387384913101766402060943973544118484861285000355267520060351383528597962473816534046078639258513066617141902985736749056000000000000000000000 ≤ (300920257851464958491827217683838511135046789187632559758937716007942120447054589856540206642610008246130129530171672453411070458953349251155029563810875832168648680079 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 150603966822057922235898002178991476037426457478201845720512941064208458710118115788963938720303679050208987548336275074206186495019896262572309575969494387935154274304 rfl
  have hInt115 : (300920257851464958491827217683838511135046789187632559758937716007942120447054589856540206642610008246130129530171672453411070458953349251155029563810875832168648680079 : Int) * 1099511627776 < ((1268423148794 : Int)+1) * 260847748525773643986893628387384913101766402060943973544118484861285000355267520060351383528597962473816534046078639258513066617141902985736749056000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 110243781703715721750995626208393437064339944582742127823605543797076541645149404271387444808294283423607546497742364184306880122122006723164439480030505612064845725695 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G000082P03LogY * q11EdgeS001G000082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G000082P03LogY) * q11EdgeS001G000082P03LogP6) / ((1 : Rat) - (q11EdgeS001G000082P03LogY ^ 2))))) + ((q11EdgeS001G000082P03LogK : Rat) * L2.lo))) = N3.frac (1268423148794) 1099511627776 := root129_rdn_cert (1268423148794 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (260847748525773643986893628387384913101766402060943973544118484861285000355267520060351383528597962473816534046078639258513066617141902985736749056000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1268423148799 : Int)-1) * 260847748525773643986893628387384913101766402060943973544118484861285000355267520060351383528597962473816534046078639258513066617141902985736749056000000000000000000000 < (300920257852477466295441632840689306843704205868908684220193515848845844660127545882167361638598675604054365248470769576235323706223611709545374059337896645281235459441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 220477076006951491655588236216203494395368236554561479736934638035498996070428796454908801766185456262703718911634608317934024249963429397941518569220869318305137033215 rfl
  have hInt119 : (300920257852477466295441632840689306843704205868908684220193515848845844660127545882167361638598675604054365248470769576235323706223611709545374059337896645281235459441 : Int) * 1099511627776 ≤ (1268423148799 : Int) * 260847748525773643986893628387384913101766402060943973544118484861285000355267520060351383528597962473816534046078639258513066617141902985736749056000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40370672518822152331305392171181418706398165506382493807183846825786004284838723605442581762412506211112815134444030940579042367178473587795230486779130681694862966784 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G000082P03LogY * q11EdgeS001G000082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G000082P03LogY) * q11EdgeS001G000082P03LogP6) / ((1 : Rat) - (q11EdgeS001G000082P03LogY ^ 2))))) + ((q11EdgeS001G000082P03LogUp - q11EdgeS001G000082P03LogDown) / q11EdgeS001G000082P03LogDown)) + ((q11EdgeS001G000082P03LogK : Rat) * L2.hi))) = N3.frac (1268423148799) 1099511627776 := root129_rup_cert (1268423148799 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G000082P03LogPositive.lo = N3.frac (634211574397) (549755813888) := rfl
  have hBridge122 : q11EdgeS001G000082P03LogPositive.hi = N3.frac (1268423148799) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1268423148794 : Int) * 549755813888 = (634211574397 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G000082P03LogY * q11EdgeS001G000082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G000082P03LogY) * q11EdgeS001G000082P03LogP6) / ((1 : Rat) - (q11EdgeS001G000082P03LogY ^ 2))))) + ((q11EdgeS001G000082P03LogK : Rat) * L2.lo))) = q11EdgeS001G000082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1268423148799 : Int) * 1099511627776 = (1268423148799 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G000082P03LogY * q11EdgeS001G000082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G000082P03LogY) * q11EdgeS001G000082P03LogP6) / ((1 : Rat) - (q11EdgeS001G000082P03LogY ^ 2))))) + ((q11EdgeS001G000082P03LogUp - q11EdgeS001G000082P03LogDown) / q11EdgeS001G000082P03LogDown)) + ((q11EdgeS001G000082P03LogK : Rat) * L2.hi))) = q11EdgeS001G000082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G000082P03LogValue : QI := ⟨((634211574397 : Rat) / 549755813888), ((1268423148799 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G000082P03LogValue_exact : logI q11EdgeS001G000082P03LogArgument = q11EdgeS001G000082P03LogValue := by
  refine q11LogI082_exact q11EdgeS001G000082P03LogArgument q11EdgeS001G000082P03LogK q11EdgeS001G000082P03LogPositive q11EdgeS001G000082P03LogValue q11EdgeS001G000082P03LogK_exact q11EdgeS001G000082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082P03LogArgument = N3.frac (310135077664557658078723086392232581792241) (97844922665668227198507843530363251562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97844922665668227198507843530363251562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97844922665668227198507843530363251562499 rfl
  have hInt7 : (0 : Int) * 97844922665668227198507843530363251562500 < (310135077664557658078723086392232581792241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 310135077664557658078723086392232581792240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G000082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G000082P03LogPositive.lo = N3.frac (634211574397) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G000082P03LogPositive.hi = N3.frac (1268423148799) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G000082P03LogValue.lo = N3.frac (634211574397) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G000082P03LogValue.hi = N3.frac (1268423148799) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (634211574397 : Int) * 549755813888 = (634211574397 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G000082P03LogPositive.lo = q11EdgeS001G000082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1268423148799 : Int) * 1099511627776 = (1268423148799 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G000082P03LogPositive.hi = q11EdgeS001G000082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G000082P03AtanMagnitude : Rat := ((185484532813243655693 : Rat) / 7412230493750000000)
def q11EdgeS001G000082P03AtanReduced : Rat := ((7412230493750000000 : Rat) / 185484532813243655693)
def q11EdgeS001G000082P03AtanRatio : Rat := ((7412230493750000000 : Rat) / 185484532813243655693)
def q11EdgeS001G000082P03AtanDown : Rat := ((43938076625 : Rat) / 1099511627776)
def q11EdgeS001G000082P03AtanUp : Rat := ((21969038313 : Rat) / 549755813888)
def q11EdgeS001G000082P03AtanIndex : Nat := 0
theorem q11EdgeS001G000082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G000082P03AtanArgument = q11EdgeS001G000082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS001G000082P03AtanArgument = N3.frac (185484532813243655693) (7412230493750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7412230493750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7412230493749999999 rfl
  have hInt5 : (0 : Int) * 7412230493750000000 ≤ (185484532813243655693 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 185484532813243655693 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G000082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G000082P03AtanMagnitude = N3.frac (185484532813243655693) (7412230493750000000) := rfl
  have hInt8 : (7412230493750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7412230493750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (185484532813243655693 : Int) * 7412230493750000000 = (185484532813243655693 : Int) * 7412230493750000000 := rfl
  have hBridge11 : q11EdgeS001G000082P03AtanArgument = q11EdgeS001G000082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G000082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS001G000082P03AtanMagnitude = q11EdgeS001G000082P03AtanReduced := by
  have hBridge1 : q11EdgeS001G000082P03AtanMagnitude = N3.frac (185484532813243655693) (7412230493750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7412230493750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7412230493749999999 rfl
  have hInt5 : (1 : Int) * 7412230493750000000 < (185484532813243655693 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 178072302319493655692 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G000082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (7412230493750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (185484532813243655693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (185484532813243655693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 7412230493750000000 * (185484532813243655693 : Int) = (7412230493750000000 : Int) * 1 * (185484532813243655693 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G000082P03AtanMagnitude) = N3.frac (7412230493750000000) (185484532813243655693) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G000082P03AtanReduced = N3.frac (7412230493750000000) (185484532813243655693) := rfl
  have hInt14 : (185484532813243655693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (185484532813243655693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7412230493750000000 : Int) * 185484532813243655693 = (7412230493750000000 : Int) * 185484532813243655693 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G000082P03AtanMagnitude) = q11EdgeS001G000082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G000082P03AtanIndex_exact : atIdx q11EdgeS001G000082P03AtanReduced = q11EdgeS001G000082P03AtanIndex := by
  have hBridge1 : q11EdgeS001G000082P03AtanReduced = N3.frac (7412230493750000000) (185484532813243655693) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (185484532813243655693 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 185484532813243655692 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (7412230493750000000 : Int) * 8 < (1 : Int) * 185484532813243655693 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126186688863243655692 rfl
  have hBridge13 : q11EdgeS001G000082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G000082P03AtanIndex]
theorem q11EdgeS001G000082P03AtanRatio_exact : (q11EdgeS001G000082P03AtanReduced - (q11EdgeS001G000082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS001G000082P03AtanReduced * ((q11EdgeS001G000082P03AtanIndex : Rat) / 4)) = q11EdgeS001G000082P03AtanRatio := by
  have hBridge1 : q11EdgeS001G000082P03AtanReduced = N3.frac (7412230493750000000) (185484532813243655693) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G000082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G000082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G000082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G000082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (185484532813243655693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (185484532813243655693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((7412230493750000000 : Int) * 1 - (0 : Int) * 185484532813243655693) * (185484532813243655693 : Int) = (7412230493750000000 : Int) * 185484532813243655693 * 1 := rfl
  have hBridge16 : (q11EdgeS001G000082P03AtanReduced - ((q11EdgeS001G000082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (7412230493750000000) (185484532813243655693) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (185484532813243655693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7412230493750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 185484532813243655693 * 1 := rfl
  have hBridge22 : (q11EdgeS001G000082P03AtanReduced * ((q11EdgeS001G000082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G000082P03AtanReduced * ((q11EdgeS001G000082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (185484532813243655693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (185484532813243655693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (7412230493750000000 : Int) * 1 * (185484532813243655693 : Int) = (7412230493750000000 : Int) * 185484532813243655693 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G000082P03AtanReduced - ((q11EdgeS001G000082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G000082P03AtanReduced * ((q11EdgeS001G000082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (7412230493750000000) (185484532813243655693) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G000082P03AtanRatio = N3.frac (7412230493750000000) (185484532813243655693) := rfl
  have hInt35 : (185484532813243655693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (185484532813243655693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (7412230493750000000 : Int) * 185484532813243655693 = (7412230493750000000 : Int) * 185484532813243655693 := rfl
  have hBridge38 : ((q11EdgeS001G000082P03AtanReduced - ((q11EdgeS001G000082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G000082P03AtanReduced * ((q11EdgeS001G000082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G000082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G000082P03AtanDown_exact : rdn q11EdgeS001G000082P03AtanRatio = q11EdgeS001G000082P03AtanDown := by
  have hBridge1 : q11EdgeS001G000082P03AtanRatio = N3.frac (7412230493750000000) (185484532813243655693) := rfl
  have hInt2 : 0 < (185484532813243655693 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (43938076625 : Int) * 185484532813243655693 ≤ (7412230493750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 133340135765848523875 rfl
  have hInt4 : (7412230493750000000 : Int) * 1099511627776 < ((43938076625 : Int)+1) * 185484532813243655693 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52144397047395131817 rfl
  have hBridge5 : (rdn q11EdgeS001G000082P03AtanRatio) = N3.frac (43938076625) 1099511627776 := root129_rdn_cert (43938076625 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G000082P03AtanDown = N3.frac (43938076625) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (43938076625 : Int) * 1099511627776 = (43938076625 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G000082P03AtanRatio) = q11EdgeS001G000082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G000082P03AtanUp_exact : rup q11EdgeS001G000082P03AtanRatio = q11EdgeS001G000082P03AtanUp := by
  have hBridge1 : q11EdgeS001G000082P03AtanRatio = N3.frac (7412230493750000000) (185484532813243655693) := rfl
  have hInt2 : 0 < (185484532813243655693 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((43938076626 : Int)-1) * 185484532813243655693 < (7412230493750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 133340135765848523874 rfl
  have hInt4 : (7412230493750000000 : Int) * 1099511627776 ≤ (43938076626 : Int) * 185484532813243655693 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52144397047395131818 rfl
  have hBridge5 : (rup q11EdgeS001G000082P03AtanRatio) = N3.frac (43938076626) 1099511627776 := root129_rup_cert (43938076626 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G000082P03AtanUp = N3.frac (21969038313) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (43938076626 : Int) * 549755813888 = (21969038313 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G000082P03AtanRatio) = q11EdgeS001G000082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G000082P03AtanH0 : Rat := ((1788547516434910765245445895356940366043777104876170765320584117112722353320851307353510600520253637292253988350795537300193 : Rat) / (693 * 2 ^ 400))
def q11EdgeS001G000082P03AtanH1 : Rat := ((492940780025542970903969170663510344659542296897790670748010490382071792023493147545527422498858431 : Rat) / (693 * 2 ^ 320))
def q11EdgeS001G000082P03AtanH2 : Rat := ((1223030101530990933139931878651527617009192223944610535287511576860142457893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G000082P03AtanH3 : Rat := ((144509186809172063489209428600385816839709616863999 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G000082P03AtanH4 : Rat := ((13280809024563381579252311 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G000082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G000082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G000082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G000082P03AtanP1 : Rat := ((1930554577504371390625 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G000082P03AtanP2 : Rat := ((3727040976723081922612287780930996337890625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G000082P03AtanP3 : Rat := ((7195256018159109107591291056761266522065846599249301910400390625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G000082P03AtanP4 : Rat := ((13890834442172944485684562508076552094928897451931232864259615509290754795074462890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G000082P03AtanP5 : Rat := ((26817014017692359286945657285205435310537229839464024113677795449338776828864496992760337889194488525390625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G000082P03AtanP6 : Rat := ((51771709166854877851855008629220662097778793041862388309464751654864950004513195988087120163980600844384753145277500152587890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G000082P03AtanH6_exact : hsum (-q11EdgeS001G000082P03AtanDown ^ 2) 6 0 = q11EdgeS001G000082P03AtanH6 := by
  have hBridge1 : q11EdgeS001G000082P03AtanDown = N3.frac (43938076625) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43938076625 : Int) * (43938076625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1930554577504371390625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G000082P03AtanDown * q11EdgeS001G000082P03AtanDown) = N3.frac (1930554577504371390625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P03AtanDown ^ 2) = (q11EdgeS001G000082P03AtanDown * q11EdgeS001G000082P03AtanDown) := pow_two q11EdgeS001G000082P03AtanDown
  have hBridge8 : (q11EdgeS001G000082P03AtanDown ^ 2) = N3.frac (1930554577504371390625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082P03AtanDown ^ 2)) = N3.frac (-1930554577504371390625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1930554577504371390625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G000082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G000082P03AtanH5_exact : hsum (-q11EdgeS001G000082P03AtanDown ^ 2) 5 1 = q11EdgeS001G000082P03AtanH5 := by
  have hBridge1 : q11EdgeS001G000082P03AtanDown = N3.frac (43938076625) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43938076625 : Int) * (43938076625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1930554577504371390625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G000082P03AtanDown * q11EdgeS001G000082P03AtanDown) = N3.frac (1930554577504371390625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P03AtanDown ^ 2) = (q11EdgeS001G000082P03AtanDown * q11EdgeS001G000082P03AtanDown) := pow_two q11EdgeS001G000082P03AtanDown
  have hBridge8 : (q11EdgeS001G000082P03AtanDown ^ 2) = N3.frac (1930554577504371390625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082P03AtanDown ^ 2)) = N3.frac (-1930554577504371390625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1930554577504371390625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G000082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1930554577504371390625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G000082P03AtanDown ^ 2)) * q11EdgeS001G000082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G000082P03AtanDown ^ 2)) * q11EdgeS001G000082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G000082P03AtanDown ^ 2)) * q11EdgeS001G000082P03AtanH6)) = q11EdgeS001G000082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G000082P03AtanDown ^ 2) 5 0 q11EdgeS001G000082P03AtanH6 q11EdgeS001G000082P03AtanH5 q11EdgeS001G000082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5541be709f89692f : q11EdgeS001G000082P03AtanH4 = N3.frac (13280809024563381579252311) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G000082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P03AtanH4_exact : hsum (-q11EdgeS001G000082P03AtanDown ^ 2) 4 2 = q11EdgeS001G000082P03AtanH4 := by
  have hBridge1 : q11EdgeS001G000082P03AtanDown = N3.frac (43938076625) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43938076625 : Int) * (43938076625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1930554577504371390625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G000082P03AtanDown * q11EdgeS001G000082P03AtanDown) = N3.frac (1930554577504371390625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P03AtanDown ^ 2) = (q11EdgeS001G000082P03AtanDown * q11EdgeS001G000082P03AtanDown) := pow_two q11EdgeS001G000082P03AtanDown
  have hBridge8 : (q11EdgeS001G000082P03AtanDown ^ 2) = N3.frac (1930554577504371390625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082P03AtanDown ^ 2)) = N3.frac (-1930554577504371390625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1930554577504371390625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082P03AtanH4 = N3.frac (13280809024563381579252311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5541be709f89692f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G000082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1930554577504371390625 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1930554577504371390625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G000082P03AtanDown ^ 2)) * q11EdgeS001G000082P03AtanH5) = N3.frac (-1930554577504371390625) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1930554577504371390625 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13280809024563381579252311 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G000082P03AtanDown ^ 2)) * q11EdgeS001G000082P03AtanH5)) = N3.frac (13280809024563381579252311) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13280809024563381579252311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13280809024563381579252311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G000082P03AtanDown ^ 2)) * q11EdgeS001G000082P03AtanH5)) = q11EdgeS001G000082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G000082P03AtanDown ^ 2) 4 1 q11EdgeS001G000082P03AtanH5 q11EdgeS001G000082P03AtanH4 q11EdgeS001G000082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_578c6f8d86cbdf49 : q11EdgeS001G000082P03AtanH3 = N3.frac (144509186809172063489209428600385816839709616863999) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G000082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P03AtanH3_exact : hsum (-q11EdgeS001G000082P03AtanDown ^ 2) 3 3 = q11EdgeS001G000082P03AtanH3 := by
  have hBridge1 : q11EdgeS001G000082P03AtanDown = N3.frac (43938076625) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43938076625 : Int) * (43938076625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1930554577504371390625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G000082P03AtanDown * q11EdgeS001G000082P03AtanDown) = N3.frac (1930554577504371390625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P03AtanDown ^ 2) = (q11EdgeS001G000082P03AtanDown * q11EdgeS001G000082P03AtanDown) := pow_two q11EdgeS001G000082P03AtanDown
  have hBridge8 : (q11EdgeS001G000082P03AtanDown ^ 2) = N3.frac (1930554577504371390625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082P03AtanDown ^ 2)) = N3.frac (-1930554577504371390625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1930554577504371390625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082P03AtanH3 = N3.frac (144509186809172063489209428600385816839709616863999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_578c6f8d86cbdf49
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G000082P03AtanH4 = N3.frac (13280809024563381579252311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5541be709f89692f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1930554577504371390625 : Int) * (13280809024563381579252311 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-25639326655332201850767119789457443746814984375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G000082P03AtanDown ^ 2)) * q11EdgeS001G000082P03AtanH4) = N3.frac (-25639326655332201850767119789457443746814984375) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-25639326655332201850767119789457443746814984375 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144509186809172063489209428600385816839709616863999 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G000082P03AtanDown ^ 2)) * q11EdgeS001G000082P03AtanH4)) = N3.frac (144509186809172063489209428600385816839709616863999) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144509186809172063489209428600385816839709616863999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144509186809172063489209428600385816839709616863999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G000082P03AtanDown ^ 2)) * q11EdgeS001G000082P03AtanH4)) = q11EdgeS001G000082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G000082P03AtanDown ^ 2) 3 2 q11EdgeS001G000082P03AtanH4 q11EdgeS001G000082P03AtanH3 q11EdgeS001G000082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_da597ca62d6cca45 : q11EdgeS001G000082P03AtanH2 = N3.frac (1223030101530990933139931878651527617009192223944610535287511576860142457893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G000082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P03AtanH2_exact : hsum (-q11EdgeS001G000082P03AtanDown ^ 2) 2 4 = q11EdgeS001G000082P03AtanH2 := by
  have hBridge1 : q11EdgeS001G000082P03AtanDown = N3.frac (43938076625) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43938076625 : Int) * (43938076625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1930554577504371390625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G000082P03AtanDown * q11EdgeS001G000082P03AtanDown) = N3.frac (1930554577504371390625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P03AtanDown ^ 2) = (q11EdgeS001G000082P03AtanDown * q11EdgeS001G000082P03AtanDown) := pow_two q11EdgeS001G000082P03AtanDown
  have hBridge8 : (q11EdgeS001G000082P03AtanDown ^ 2) = N3.frac (1930554577504371390625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082P03AtanDown ^ 2)) = N3.frac (-1930554577504371390625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1930554577504371390625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082P03AtanH2 = N3.frac (1223030101530990933139931878651527617009192223944610535287511576860142457893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_da597ca62d6cca45
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G000082P03AtanH3 = N3.frac (144509186809172063489209428600385816839709616863999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_578c6f8d86cbdf49
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1930554577504371390625 : Int) * (144509186809172063489209428600385816839709616863999 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-278982872085881452258657872662982891850823318038680538152304127128609375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G000082P03AtanDown ^ 2)) * q11EdgeS001G000082P03AtanH3) = N3.frac (-278982872085881452258657872662982891850823318038680538152304127128609375) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-278982872085881452258657872662982891850823318038680538152304127128609375 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223030101530990933139931878651527617009192223944610535287511576860142457893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G000082P03AtanDown ^ 2)) * q11EdgeS001G000082P03AtanH3)) = N3.frac (1223030101530990933139931878651527617009192223944610535287511576860142457893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223030101530990933139931878651527617009192223944610535287511576860142457893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223030101530990933139931878651527617009192223944610535287511576860142457893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G000082P03AtanDown ^ 2)) * q11EdgeS001G000082P03AtanH3)) = q11EdgeS001G000082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G000082P03AtanDown ^ 2) 2 3 q11EdgeS001G000082P03AtanH3 q11EdgeS001G000082P03AtanH2 q11EdgeS001G000082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c056d73f8fb2f951 : q11EdgeS001G000082P03AtanH1 = N3.frac (492940780025542970903969170663510344659542296897790670748010490382071792023493147545527422498858431) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G000082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P03AtanH1_exact : hsum (-q11EdgeS001G000082P03AtanDown ^ 2) 1 5 = q11EdgeS001G000082P03AtanH1 := by
  have hBridge1 : q11EdgeS001G000082P03AtanDown = N3.frac (43938076625) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43938076625 : Int) * (43938076625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1930554577504371390625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G000082P03AtanDown * q11EdgeS001G000082P03AtanDown) = N3.frac (1930554577504371390625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P03AtanDown ^ 2) = (q11EdgeS001G000082P03AtanDown * q11EdgeS001G000082P03AtanDown) := pow_two q11EdgeS001G000082P03AtanDown
  have hBridge8 : (q11EdgeS001G000082P03AtanDown ^ 2) = N3.frac (1930554577504371390625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082P03AtanDown ^ 2)) = N3.frac (-1930554577504371390625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1930554577504371390625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082P03AtanH1 = N3.frac (492940780025542970903969170663510344659542296897790670748010490382071792023493147545527422498858431) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c056d73f8fb2f951
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G000082P03AtanH2 = N3.frac (1223030101530990933139931878651527617009192223944610535287511576860142457893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_da597ca62d6cca45
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1930554577504371390625 : Int) * (1223030101530990933139931878651527617009192223944610535287511576860142457893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-472225272187258129280843461656193813682447766596119109756121024860964631834819509776819583490625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G000082P03AtanDown ^ 2)) * q11EdgeS001G000082P03AtanH2) = N3.frac (-472225272187258129280843461656193813682447766596119109756121024860964631834819509776819583490625) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-472225272187258129280843461656193813682447766596119109756121024860964631834819509776819583490625 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (492940780025542970903969170663510344659542296897790670748010490382071792023493147545527422498858431 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G000082P03AtanDown ^ 2)) * q11EdgeS001G000082P03AtanH2)) = N3.frac (492940780025542970903969170663510344659542296897790670748010490382071792023493147545527422498858431) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (492940780025542970903969170663510344659542296897790670748010490382071792023493147545527422498858431 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (492940780025542970903969170663510344659542296897790670748010490382071792023493147545527422498858431 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G000082P03AtanDown ^ 2)) * q11EdgeS001G000082P03AtanH2)) = q11EdgeS001G000082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G000082P03AtanDown ^ 2) 1 4 q11EdgeS001G000082P03AtanH2 q11EdgeS001G000082P03AtanH1 q11EdgeS001G000082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a3b942d5c0f5fe62 : q11EdgeS001G000082P03AtanH0 = N3.frac (1788547516434910765245445895356940366043777104876170765320584117112722353320851307353510600520253637292253988350795537300193) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G000082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P03AtanH0_exact : hsum (-q11EdgeS001G000082P03AtanDown ^ 2) 0 6 = q11EdgeS001G000082P03AtanH0 := by
  have hBridge1 : q11EdgeS001G000082P03AtanDown = N3.frac (43938076625) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43938076625 : Int) * (43938076625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1930554577504371390625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G000082P03AtanDown * q11EdgeS001G000082P03AtanDown) = N3.frac (1930554577504371390625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P03AtanDown ^ 2) = (q11EdgeS001G000082P03AtanDown * q11EdgeS001G000082P03AtanDown) := pow_two q11EdgeS001G000082P03AtanDown
  have hBridge8 : (q11EdgeS001G000082P03AtanDown ^ 2) = N3.frac (1930554577504371390625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082P03AtanDown ^ 2)) = N3.frac (-1930554577504371390625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1930554577504371390625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082P03AtanH0 = N3.frac (1788547516434910765245445895356940366043777104876170765320584117112722353320851307353510600520253637292253988350795537300193) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a3b942d5c0f5fe62
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G000082P03AtanH1 = N3.frac (492940780025542970903969170663510344659542296897790670748010490382071792023493147545527422498858431) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c056d73f8fb2f951
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1930554577504371390625 : Int) * (492940780025542970903969170663510344659542296897790670748010490382071792023493147545527422498858431 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-951649079316887386106090841146862866709009554481129071062816969946448736819640524833629302881879892826909826318475609375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G000082P03AtanDown ^ 2)) * q11EdgeS001G000082P03AtanH1) = N3.frac (-951649079316887386106090841146862866709009554481129071062816969946448736819640524833629302881879892826909826318475609375) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-951649079316887386106090841146862866709009554481129071062816969946448736819640524833629302881879892826909826318475609375 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1788547516434910765245445895356940366043777104876170765320584117112722353320851307353510600520253637292253988350795537300193 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G000082P03AtanDown ^ 2)) * q11EdgeS001G000082P03AtanH1)) = N3.frac (1788547516434910765245445895356940366043777104876170765320584117112722353320851307353510600520253637292253988350795537300193) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1788547516434910765245445895356940366043777104876170765320584117112722353320851307353510600520253637292253988350795537300193 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1788547516434910765245445895356940366043777104876170765320584117112722353320851307353510600520253637292253988350795537300193 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G000082P03AtanDown ^ 2)) * q11EdgeS001G000082P03AtanH1)) = q11EdgeS001G000082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G000082P03AtanDown ^ 2) 0 5 q11EdgeS001G000082P03AtanH1 q11EdgeS001G000082P03AtanH0 q11EdgeS001G000082P03AtanH1_exact hBridge33
theorem q11EdgeS001G000082P03AtanP0_exact : (q11EdgeS001G000082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G000082P03AtanP0 := by
  have hBridge1 : q11EdgeS001G000082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G000082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_238dc165c316b32c : q11EdgeS001G000082P03AtanP1 = N3.frac (1930554577504371390625) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G000082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P03AtanP1_exact : (q11EdgeS001G000082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G000082P03AtanP1 := by
  have hBridge1 : q11EdgeS001G000082P03AtanP1 = N3.frac (1930554577504371390625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_238dc165c316b32c
  have hBridge2 : q11EdgeS001G000082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G000082P03AtanDown = N3.frac (43938076625) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43938076625 : Int) * (43938076625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1930554577504371390625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G000082P03AtanDown * q11EdgeS001G000082P03AtanDown) = N3.frac (1930554577504371390625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082P03AtanDown ^ 2) = (q11EdgeS001G000082P03AtanDown * q11EdgeS001G000082P03AtanDown) := pow_two q11EdgeS001G000082P03AtanDown
  have hBridge10 : (q11EdgeS001G000082P03AtanDown ^ 2) = N3.frac (1930554577504371390625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1930554577504371390625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1930554577504371390625 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082P03AtanP0 * (q11EdgeS001G000082P03AtanDown ^ 2)) = N3.frac (1930554577504371390625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1930554577504371390625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1930554577504371390625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G000082P03AtanP0 * (q11EdgeS001G000082P03AtanDown ^ 2)) = q11EdgeS001G000082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082P03AtanDown ^ 2) 0 q11EdgeS001G000082P03AtanP0 q11EdgeS001G000082P03AtanP1 q11EdgeS001G000082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_529863366c6b32a0 : q11EdgeS001G000082P03AtanP2 = N3.frac (3727040976723081922612287780930996337890625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G000082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P03AtanP2_exact : (q11EdgeS001G000082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G000082P03AtanP2 := by
  have hBridge1 : q11EdgeS001G000082P03AtanP2 = N3.frac (3727040976723081922612287780930996337890625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_529863366c6b32a0
  have hBridge2 : q11EdgeS001G000082P03AtanP1 = N3.frac (1930554577504371390625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_238dc165c316b32c
  have hBridge3 : q11EdgeS001G000082P03AtanDown = N3.frac (43938076625) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43938076625 : Int) * (43938076625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1930554577504371390625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G000082P03AtanDown * q11EdgeS001G000082P03AtanDown) = N3.frac (1930554577504371390625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082P03AtanDown ^ 2) = (q11EdgeS001G000082P03AtanDown * q11EdgeS001G000082P03AtanDown) := pow_two q11EdgeS001G000082P03AtanDown
  have hBridge10 : (q11EdgeS001G000082P03AtanDown ^ 2) = N3.frac (1930554577504371390625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1930554577504371390625 : Int) * (1930554577504371390625 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (3727040976723081922612287780930996337890625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082P03AtanP1 * (q11EdgeS001G000082P03AtanDown ^ 2)) = N3.frac (3727040976723081922612287780930996337890625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3727040976723081922612287780930996337890625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (3727040976723081922612287780930996337890625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G000082P03AtanP1 * (q11EdgeS001G000082P03AtanDown ^ 2)) = q11EdgeS001G000082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082P03AtanDown ^ 2) 1 q11EdgeS001G000082P03AtanP1 q11EdgeS001G000082P03AtanP2 q11EdgeS001G000082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_295fbd2676bae610 : q11EdgeS001G000082P03AtanP3 = N3.frac (7195256018159109107591291056761266522065846599249301910400390625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G000082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P03AtanP3_exact : (q11EdgeS001G000082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G000082P03AtanP3 := by
  have hBridge1 : q11EdgeS001G000082P03AtanP3 = N3.frac (7195256018159109107591291056761266522065846599249301910400390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_295fbd2676bae610
  have hBridge2 : q11EdgeS001G000082P03AtanP2 = N3.frac (3727040976723081922612287780930996337890625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_529863366c6b32a0
  have hBridge3 : q11EdgeS001G000082P03AtanDown = N3.frac (43938076625) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43938076625 : Int) * (43938076625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1930554577504371390625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G000082P03AtanDown * q11EdgeS001G000082P03AtanDown) = N3.frac (1930554577504371390625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082P03AtanDown ^ 2) = (q11EdgeS001G000082P03AtanDown * q11EdgeS001G000082P03AtanDown) := pow_two q11EdgeS001G000082P03AtanDown
  have hBridge10 : (q11EdgeS001G000082P03AtanDown ^ 2) = N3.frac (1930554577504371390625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3727040976723081922612287780930996337890625 : Int) * (1930554577504371390625 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (7195256018159109107591291056761266522065846599249301910400390625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082P03AtanP2 * (q11EdgeS001G000082P03AtanDown ^ 2)) = N3.frac (7195256018159109107591291056761266522065846599249301910400390625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7195256018159109107591291056761266522065846599249301910400390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (7195256018159109107591291056761266522065846599249301910400390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G000082P03AtanP2 * (q11EdgeS001G000082P03AtanDown ^ 2)) = q11EdgeS001G000082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082P03AtanDown ^ 2) 2 q11EdgeS001G000082P03AtanP2 q11EdgeS001G000082P03AtanP3 q11EdgeS001G000082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e8d423923680e5c7 : q11EdgeS001G000082P03AtanP4 = N3.frac (13890834442172944485684562508076552094928897451931232864259615509290754795074462890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G000082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P03AtanP4_exact : (q11EdgeS001G000082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G000082P03AtanP4 := by
  have hBridge1 : q11EdgeS001G000082P03AtanP4 = N3.frac (13890834442172944485684562508076552094928897451931232864259615509290754795074462890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e8d423923680e5c7
  have hBridge2 : q11EdgeS001G000082P03AtanP3 = N3.frac (7195256018159109107591291056761266522065846599249301910400390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_295fbd2676bae610
  have hBridge3 : q11EdgeS001G000082P03AtanDown = N3.frac (43938076625) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43938076625 : Int) * (43938076625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1930554577504371390625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G000082P03AtanDown * q11EdgeS001G000082P03AtanDown) = N3.frac (1930554577504371390625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082P03AtanDown ^ 2) = (q11EdgeS001G000082P03AtanDown * q11EdgeS001G000082P03AtanDown) := pow_two q11EdgeS001G000082P03AtanDown
  have hBridge10 : (q11EdgeS001G000082P03AtanDown ^ 2) = N3.frac (1930554577504371390625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7195256018159109107591291056761266522065846599249301910400390625 : Int) * (1930554577504371390625 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (13890834442172944485684562508076552094928897451931232864259615509290754795074462890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082P03AtanP3 * (q11EdgeS001G000082P03AtanDown ^ 2)) = N3.frac (13890834442172944485684562508076552094928897451931232864259615509290754795074462890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13890834442172944485684562508076552094928897451931232864259615509290754795074462890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (13890834442172944485684562508076552094928897451931232864259615509290754795074462890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G000082P03AtanP3 * (q11EdgeS001G000082P03AtanDown ^ 2)) = q11EdgeS001G000082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082P03AtanDown ^ 2) 3 q11EdgeS001G000082P03AtanP3 q11EdgeS001G000082P03AtanP4 q11EdgeS001G000082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_79346e0307ec6aa4 : q11EdgeS001G000082P03AtanP5 = N3.frac (26817014017692359286945657285205435310537229839464024113677795449338776828864496992760337889194488525390625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G000082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P03AtanP5_exact : (q11EdgeS001G000082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G000082P03AtanP5 := by
  have hBridge1 : q11EdgeS001G000082P03AtanP5 = N3.frac (26817014017692359286945657285205435310537229839464024113677795449338776828864496992760337889194488525390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_79346e0307ec6aa4
  have hBridge2 : q11EdgeS001G000082P03AtanP4 = N3.frac (13890834442172944485684562508076552094928897451931232864259615509290754795074462890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e8d423923680e5c7
  have hBridge3 : q11EdgeS001G000082P03AtanDown = N3.frac (43938076625) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43938076625 : Int) * (43938076625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1930554577504371390625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G000082P03AtanDown * q11EdgeS001G000082P03AtanDown) = N3.frac (1930554577504371390625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082P03AtanDown ^ 2) = (q11EdgeS001G000082P03AtanDown * q11EdgeS001G000082P03AtanDown) := pow_two q11EdgeS001G000082P03AtanDown
  have hBridge10 : (q11EdgeS001G000082P03AtanDown ^ 2) = N3.frac (1930554577504371390625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13890834442172944485684562508076552094928897451931232864259615509290754795074462890625 : Int) * (1930554577504371390625 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (26817014017692359286945657285205435310537229839464024113677795449338776828864496992760337889194488525390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082P03AtanP4 * (q11EdgeS001G000082P03AtanDown ^ 2)) = N3.frac (26817014017692359286945657285205435310537229839464024113677795449338776828864496992760337889194488525390625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26817014017692359286945657285205435310537229839464024113677795449338776828864496992760337889194488525390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (26817014017692359286945657285205435310537229839464024113677795449338776828864496992760337889194488525390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G000082P03AtanP4 * (q11EdgeS001G000082P03AtanDown ^ 2)) = q11EdgeS001G000082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082P03AtanDown ^ 2) 4 q11EdgeS001G000082P03AtanP4 q11EdgeS001G000082P03AtanP5 q11EdgeS001G000082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e7e655b92e0cfa5c : q11EdgeS001G000082P03AtanP6 = N3.frac (51771709166854877851855008629220662097778793041862388309464751654864950004513195988087120163980600844384753145277500152587890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G000082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P03AtanP6_exact : (q11EdgeS001G000082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G000082P03AtanP6 := by
  have hBridge1 : q11EdgeS001G000082P03AtanP6 = N3.frac (51771709166854877851855008629220662097778793041862388309464751654864950004513195988087120163980600844384753145277500152587890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e7e655b92e0cfa5c
  have hBridge2 : q11EdgeS001G000082P03AtanP5 = N3.frac (26817014017692359286945657285205435310537229839464024113677795449338776828864496992760337889194488525390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_79346e0307ec6aa4
  have hBridge3 : q11EdgeS001G000082P03AtanDown = N3.frac (43938076625) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43938076625 : Int) * (43938076625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1930554577504371390625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G000082P03AtanDown * q11EdgeS001G000082P03AtanDown) = N3.frac (1930554577504371390625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082P03AtanDown ^ 2) = (q11EdgeS001G000082P03AtanDown * q11EdgeS001G000082P03AtanDown) := pow_two q11EdgeS001G000082P03AtanDown
  have hBridge10 : (q11EdgeS001G000082P03AtanDown ^ 2) = N3.frac (1930554577504371390625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (26817014017692359286945657285205435310537229839464024113677795449338776828864496992760337889194488525390625 : Int) * (1930554577504371390625 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (51771709166854877851855008629220662097778793041862388309464751654864950004513195988087120163980600844384753145277500152587890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082P03AtanP5 * (q11EdgeS001G000082P03AtanDown ^ 2)) = N3.frac (51771709166854877851855008629220662097778793041862388309464751654864950004513195988087120163980600844384753145277500152587890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (51771709166854877851855008629220662097778793041862388309464751654864950004513195988087120163980600844384753145277500152587890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (51771709166854877851855008629220662097778793041862388309464751654864950004513195988087120163980600844384753145277500152587890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G000082P03AtanP5 * (q11EdgeS001G000082P03AtanDown ^ 2)) = q11EdgeS001G000082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082P03AtanDown ^ 2) 5 q11EdgeS001G000082P03AtanP5 q11EdgeS001G000082P03AtanP6 q11EdgeS001G000082P03AtanP5_exact hBridge19
def q11EdgeS001G000082P03AtanSeries : QI := ⟨((1235049971210399226736998697861065623603355652861401541182583542103567789178693985258962505578712331508078327302759156043780127410052248947557170455154964170875 : Rat) / (9009 * 2 ^ 520)), ((1235049971238523062579598035464933996213973871921347521935469128650743834269977287987989468122957702182002585966557252877219020440690145970150198052598961272709 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS001G000082P03AtanShifted : QI := ⟨((1235049971210399226736998697861065623603355652861401541182583542103567789178693985258962505578712331508078327302759156043780127410052248947557170455154964170875 : Rat) / (9009 * 2 ^ 520)), ((1235049971238523062579598035464933996213973871921347521935469128650743834269977287987989468122957702182002585966557252877219020440690145970150198052598961272709 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS001G000082P03AtanPositive : QI := ⟨((4514491051987253665457446390953087054112672806995546352652741370515383584581640067308755274992728849102304906180237995125902366563712877023415402561177952391404026640520999307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4514491051989935763464382630472603048176650819062125852802357272757534238532748056237410266036994508349498682136448675805978493540103002741316070473867887618998659604863749749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G000082P03AtanValue : QI := ⟨((420798528915 : Rat) / 274877906944), ((841597057831 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_e4c0c22bf81badc4 : q11EdgeS001G000082P03AtanSeries.lo = N3.frac (1235049971210399226736998697861065623603355652861401541182583542103567789178693985258962505578712331508078327302759156043780127410052248947557170455154964170875) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G000082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7ace093f2df22e34 : q11EdgeS001G000082P03AtanSeries.hi = N3.frac (1235049971238523062579598035464933996213973871921347521935469128650743834269977287987989468122957702182002585966557252877219020440690145970150198052598961272709) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G000082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P03AtanSeries_exact : atser q11EdgeS001G000082P03AtanRatio = q11EdgeS001G000082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G000082P03AtanRatio q11EdgeS001G000082P03AtanDown q11EdgeS001G000082P03AtanUp q11EdgeS001G000082P03AtanH0 q11EdgeS001G000082P03AtanP6 q11EdgeS001G000082P03AtanSeries
    q11EdgeS001G000082P03AtanDown_exact q11EdgeS001G000082P03AtanUp_exact q11EdgeS001G000082P03AtanH0_exact q11EdgeS001G000082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082P03AtanDown = N3.frac (43938076625) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G000082P03AtanUp = N3.frac (21969038313) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G000082P03AtanH0 = N3.frac (1788547516434910765245445895356940366043777104876170765320584117112722353320851307353510600520253637292253988350795537300193) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a3b942d5c0f5fe62
  have hBridge7 : q11EdgeS001G000082P03AtanP6 = N3.frac (51771709166854877851855008629220662097778793041862388309464751654864950004513195988087120163980600844384753145277500152587890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e7e655b92e0cfa5c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (43938076625 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43938076625 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G000082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (43938076625 : Int) * (1788547516434910765245445895356940366043777104876170765320584117112722353320851307353510600520253637292253988350795537300193 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (78585337824570556028391788682484977528787026538469852223240717627456768522561887952729974728408669179782013259119111697603925661288625 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G000082P03AtanDown * q11EdgeS001G000082P03AtanH0) = N3.frac (78585337824570556028391788682484977528787026538469852223240717627456768522561887952729974728408669179782013259119111697603925661288625) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (43938076625 : Int) * (51771709166854877851855008629220662097778793041862388309464751654864950004513195988087120163980600844384753145277500152587890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2274749324380484533309820767540733665285437850973366450246766470948051727325094901148214472940562204914116984678912558592855930328369140625 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G000082P03AtanDown * q11EdgeS001G000082P03AtanP6) = N3.frac (2274749324380484533309820767540733665285437850973366450246766470948051727325094901148214472940562204914116984678912558592855930328369140625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2274749324380484533309820767540733665285437850973366450246766470948051727325094901148214472940562204914116984678912558592855930328369140625 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2274749324380484533309820767540733665285437850973366450246766470948051727325094901148214472940562204914116984678912558592855930328369140625 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G000082P03AtanDown * q11EdgeS001G000082P03AtanP6) / (13 : Rat)) = N3.frac (2274749324380484533309820767540733665285437850973366450246766470948051727325094901148214472940562204914116984678912558592855930328369140625) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((78585337824570556028391788682484977528787026538469852223240717627456768522561887952729974728408669179782013259119111697603925661288625 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2274749324380484533309820767540733665285437850973366450246766470948051727325094901148214472940562204914116984678912558592855930328369140625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1235049971210399226736998697861065623603355652861401541182583542103567789178693985258962505578712331508078327302759156043780127410052248947557170455154964170875 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G000082P03AtanDown * q11EdgeS001G000082P03AtanH0) - ((q11EdgeS001G000082P03AtanDown * q11EdgeS001G000082P03AtanP6) / (13 : Rat))) = N3.frac (1235049971210399226736998697861065623603355652861401541182583542103567789178693985258962505578712331508078327302759156043780127410052248947557170455154964170875) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((78585337824570556028391788682484977528787026538469852223240717627456768522561887952729974728408669179782013259119111697603925661288625 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2274749324380484533309820767540733665285437850973366450246766470948051727325094901148214472940562204914116984678912558592855930328369140625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1235049971210399229889801261452417186770767236672858401268200403552653689220712313992962199651293864499503586798378372054746268175025055157255489890274593077125 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G000082P03AtanDown * q11EdgeS001G000082P03AtanH0) + ((q11EdgeS001G000082P03AtanDown * q11EdgeS001G000082P03AtanP6) / (13 : Rat))) = N3.frac (1235049971210399229889801261452417186770767236672858401268200403552653689220712313992962199651293864499503586798378372054746268175025055157255489890274593077125) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((21969038313 : Int) * 1099511627776 - (43938076625 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G000082P03AtanUp - q11EdgeS001G000082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((1235049971210399229889801261452417186770767236672858401268200403552653689220712313992962199651293864499503586798378372054746268175025055157255489890274593077125 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1235049971238523062579598035464933996213973871921347521935469128650743834269977287987989468122957702182002585966557252877219020440690145970150198052598961272709 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G000082P03AtanDown * q11EdgeS001G000082P03AtanH0) + ((q11EdgeS001G000082P03AtanDown * q11EdgeS001G000082P03AtanP6) / (13 : Rat))) + (q11EdgeS001G000082P03AtanUp - q11EdgeS001G000082P03AtanDown)) = N3.frac (1235049971238523062579598035464933996213973871921347521935469128650743834269977287987989468122957702182002585966557252877219020440690145970150198052598961272709) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G000082P03AtanSeries.lo = N3.frac (1235049971210399226736998697861065623603355652861401541182583542103567789178693985258962505578712331508078327302759156043780127410052248947557170455154964170875) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e4c0c22bf81badc4
  have hBridge52 : q11EdgeS001G000082P03AtanSeries.hi = N3.frac (1235049971238523062579598035464933996213973871921347521935469128650743834269977287987989468122957702182002585966557252877219020440690145970150198052598961272709) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7ace093f2df22e34
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (1235049971210399226736998697861065623603355652861401541182583542103567789178693985258962505578712331508078327302759156043780127410052248947557170455154964170875 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (1235049971210399226736998697861065623603355652861401541182583542103567789178693985258962505578712331508078327302759156043780127410052248947557170455154964170875 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G000082P03AtanDown * q11EdgeS001G000082P03AtanH0) - ((q11EdgeS001G000082P03AtanDown * q11EdgeS001G000082P03AtanP6) / (13 : Rat))) = q11EdgeS001G000082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (1235049971238523062579598035464933996213973871921347521935469128650743834269977287987989468122957702182002585966557252877219020440690145970150198052598961272709 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (1235049971238523062579598035464933996213973871921347521935469128650743834269977287987989468122957702182002585966557252877219020440690145970150198052598961272709 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G000082P03AtanDown * q11EdgeS001G000082P03AtanH0) + ((q11EdgeS001G000082P03AtanDown * q11EdgeS001G000082P03AtanP6) / (13 : Rat))) + (q11EdgeS001G000082P03AtanUp - q11EdgeS001G000082P03AtanDown)) = q11EdgeS001G000082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0a211ddb4167bd25 : q11EdgeS001G000082P03AtanShifted.lo = N3.frac (1235049971210399226736998697861065623603355652861401541182583542103567789178693985258962505578712331508078327302759156043780127410052248947557170455154964170875) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G000082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ef4c194392a8b826 : q11EdgeS001G000082P03AtanShifted.hi = N3.frac (1235049971238523062579598035464933996213973871921347521935469128650743834269977287987989468122957702182002585966557252877219020440690145970150198052598961272709) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G000082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P03AtanShifted_exact : atanS q11EdgeS001G000082P03AtanReduced = q11EdgeS001G000082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G000082P03AtanReduced q11EdgeS001G000082P03AtanRatio q11EdgeS001G000082P03AtanIndex q11EdgeS001G000082P03AtanSeries q11EdgeS001G000082P03AtanShifted
    q11EdgeS001G000082P03AtanIndex_exact q11EdgeS001G000082P03AtanRatio_exact q11EdgeS001G000082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082P03AtanSeries.lo = N3.frac (1235049971210399226736998697861065623603355652861401541182583542103567789178693985258962505578712331508078327302759156043780127410052248947557170455154964170875) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e4c0c22bf81badc4
  have hBridge5 : q11EdgeS001G000082P03AtanSeries.hi = N3.frac (1235049971238523062579598035464933996213973871921347521935469128650743834269977287987989468122957702182002585966557252877219020440690145970150198052598961272709) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7ace093f2df22e34
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (1235049971210399226736998697861065623603355652861401541182583542103567789178693985258962505578712331508078327302759156043780127410052248947557170455154964170875 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1235049971210399226736998697861065623603355652861401541182583542103567789178693985258962505578712331508078327302759156043780127410052248947557170455154964170875 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G000082P03AtanSeries.lo) = N3.frac (1235049971210399226736998697861065623603355652861401541182583542103567789178693985258962505578712331508078327302759156043780127410052248947557170455154964170875) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (1235049971238523062579598035464933996213973871921347521935469128650743834269977287987989468122957702182002585966557252877219020440690145970150198052598961272709 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1235049971238523062579598035464933996213973871921347521935469128650743834269977287987989468122957702182002585966557252877219020440690145970150198052598961272709 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G000082P03AtanSeries.hi) = N3.frac (1235049971238523062579598035464933996213973871921347521935469128650743834269977287987989468122957702182002585966557252877219020440690145970150198052598961272709) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G000082P03AtanShifted.lo = N3.frac (1235049971210399226736998697861065623603355652861401541182583542103567789178693985258962505578712331508078327302759156043780127410052248947557170455154964170875) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0a211ddb4167bd25
  have hBridge17 : q11EdgeS001G000082P03AtanShifted.hi = N3.frac (1235049971238523062579598035464933996213973871921347521935469128650743834269977287987989468122957702182002585966557252877219020440690145970150198052598961272709) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ef4c194392a8b826
  have hInt18 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (1235049971210399226736998697861065623603355652861401541182583542103567789178693985258962505578712331508078327302759156043780127410052248947557170455154964170875 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (1235049971210399226736998697861065623603355652861401541182583542103567789178693985258962505578712331508078327302759156043780127410052248947557170455154964170875 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G000082P03AtanSeries.lo) = q11EdgeS001G000082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (1235049971238523062579598035464933996213973871921347521935469128650743834269977287987989468122957702182002585966557252877219020440690145970150198052598961272709 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (1235049971238523062579598035464933996213973871921347521935469128650743834269977287987989468122957702182002585966557252877219020440690145970150198052598961272709 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G000082P03AtanSeries.hi) = q11EdgeS001G000082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G000082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_a21690637099696c : q11EdgeS001G000082P03AtanPositive.lo = N3.frac (4514491051987253665457446390953087054112672806995546352652741370515383584581640067308755274992728849102304906180237995125902366563712877023415402561177952391404026640520999307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G000082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_81287dbabbda3d28 : q11EdgeS001G000082P03AtanPositive.hi = N3.frac (4514491051989935763464382630472603048176650819062125852802357272757534238532748056237410266036994508349498682136448675805978493540103002741316070473867887618998659604863749749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G000082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P03AtanPositive_exact : atanP q11EdgeS001G000082P03AtanMagnitude = q11EdgeS001G000082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G000082P03AtanMagnitude q11EdgeS001G000082P03AtanReduced q11EdgeS001G000082P03AtanShifted q11EdgeS001G000082P03AtanPositive
    q11EdgeS001G000082P03AtanReduced_exact q11EdgeS001G000082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082P03AtanMagnitude = N3.frac (185484532813243655693) (7412230493750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7412230493750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7412230493749999999 rfl
  have hInt7 : (1 : Int) * 7412230493750000000 < (185484532813243655693 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 178072302319493655692 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G000082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G000082P03AtanShifted.lo = N3.frac (1235049971210399226736998697861065623603355652861401541182583542103567789178693985258962505578712331508078327302759156043780127410052248947557170455154964170875) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0a211ddb4167bd25
  have hBridge24 : q11EdgeS001G000082P03AtanShifted.hi = N3.frac (1235049971238523062579598035464933996213973871921347521935469128650743834269977287987989468122957702182002585966557252877219020440690145970150198052598961272709) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ef4c194392a8b826
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (1235049971238523062579598035464933996213973871921347521935469128650743834269977287987989468122957702182002585966557252877219020440690145970150198052598961272709 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4514491051987253665457446390953087054112672806995546352652741370515383584581640067308755274992728849102304906180237995125902366563712877023415402561177952391404026640520999307 : Int) * 100000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G000082P03AtanShifted.hi) = N3.frac (4514491051987253665457446390953087054112672806995546352652741370515383584581640067308755274992728849102304906180237995125902366563712877023415402561177952391404026640520999307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (1235049971210399226736998697861065623603355652861401541182583542103567789178693985258962505578712331508078327302759156043780127410052248947557170455154964170875 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4514491051989935763464382630472603048176650819062125852802357272757534238532748056237410266036994508349498682136448675805978493540103002741316070473867887618998659604863749749 : Int) * 200000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G000082P03AtanShifted.lo) = N3.frac (4514491051989935763464382630472603048176650819062125852802357272757534238532748056237410266036994508349498682136448675805978493540103002741316070473867887618998659604863749749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G000082P03AtanPositive.lo = N3.frac (4514491051987253665457446390953087054112672806995546352652741370515383584581640067308755274992728849102304906180237995125902366563712877023415402561177952391404026640520999307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a21690637099696c
  have hBridge46 : q11EdgeS001G000082P03AtanPositive.hi = N3.frac (4514491051989935763464382630472603048176650819062125852802357272757534238532748056237410266036994508349498682136448675805978493540103002741316070473867887618998659604863749749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_81287dbabbda3d28
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4514491051987253665457446390953087054112672806995546352652741370515383584581640067308755274992728849102304906180237995125902366563712877023415402561177952391404026640520999307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4514491051987253665457446390953087054112672806995546352652741370515383584581640067308755274992728849102304906180237995125902366563712877023415402561177952391404026640520999307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G000082P03AtanShifted.hi) = q11EdgeS001G000082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4514491051989935763464382630472603048176650819062125852802357272757534238532748056237410266036994508349498682136448675805978493540103002741316070473867887618998659604863749749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4514491051989935763464382630472603048176650819062125852802357272757534238532748056237410266036994508349498682136448675805978493540103002741316070473867887618998659604863749749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G000082P03AtanShifted.lo) = q11EdgeS001G000082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G000082P03AtanValue_exact : atanI q11EdgeS001G000082P03AtanArgument = q11EdgeS001G000082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G000082P03AtanArgument q11EdgeS001G000082P03AtanMagnitude q11EdgeS001G000082P03AtanPositive q11EdgeS001G000082P03AtanValue
    q11EdgeS001G000082P03AtanMagnitude_exact q11EdgeS001G000082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082P03AtanArgument = N3.frac (185484532813243655693) (7412230493750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7412230493750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7412230493749999999 rfl
  have hInt7 : (0 : Int) * 7412230493750000000 ≤ (185484532813243655693 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 185484532813243655693 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G000082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G000082P03AtanPositive.lo = N3.frac (4514491051987253665457446390953087054112672806995546352652741370515383584581640067308755274992728849102304906180237995125902366563712877023415402561177952391404026640520999307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a21690637099696c
  have hBridge10 : q11EdgeS001G000082P03AtanPositive.hi = N3.frac (4514491051989935763464382630472603048176650819062125852802357272757534238532748056237410266036994508349498682136448675805978493540103002741316070473867887618998659604863749749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_81287dbabbda3d28
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1683194115660 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4514491051987253665457446390953087054112672806995546352652741370515383584581640067308755274992728849102304906180237995125902366563712877023415402561177952391404026640520999307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1424475395244396564427591836779958764275947141754614147889605041450674755819607216574399045441450080514568934545748045355455076074744606952682036631823857600112748749737951232 rfl
  have hInt13 : (4514491051987253665457446390953087054112672806995546352652741370515383584581640067308755274992728849102304906180237995125902366563712877023415402561177952391404026640520999307 : Int) * 1099511627776 < ((1683194115660 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1524522203409237646267290761092025311956025677525582920955892152067132181361364089919938980734956974662664879184770822616748750347443543649061633873444980799887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G000082P03AtanPositive.lo) = N3.frac (1683194115660) 1099511627776 := root129_rdn_cert (1683194115660 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1683194115662 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4514491051989935763464382630472603048176650819062125852802357272757534238532748056237410266036994508349498682136448675805978493540103002741316070473867887618998659604863749749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1424475742051992406479959991859192221241370220491033294486061492738498644341871443467298088724818387046391532162686240791623498154800414510261294991134942905878453218101428223 rfl
  have hInt17 : (4514491051989935763464382630472603048176650819062125852802357272757534238532748056237410266036994508349498682136448675805978493540103002741316070473867887618998659604863749749 : Int) * 1099511627776 ≤ (1683194115662 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1524521856601641804214922606012791854990602598789163774359435700779308292839099863027039937451588668130842281567832627180580328267387736091482375514133895494121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G000082P03AtanPositive.hi) = N3.frac (1683194115662) 1099511627776 := root129_rup_cert (1683194115662 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G000082P03AtanValue.lo = N3.frac (420798528915) (274877906944) := rfl
  have hBridge20 : q11EdgeS001G000082P03AtanValue.hi = N3.frac (841597057831) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1683194115660 : Int) * 274877906944 = (420798528915 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G000082P03AtanPositive.lo) = q11EdgeS001G000082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1683194115662 : Int) * 549755813888 = (841597057831 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G000082P03AtanPositive.hi) = q11EdgeS001G000082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G000082P03 : EV := ⟨⟨((-708081826721 : Rat) / 1099511627776), ((-177020456679 : Rat) / 274877906944)⟩, ⟨((634211574397 : Rat) / 1099511627776), ((1268423148799 : Rat) / 2199023255552)⟩, ⟨((420798528915 : Rat) / 274877906944), ((841597057831 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G000082P03AtU_exact : edge q11EdgeS001G000082P03U q11EdgeS001G000082Y = q11EdgeS001G000082P03 := by
  refine q11Edge082_exact q11EdgeS001G000082P03U q11EdgeS001G000082Y q11EdgeS001G000082P03LogArgument q11EdgeS001G000082P03AtanArgument q11EdgeS001G000082P03LogValue q11EdgeS001G000082P03AtanValue q11EdgeS001G000082P03
    q11EdgeS001G000082P03LogArgument_exact q11EdgeS001G000082P03AtanArgument_exact q11EdgeS001G000082P03LogValue_exact q11EdgeS001G000082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082P03U = N3.frac (556453598439730967079) (312801730598902261250) := rfl
  have hBridge5 : q11EdgeS001G000082Y = N3.frac (17789353185000000) (250241384479121809) := rfl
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
  have hInt17 : 0 < (312801730598902261250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 312801730598902261249 rfl
  have hInt18 : (0 : Int) * 312801730598902261250 ≤ (556453598439730967079 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 556453598439730967079 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G000082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250241384479121809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250241384479121808 rfl
  have hInt22 : (0 : Int) * 250241384479121809 ≤ (17789353185000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17789353185000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G000082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G000082P03LogValue.lo = N3.frac (634211574397) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G000082P03LogValue.hi = N3.frac (1268423148799) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (634211574397 : Int) * (1099511627776 : Int) = (634211574397 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P03LogValue.lo) = N3.frac (634211574397) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1268423148799 : Int) * (2199023255552 : Int) = (1268423148799 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P03LogValue.hi) = N3.frac (1268423148799) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G000082P03AtanValue.lo = N3.frac (420798528915) (274877906944) := rfl
  have hBridge37 : q11EdgeS001G000082P03AtanValue.hi = N3.frac (841597057831) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((634211574397 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-465300053379 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P03LogValue.lo) - (1 : Rat)) = N3.frac (-465300053379) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (312801730598902261250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (343929139981948852625714708480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (556453598439730967079 : Int) * (-465300053379 : Int) * (343929139981948852625714708480000 : Int) = (-258917889056943450096257991709941 : Int) * 312801730598902261250 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G000082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P03LogValue.lo) - (1 : Rat))) = N3.frac (-258917889056943450096257991709941) (343929139981948852625714708480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250241384479121809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1074778562443590164455358464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (17789353185000000 : Int) * (420798528915 : Int) * (1074778562443590164455358464 : Int) = (116964588290583903816796875 : Int) * 250241384479121809 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS001G000082Y * q11EdgeS001G000082P03AtanValue.lo) = N3.frac (116964588290583903816796875) (1074778562443590164455358464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (343929139981948852625714708480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1074778562443590164455358464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (343929139981948852625714708480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-258917889056943450096257991709941 : Int) * 1074778562443590164455358464 + (116964588290583903816796875 : Int) * 343929139981948852625714708480000) * (343929139981948852625714708480000 : Int) = (-221489220803956600874882991709941 : Int) * 343929139981948852625714708480000 * 1074778562443590164455358464 := rfl
  have hBridge57 : ((q11EdgeS001G000082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G000082Y * q11EdgeS001G000082P03AtanValue.lo)) = N3.frac (-221489220803956600874882991709941) (343929139981948852625714708480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1268423148799 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-930600106753 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P03LogValue.hi) - (1 : Rat)) = N3.frac (-930600106753) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (312801730598902261250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (687858279963897705251429416960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (556453598439730967079 : Int) * (-930600106753 : Int) * (687858279963897705251429416960000 : Int) = (-517835778111104632200317328584487 : Int) * 312801730598902261250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G000082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P03LogValue.hi) - (1 : Rat))) = N3.frac (-517835778111104632200317328584487) (687858279963897705251429416960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250241384479121809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2149557124887180328910716928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (17789353185000000 : Int) * (841597057831 : Int) * (2149557124887180328910716928 : Int) = (233929176581445766277109375 : Int) * 250241384479121809 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G000082Y * q11EdgeS001G000082P03AtanValue.hi) = N3.frac (233929176581445766277109375) (2149557124887180328910716928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (687858279963897705251429416960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2149557124887180328910716928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (687858279963897705251429416960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-517835778111104632200317328584487 : Int) * 2149557124887180328910716928 + (233929176581445766277109375 : Int) * 687858279963897705251429416960000) * (687858279963897705251429416960000 : Int) = (-442978441605041986991642328584487 : Int) * 687858279963897705251429416960000 * 2149557124887180328910716928 := rfl
  have hBridge77 : ((q11EdgeS001G000082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G000082Y * q11EdgeS001G000082P03AtanValue.hi)) = N3.frac (-442978441605041986991642328584487) (687858279963897705251429416960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (343929139981948852625714708480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-708081826721 : Int) * 343929139981948852625714708480000 ≤ (-221489220803956600874882991709941 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4654923603544150182446743158784 rfl
  have hInt80 : (-221489220803956600874882991709941 : Int) * 1099511627776 < ((-708081826721 : Int)+1) * 343929139981948852625714708480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 339274216378404702443267965321215 rfl
  have hBridge81 : (rdn ((q11EdgeS001G000082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G000082Y * q11EdgeS001G000082P03AtanValue.lo))) = N3.frac (-708081826721) 1099511627776 := root129_rdn_cert (-708081826721 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (687858279963897705251429416960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-708081826716 : Int)-1) * 687858279963897705251429416960000 < (-442978441605041986991642328584487 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 414810739750511326914705608409087 rfl
  have hInt84 : (-442978441605041986991642328584487 : Int) * 1099511627776 ≤ (-708081826716 : Int) * 687858279963897705251429416960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 273047540213386378336723808550912 rfl
  have hBridge85 : (rup ((q11EdgeS001G000082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G000082Y * q11EdgeS001G000082P03AtanValue.hi))) = N3.frac (-708081826716) 1099511627776 := root129_rup_cert (-708081826716 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G000082P03.g.lo = N3.frac (-708081826721) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-708081826721 : Int) * 1099511627776 = (-708081826721 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G000082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G000082Y * q11EdgeS001G000082P03AtanValue.lo))) = q11EdgeS001G000082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G000082P03.g.hi = N3.frac (-177020456679) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-708081826716 : Int) * 274877906944 = (-177020456679 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G000082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G000082Y * q11EdgeS001G000082P03AtanValue.hi))) = q11EdgeS001G000082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G000082P03.l.lo = N3.frac (634211574397) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (634211574397 : Int) * 1099511627776 = (634211574397 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P03LogValue.lo) = q11EdgeS001G000082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G000082P03.l.hi = N3.frac (1268423148799) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1268423148799 : Int) * 2199023255552 = (1268423148799 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P03LogValue.hi) = q11EdgeS001G000082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G000082P03.a.lo = N3.frac (420798528915) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (420798528915 : Int) * 274877906944 = (420798528915 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS001G000082P03AtanValue.lo = q11EdgeS001G000082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G000082P03.a.hi = N3.frac (841597057831) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (841597057831 : Int) * 549755813888 = (841597057831 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G000082P03AtanValue.hi = q11EdgeS001G000082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G000082P03_exact : edge (q11EdgeS001G000082X - pinnedEdge 3) q11EdgeS001G000082Y = q11EdgeS001G000082P03 := by
  rw [q11EdgeS001G000082P03U_exact]
  exact q11EdgeS001G000082P03AtU_exact

end Li2Lean.P0.Q11Data
end
