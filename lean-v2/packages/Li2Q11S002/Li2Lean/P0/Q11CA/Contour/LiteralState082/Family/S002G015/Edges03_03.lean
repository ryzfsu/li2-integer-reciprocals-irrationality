/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G015.Coordinates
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
def q11EdgeS002G015082P03U : Rat := ((2221532460932834055951 : Rat) / 1256730571552071651250)
def q11EdgeS002G015082P03LogArgument : Rat := ((4979326212823567553947540964861993398514401 : Rat) / 1579371729473596684321433835613901626562500)
def q11EdgeS002G015082P03AtanArgument : Rat := ((2221532460932834055951 : Rat) / 210046989612500000000)
theorem q11EdgeS002G015082P03U_exact : q11EdgeS002G015082X - pinnedEdge 3 = q11EdgeS002G015082P03U := by
  have hBridge1 : q11EdgeS002G015082X = N3.frac (12027956272611515351929) (5026922286208286605000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1256730571552071651250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12027956272611515351929 : Int) * 32 - (20 : Int) * 5026922286208286605000) * (1256730571552071651250 : Int) = (2221532460932834055951 : Int) * 5026922286208286605000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G015082X - pinnedEdge 3) = N3.frac (2221532460932834055951) (1256730571552071651250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G015082P03U = N3.frac (2221532460932834055951) (1256730571552071651250) := rfl
  have hInt9 : (1256730571552071651250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1256730571552071651250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2221532460932834055951 : Int) * 1256730571552071651250 = (2221532460932834055951 : Int) * 1256730571552071651250 := rfl
  have hBridge12 : (q11EdgeS002G015082X - pinnedEdge 3) = q11EdgeS002G015082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G015082P03LogArgument_exact : q11EdgeS002G015082P03U ^ 2 + q11EdgeS002G015082Y ^ 2 = q11EdgeS002G015082P03LogArgument := by
  have hBridge1 : q11EdgeS002G015082P03U = N3.frac (2221532460932834055951) (1256730571552071651250) := rfl
  have hInt2 : (1256730571552071651250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1256730571552071651250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1579371729473596684321433835613901626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2221532460932834055951 : Int) * (2221532460932834055951 : Int) * (1579371729473596684321433835613901626562500 : Int) = (4935206474978293871047384714861993398514401 : Int) * 1256730571552071651250 * 1256730571552071651250 := rfl
  have hBridge6 : (q11EdgeS002G015082P03U * q11EdgeS002G015082P03U) = N3.frac (4935206474978293871047384714861993398514401) (1579371729473596684321433835613901626562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P03U ^ 2) = (q11EdgeS002G015082P03U * q11EdgeS002G015082P03U) := pow_two q11EdgeS002G015082P03U
  have hBridge8 : (q11EdgeS002G015082P03U ^ 2) = N3.frac (4935206474978293871047384714861993398514401) (1579371729473596684321433835613901626562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082Y = N3.frac (168037591690000000) (1005384457241657321) := rfl
  have hInt10 : (1005384457241657321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1005384457241657321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1010797906863101877965717654792897041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (168037591690000000 : Int) * (168037591690000000 : Int) * (1010797906863101877965717654792897041 : Int) = (28236632220975157056100000000000000 : Int) * 1005384457241657321 * 1005384457241657321 := rfl
  have hBridge14 : (q11EdgeS002G015082Y * q11EdgeS002G015082Y) = N3.frac (28236632220975157056100000000000000) (1010797906863101877965717654792897041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G015082Y ^ 2) = (q11EdgeS002G015082Y * q11EdgeS002G015082Y) := pow_two q11EdgeS002G015082Y
  have hBridge16 : (q11EdgeS002G015082Y ^ 2) = N3.frac (28236632220975157056100000000000000) (1010797906863101877965717654792897041) := hBridge15.trans hBridge14
  have hInt17 : (1579371729473596684321433835613901626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1010797906863101877965717654792897041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1579371729473596684321433835613901626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4935206474978293871047384714861993398514401 : Int) * 1010797906863101877965717654792897041 + (28236632220975157056100000000000000 : Int) * 1579371729473596684321433835613901626562500) * (1579371729473596684321433835613901626562500 : Int) = (4979326212823567553947540964861993398514401 : Int) * 1579371729473596684321433835613901626562500 * 1010797906863101877965717654792897041 := rfl
  have hBridge21 : ((q11EdgeS002G015082P03U ^ 2) + (q11EdgeS002G015082Y ^ 2)) = N3.frac (4979326212823567553947540964861993398514401) (1579371729473596684321433835613901626562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G015082P03LogArgument = N3.frac (4979326212823567553947540964861993398514401) (1579371729473596684321433835613901626562500) := rfl
  have hInt23 : (1579371729473596684321433835613901626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1579371729473596684321433835613901626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4979326212823567553947540964861993398514401 : Int) * 1579371729473596684321433835613901626562500 = (4979326212823567553947540964861993398514401 : Int) * 1579371729473596684321433835613901626562500 := rfl
  have hBridge26 : ((q11EdgeS002G015082P03U ^ 2) + (q11EdgeS002G015082Y ^ 2)) = q11EdgeS002G015082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G015082P03AtanArgument_exact : q11EdgeS002G015082P03U / q11EdgeS002G015082Y = q11EdgeS002G015082P03AtanArgument := by
  have hBridge1 : q11EdgeS002G015082P03U = N3.frac (2221532460932834055951) (1256730571552071651250) := rfl
  have hBridge2 : q11EdgeS002G015082Y = N3.frac (168037591690000000) (1005384457241657321) := rfl
  have hInt3 : (1256730571552071651250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1005384457241657321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (210046989612500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (168037591690000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2221532460932834055951 : Int) * 1005384457241657321 * (210046989612500000000 : Int) = (2221532460932834055951 : Int) * 1256730571552071651250 * (168037591690000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G015082P03U / q11EdgeS002G015082Y) = N3.frac (2221532460932834055951) (210046989612500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G015082P03AtanArgument = N3.frac (2221532460932834055951) (210046989612500000000) := rfl
  have hInt10 : (210046989612500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (210046989612500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2221532460932834055951 : Int) * 210046989612500000000 = (2221532460932834055951 : Int) * 210046989612500000000 := rfl
  have hBridge13 : (q11EdgeS002G015082P03U / q11EdgeS002G015082Y) = q11EdgeS002G015082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G015082P03LogK : Int := 2
def q11EdgeS002G015082P03LogDown : Rat := ((433307353117 : Rat) / 549755813888)
def q11EdgeS002G015082P03LogUp : Rat := ((866614706235 : Rat) / 1099511627776)
def q11EdgeS002G015082P03LogY : Rat := ((-116448460771 : Rat) / 983063167005)
theorem q11EdgeS002G015082P03LogK_exact : logRed q11EdgeS002G015082P03LogArgument = q11EdgeS002G015082P03LogK := by
  have hBridge1 : q11EdgeS002G015082P03LogArgument = N3.frac (4979326212823567553947540964861993398514401) (1579371729473596684321433835613901626562500) := rfl
  have hInt2 : (1579371729473596684321433835613901626562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-142575972254412074488344579814224982966899 : Int) * 4979326212823567553947540964861993398514401 + (449502965461981246996806896596702442668693 : Int) * 1579371729473596684321433835613901626562500 = 1 := rfl
  have hBridge4 : q11EdgeS002G015082P03LogArgument.num = (4979326212823567553947540964861993398514401 : Int) ∧ q11EdgeS002G015082P03LogArgument.den = (1579371729473596684321433835613901626562500 : Nat) := N3.canonical hInt2 (-142575972254412074488344579814224982966899) (449502965461981246996806896596702442668693) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4979326212823567553947540964861993398514401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4979326212823567553947540964861993398514401 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4979326212823567553947540964861993398514401 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1579371729473596684321433835613901626562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1579371729473596684321433835613901626562500 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1579371729473596684321433835613901626562500 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1579371729473596684321433835613901626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3158743458947193368642867671227803253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4979326212823567553947540964861993398514401 : Int) * 1 * (3158743458947193368642867671227803253125000 : Int) = (4979326212823567553947540964861993398514401 : Int) * 1579371729473596684321433835613901626562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G015082P03LogArgument / pow2z (1 : Int)) = N3.frac (4979326212823567553947540964861993398514401) (3158743458947193368642867671227803253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3158743458947193368642867671227803253125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3158743458947193368642867671227803253124999 rfl
  have hInt41 : (4 : Int) * 3158743458947193368642867671227803253125000 < (4979326212823567553947540964861993398514401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2303004802681929187271152209674767183043202 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G015082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G015082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G015082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4979326212823567553947540964861993398514401 : Int) - (Nat.log2 1579371729473596684321433835613901626562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G015082P03LogArgument (1) he hBridge42
theorem q11EdgeS002G015082P03LogDown_exact : rdn (q11EdgeS002G015082P03LogArgument / pow2z q11EdgeS002G015082P03LogK) = q11EdgeS002G015082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G015082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G015082P03LogK]
  have hBridge8 : pow2z q11EdgeS002G015082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082P03LogArgument = N3.frac (4979326212823567553947540964861993398514401) (1579371729473596684321433835613901626562500) := rfl
  have hInt10 : (1579371729473596684321433835613901626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6317486917894386737285735342455606506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4979326212823567553947540964861993398514401 : Int) * 1 * (6317486917894386737285735342455606506250000 : Int) = (4979326212823567553947540964861993398514401 : Int) * 1579371729473596684321433835613901626562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082P03LogArgument / pow2z q11EdgeS002G015082P03LogK) = N3.frac (4979326212823567553947540964861993398514401) (6317486917894386737285735342455606506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6317486917894386737285735342455606506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (866614706234 : Int) * 6317486917894386737285735342455606506250000 ≤ (4979326212823567553947540964861993398514401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1164126165896192467015160196592468725102176 rfl
  have hInt18 : (4979326212823567553947540964861993398514401 : Int) * 1099511627776 < ((866614706234 : Int)+1) * 6317486917894386737285735342455606506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5153360751998194270270575145863137781147823 rfl
  have hBridge19 : (rdn (q11EdgeS002G015082P03LogArgument / pow2z q11EdgeS002G015082P03LogK)) = N3.frac (866614706234) 1099511627776 := root129_rdn_cert (866614706234 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G015082P03LogDown = N3.frac (433307353117) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (866614706234 : Int) * 549755813888 = (433307353117 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G015082P03LogArgument / pow2z q11EdgeS002G015082P03LogK)) = q11EdgeS002G015082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G015082P03LogUp_exact : rup (q11EdgeS002G015082P03LogArgument / pow2z q11EdgeS002G015082P03LogK) = q11EdgeS002G015082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G015082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G015082P03LogK]
  have hBridge8 : pow2z q11EdgeS002G015082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082P03LogArgument = N3.frac (4979326212823567553947540964861993398514401) (1579371729473596684321433835613901626562500) := rfl
  have hInt10 : (1579371729473596684321433835613901626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6317486917894386737285735342455606506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4979326212823567553947540964861993398514401 : Int) * 1 * (6317486917894386737285735342455606506250000 : Int) = (4979326212823567553947540964861993398514401 : Int) * 1579371729473596684321433835613901626562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082P03LogArgument / pow2z q11EdgeS002G015082P03LogK) = N3.frac (4979326212823567553947540964861993398514401) (6317486917894386737285735342455606506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6317486917894386737285735342455606506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((866614706235 : Int)-1) * 6317486917894386737285735342455606506250000 < (4979326212823567553947540964861993398514401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1164126165896192467015160196592468725102175 rfl
  have hInt18 : (4979326212823567553947540964861993398514401 : Int) * 1099511627776 ≤ (866614706235 : Int) * 6317486917894386737285735342455606506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5153360751998194270270575145863137781147824 rfl
  have hBridge19 : (rup (q11EdgeS002G015082P03LogArgument / pow2z q11EdgeS002G015082P03LogK)) = N3.frac (866614706235) 1099511627776 := root129_rup_cert (866614706235 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G015082P03LogUp = N3.frac (866614706235) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (866614706235 : Int) * 1099511627776 = (866614706235 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G015082P03LogArgument / pow2z q11EdgeS002G015082P03LogK)) = q11EdgeS002G015082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G015082P03LogY_exact : logCoordinate q11EdgeS002G015082P03LogDown = q11EdgeS002G015082P03LogY := by
  have hBridge1 : q11EdgeS002G015082P03LogDown = N3.frac (433307353117) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((433307353117 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-116448460771 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G015082P03LogDown - (1 : Rat)) = N3.frac (-116448460771) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((433307353117 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (983063167005 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G015082P03LogDown + (1 : Rat)) = N3.frac (983063167005) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (983063167005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (983063167005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-116448460771 : Int) * 549755813888 * (983063167005 : Int) = (-116448460771 : Int) * 549755813888 * (983063167005 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G015082P03LogDown - (1 : Rat)) / (q11EdgeS002G015082P03LogDown + (1 : Rat))) = N3.frac (-116448460771) (983063167005) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G015082P03LogDown = ((q11EdgeS002G015082P03LogDown - (1 : Rat)) / (q11EdgeS002G015082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G015082P03LogDown = N3.frac (-116448460771) (983063167005) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G015082P03LogY = N3.frac (-116448460771) (983063167005) := rfl
  have hInt23 : (983063167005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (983063167005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-116448460771 : Int) * 983063167005 = (-116448460771 : Int) * 983063167005 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G015082P03LogDown = q11EdgeS002G015082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G015082P03LogH0 : Rat := ((7246131122008147969410917133204458095867814223223860276080694171843441608045612762025458871428626808226489998101922046748 : Rat) / 7212111962349796666105203697518794904422713753619554839603354761371545890230202385712031200981104610241032229945830078125)
def q11EdgeS002G015082P03LogH1 : Rat := ((2508742439912893649907740654688125341238629943704271717240108162716836499714569934211128397773303 : Rat) / 7462762340761853201711070001388718514637434598697541481244350275108620008218067424663955489453125)
def q11EdgeS002G015082P03LogH2 : Rat := ((1560074654070821288724902840505735902216476901992194450217539007714717408 : Rat) / 7722123844642577276332713477338188558556860278559027033831972341025828125)
def q11EdgeS002G015082P03LogH3 : Rat := ((1154100554821513226410462351160848975840937662063 : Rat) / 7990499221218650188962136068441028422796653283125)
def q11EdgeS002G015082P03LogH4 : Rat := ((132747991230670640254324 : Rat) / 1181171677060100636374475)
def q11EdgeS002G015082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G015082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G015082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G015082P03LogP1 : Rat := ((13560244015935125914441 : Rat) / 966413190321900520670025)
def q11EdgeS002G015082P03LogP2 : Rat := ((183880217771704391395014405117089116452342481 : Rat) / 933954454428153918190379540467133192274933500625)
def q11EdgeS002G015082P03LogP3 : Rat := ((2493460622687602266554836876206191282828000750409086715341635668121 : Rat) / 902585903919262279051875601247320740610542110480925237720620143756265625)
def q11EdgeS002G015082P03LogP4 : Rat := ((33811934487769431494664030760462097313447471988370623995573555168467828663687312117235361 : Rat) / 872270922946190633966228961201278787425154693354258095210378603584124416544968919765916875390625)
def q11EdgeS002G015082P03LogP5 : Rat := ((458498082304965940282365002112146460905971732425141200287136500246970688270002162057198091141133511751945748201 : Rat) / 842974125469456753181127704904794209607849659513973942291301205874596272884049629498808841673116123274925845058603515625)
def q11EdgeS002G015082P03LogP6 : Rat := ((6217345876893645234977663585878602375649890518065221070325316144459083149056564409281789427168764661774886633013615154762482055670641 : Rat) / 814661313953751758308793384478610241846095535535903948918482935025985564371373588059825797062130348454667477181143123463457185238906445556640625)
theorem q11EdgeS002G015082P03LogH6_exact : hsum (q11EdgeS002G015082P03LogY ^ 2) 6 0 = q11EdgeS002G015082P03LogH6 := by
  have hBridge1 : q11EdgeS002G015082P03LogY = N3.frac (-116448460771) (983063167005) := rfl
  have hInt2 : (983063167005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (983063167005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (966413190321900520670025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-116448460771 : Int) * (-116448460771 : Int) * (966413190321900520670025 : Int) = (13560244015935125914441 : Int) * 983063167005 * 983063167005 := rfl
  have hBridge6 : (q11EdgeS002G015082P03LogY * q11EdgeS002G015082P03LogY) = N3.frac (13560244015935125914441) (966413190321900520670025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P03LogY ^ 2) = (q11EdgeS002G015082P03LogY * q11EdgeS002G015082P03LogY) := pow_two q11EdgeS002G015082P03LogY
  have hBridge8 : (q11EdgeS002G015082P03LogY ^ 2) = N3.frac (13560244015935125914441) (966413190321900520670025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G015082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G015082P03LogH5_exact : hsum (q11EdgeS002G015082P03LogY ^ 2) 5 1 = q11EdgeS002G015082P03LogH5 := by
  have hBridge1 : q11EdgeS002G015082P03LogY = N3.frac (-116448460771) (983063167005) := rfl
  have hInt2 : (983063167005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (983063167005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (966413190321900520670025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-116448460771 : Int) * (-116448460771 : Int) * (966413190321900520670025 : Int) = (13560244015935125914441 : Int) * 983063167005 * 983063167005 := rfl
  have hBridge6 : (q11EdgeS002G015082P03LogY * q11EdgeS002G015082P03LogY) = N3.frac (13560244015935125914441) (966413190321900520670025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P03LogY ^ 2) = (q11EdgeS002G015082P03LogY * q11EdgeS002G015082P03LogY) := pow_two q11EdgeS002G015082P03LogY
  have hBridge8 : (q11EdgeS002G015082P03LogY ^ 2) = N3.frac (13560244015935125914441) (966413190321900520670025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G015082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (966413190321900520670025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13560244015935125914441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 966413190321900520670025 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G015082P03LogY ^ 2) * q11EdgeS002G015082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G015082P03LogY ^ 2) * q11EdgeS002G015082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G015082P03LogY ^ 2) * q11EdgeS002G015082P03LogH6)) = q11EdgeS002G015082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G015082P03LogY ^ 2) 5 0 q11EdgeS002G015082P03LogH6 q11EdgeS002G015082P03LogH5 q11EdgeS002G015082P03LogH6_exact hBridge32
theorem q11EdgeS002G015082P03LogH4_exact : hsum (q11EdgeS002G015082P03LogY ^ 2) 4 2 = q11EdgeS002G015082P03LogH4 := by
  have hBridge1 : q11EdgeS002G015082P03LogY = N3.frac (-116448460771) (983063167005) := rfl
  have hInt2 : (983063167005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (983063167005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (966413190321900520670025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-116448460771 : Int) * (-116448460771 : Int) * (966413190321900520670025 : Int) = (13560244015935125914441 : Int) * 983063167005 * 983063167005 := rfl
  have hBridge6 : (q11EdgeS002G015082P03LogY * q11EdgeS002G015082P03LogY) = N3.frac (13560244015935125914441) (966413190321900520670025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P03LogY ^ 2) = (q11EdgeS002G015082P03LogY * q11EdgeS002G015082P03LogY) := pow_two q11EdgeS002G015082P03LogY
  have hBridge8 : (q11EdgeS002G015082P03LogY ^ 2) = N3.frac (13560244015935125914441) (966413190321900520670025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082P03LogH4 = N3.frac (132747991230670640254324) (1181171677060100636374475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G015082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (966413190321900520670025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10630545093540905727370275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13560244015935125914441 : Int) * (1 : Int) * (10630545093540905727370275 : Int) = (13560244015935125914441 : Int) * 966413190321900520670025 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G015082P03LogY ^ 2) * q11EdgeS002G015082P03LogH5) = N3.frac (13560244015935125914441) (10630545093540905727370275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10630545093540905727370275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1181171677060100636374475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10630545093540905727370275 + (13560244015935125914441 : Int) * 9) * (1181171677060100636374475 : Int) = (132747991230670640254324 : Int) * 9 * 10630545093540905727370275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G015082P03LogY ^ 2) * q11EdgeS002G015082P03LogH5)) = N3.frac (132747991230670640254324) (1181171677060100636374475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1181171677060100636374475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1181171677060100636374475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (132747991230670640254324 : Int) * 1181171677060100636374475 = (132747991230670640254324 : Int) * 1181171677060100636374475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G015082P03LogY ^ 2) * q11EdgeS002G015082P03LogH5)) = q11EdgeS002G015082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G015082P03LogY ^ 2) 4 1 q11EdgeS002G015082P03LogH5 q11EdgeS002G015082P03LogH4 q11EdgeS002G015082P03LogH5_exact hBridge32
theorem q11EdgeS002G015082P03LogH3_exact : hsum (q11EdgeS002G015082P03LogY ^ 2) 3 3 = q11EdgeS002G015082P03LogH3 := by
  have hBridge1 : q11EdgeS002G015082P03LogY = N3.frac (-116448460771) (983063167005) := rfl
  have hInt2 : (983063167005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (983063167005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (966413190321900520670025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-116448460771 : Int) * (-116448460771 : Int) * (966413190321900520670025 : Int) = (13560244015935125914441 : Int) * 983063167005 * 983063167005 := rfl
  have hBridge6 : (q11EdgeS002G015082P03LogY * q11EdgeS002G015082P03LogY) = N3.frac (13560244015935125914441) (966413190321900520670025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P03LogY ^ 2) = (q11EdgeS002G015082P03LogY * q11EdgeS002G015082P03LogY) := pow_two q11EdgeS002G015082P03LogY
  have hBridge8 : (q11EdgeS002G015082P03LogY ^ 2) = N3.frac (13560244015935125914441) (966413190321900520670025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082P03LogH3 = N3.frac (1154100554821513226410462351160848975840937662063) (7990499221218650188962136068441028422796653283125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G015082P03LogH4 = N3.frac (132747991230670640254324) (1181171677060100636374475) := rfl
  have hInt19 : (966413190321900520670025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1181171677060100636374475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1141499888745521455566019438348718346113807611875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13560244015935125914441 : Int) * (132747991230670640254324 : Int) * (1141499888745521455566019438348718346113807611875 : Int) = (1800095153713110120634701830304375675304292884 : Int) * 966413190321900520670025 * 1181171677060100636374475 := rfl
  have hBridge23 : ((q11EdgeS002G015082P03LogY ^ 2) * q11EdgeS002G015082P03LogH4) = N3.frac (1800095153713110120634701830304375675304292884) (1141499888745521455566019438348718346113807611875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1141499888745521455566019438348718346113807611875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7990499221218650188962136068441028422796653283125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1141499888745521455566019438348718346113807611875 + (1800095153713110120634701830304375675304292884 : Int) * 7) * (7990499221218650188962136068441028422796653283125 : Int) = (1154100554821513226410462351160848975840937662063 : Int) * 7 * 1141499888745521455566019438348718346113807611875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G015082P03LogY ^ 2) * q11EdgeS002G015082P03LogH4)) = N3.frac (1154100554821513226410462351160848975840937662063) (7990499221218650188962136068441028422796653283125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7990499221218650188962136068441028422796653283125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7990499221218650188962136068441028422796653283125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1154100554821513226410462351160848975840937662063 : Int) * 7990499221218650188962136068441028422796653283125 = (1154100554821513226410462351160848975840937662063 : Int) * 7990499221218650188962136068441028422796653283125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G015082P03LogY ^ 2) * q11EdgeS002G015082P03LogH4)) = q11EdgeS002G015082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G015082P03LogY ^ 2) 3 2 q11EdgeS002G015082P03LogH4 q11EdgeS002G015082P03LogH3 q11EdgeS002G015082P03LogH4_exact hBridge32
theorem q11EdgeS002G015082P03LogH2_exact : hsum (q11EdgeS002G015082P03LogY ^ 2) 2 4 = q11EdgeS002G015082P03LogH2 := by
  have hBridge1 : q11EdgeS002G015082P03LogY = N3.frac (-116448460771) (983063167005) := rfl
  have hInt2 : (983063167005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (983063167005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (966413190321900520670025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-116448460771 : Int) * (-116448460771 : Int) * (966413190321900520670025 : Int) = (13560244015935125914441 : Int) * 983063167005 * 983063167005 := rfl
  have hBridge6 : (q11EdgeS002G015082P03LogY * q11EdgeS002G015082P03LogY) = N3.frac (13560244015935125914441) (966413190321900520670025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P03LogY ^ 2) = (q11EdgeS002G015082P03LogY * q11EdgeS002G015082P03LogY) := pow_two q11EdgeS002G015082P03LogY
  have hBridge8 : (q11EdgeS002G015082P03LogY ^ 2) = N3.frac (13560244015935125914441) (966413190321900520670025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082P03LogH2 = N3.frac (1560074654070821288724902840505735902216476901992194450217539007714717408) (7722123844642577276332713477338188558556860278559027033831972341025828125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G015082P03LogH3 = N3.frac (1154100554821513226410462351160848975840937662063) (7990499221218650188962136068441028422796653283125) := rfl
  have hInt19 : (966413190321900520670025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7990499221218650188962136068441028422796653283125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7722123844642577276332713477338188558556860278559027033831972341025828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13560244015935125914441 : Int) * (1154100554821513226410462351160848975840937662063 : Int) * (7722123844642577276332713477338188558556860278559027033831972341025828125 : Int) = (15649885142305833458360145038098190505104846280389043451144539509551783 : Int) * 966413190321900520670025 * 7990499221218650188962136068441028422796653283125 := rfl
  have hBridge23 : ((q11EdgeS002G015082P03LogY ^ 2) * q11EdgeS002G015082P03LogH3) = N3.frac (15649885142305833458360145038098190505104846280389043451144539509551783) (7722123844642577276332713477338188558556860278559027033831972341025828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7722123844642577276332713477338188558556860278559027033831972341025828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7722123844642577276332713477338188558556860278559027033831972341025828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7722123844642577276332713477338188558556860278559027033831972341025828125 + (15649885142305833458360145038098190505104846280389043451144539509551783 : Int) * 5) * (7722123844642577276332713477338188558556860278559027033831972341025828125 : Int) = (1560074654070821288724902840505735902216476901992194450217539007714717408 : Int) * 5 * 7722123844642577276332713477338188558556860278559027033831972341025828125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G015082P03LogY ^ 2) * q11EdgeS002G015082P03LogH3)) = N3.frac (1560074654070821288724902840505735902216476901992194450217539007714717408) (7722123844642577276332713477338188558556860278559027033831972341025828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7722123844642577276332713477338188558556860278559027033831972341025828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7722123844642577276332713477338188558556860278559027033831972341025828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1560074654070821288724902840505735902216476901992194450217539007714717408 : Int) * 7722123844642577276332713477338188558556860278559027033831972341025828125 = (1560074654070821288724902840505735902216476901992194450217539007714717408 : Int) * 7722123844642577276332713477338188558556860278559027033831972341025828125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G015082P03LogY ^ 2) * q11EdgeS002G015082P03LogH3)) = q11EdgeS002G015082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G015082P03LogY ^ 2) 2 3 q11EdgeS002G015082P03LogH3 q11EdgeS002G015082P03LogH2 q11EdgeS002G015082P03LogH3_exact hBridge32
theorem q11EdgeS002G015082P03LogH1_exact : hsum (q11EdgeS002G015082P03LogY ^ 2) 1 5 = q11EdgeS002G015082P03LogH1 := by
  have hBridge1 : q11EdgeS002G015082P03LogY = N3.frac (-116448460771) (983063167005) := rfl
  have hInt2 : (983063167005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (983063167005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (966413190321900520670025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-116448460771 : Int) * (-116448460771 : Int) * (966413190321900520670025 : Int) = (13560244015935125914441 : Int) * 983063167005 * 983063167005 := rfl
  have hBridge6 : (q11EdgeS002G015082P03LogY * q11EdgeS002G015082P03LogY) = N3.frac (13560244015935125914441) (966413190321900520670025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P03LogY ^ 2) = (q11EdgeS002G015082P03LogY * q11EdgeS002G015082P03LogY) := pow_two q11EdgeS002G015082P03LogY
  have hBridge8 : (q11EdgeS002G015082P03LogY ^ 2) = N3.frac (13560244015935125914441) (966413190321900520670025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082P03LogH1 = N3.frac (2508742439912893649907740654688125341238629943704271717240108162716836499714569934211128397773303) (7462762340761853201711070001388718514637434598697541481244350275108620008218067424663955489453125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G015082P03LogH2 = N3.frac (1560074654070821288724902840505735902216476901992194450217539007714717408) (7722123844642577276332713477338188558556860278559027033831972341025828125) := rfl
  have hInt19 : (966413190321900520670025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7722123844642577276332713477338188558556860278559027033831972341025828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7462762340761853201711070001388718514637434598697541481244350275108620008218067424663955489453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13560244015935125914441 : Int) * (1560074654070821288724902840505735902216476901992194450217539007714717408 : Int) * (7462762340761853201711070001388718514637434598697541481244350275108620008218067424663955489453125 : Int) = (21154992992275916004050654225219169692818410805091223491991404347296496975214125989809901288928 : Int) * 966413190321900520670025 * 7722123844642577276332713477338188558556860278559027033831972341025828125 := rfl
  have hBridge23 : ((q11EdgeS002G015082P03LogY ^ 2) * q11EdgeS002G015082P03LogH2) = N3.frac (21154992992275916004050654225219169692818410805091223491991404347296496975214125989809901288928) (7462762340761853201711070001388718514637434598697541481244350275108620008218067424663955489453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7462762340761853201711070001388718514637434598697541481244350275108620008218067424663955489453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7462762340761853201711070001388718514637434598697541481244350275108620008218067424663955489453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7462762340761853201711070001388718514637434598697541481244350275108620008218067424663955489453125 + (21154992992275916004050654225219169692818410805091223491991404347296496975214125989809901288928 : Int) * 3) * (7462762340761853201711070001388718514637434598697541481244350275108620008218067424663955489453125 : Int) = (2508742439912893649907740654688125341238629943704271717240108162716836499714569934211128397773303 : Int) * 3 * 7462762340761853201711070001388718514637434598697541481244350275108620008218067424663955489453125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G015082P03LogY ^ 2) * q11EdgeS002G015082P03LogH2)) = N3.frac (2508742439912893649907740654688125341238629943704271717240108162716836499714569934211128397773303) (7462762340761853201711070001388718514637434598697541481244350275108620008218067424663955489453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7462762340761853201711070001388718514637434598697541481244350275108620008218067424663955489453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7462762340761853201711070001388718514637434598697541481244350275108620008218067424663955489453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2508742439912893649907740654688125341238629943704271717240108162716836499714569934211128397773303 : Int) * 7462762340761853201711070001388718514637434598697541481244350275108620008218067424663955489453125 = (2508742439912893649907740654688125341238629943704271717240108162716836499714569934211128397773303 : Int) * 7462762340761853201711070001388718514637434598697541481244350275108620008218067424663955489453125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G015082P03LogY ^ 2) * q11EdgeS002G015082P03LogH2)) = q11EdgeS002G015082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G015082P03LogY ^ 2) 1 4 q11EdgeS002G015082P03LogH2 q11EdgeS002G015082P03LogH1 q11EdgeS002G015082P03LogH2_exact hBridge32
theorem q11EdgeS002G015082P03LogH0_exact : hsum (q11EdgeS002G015082P03LogY ^ 2) 0 6 = q11EdgeS002G015082P03LogH0 := by
  have hBridge1 : q11EdgeS002G015082P03LogY = N3.frac (-116448460771) (983063167005) := rfl
  have hInt2 : (983063167005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (983063167005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (966413190321900520670025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-116448460771 : Int) * (-116448460771 : Int) * (966413190321900520670025 : Int) = (13560244015935125914441 : Int) * 983063167005 * 983063167005 := rfl
  have hBridge6 : (q11EdgeS002G015082P03LogY * q11EdgeS002G015082P03LogY) = N3.frac (13560244015935125914441) (966413190321900520670025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P03LogY ^ 2) = (q11EdgeS002G015082P03LogY * q11EdgeS002G015082P03LogY) := pow_two q11EdgeS002G015082P03LogY
  have hBridge8 : (q11EdgeS002G015082P03LogY ^ 2) = N3.frac (13560244015935125914441) (966413190321900520670025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082P03LogH0 = N3.frac (7246131122008147969410917133204458095867814223223860276080694171843441608045612762025458871428626808226489998101922046748) (7212111962349796666105203697518794904422713753619554839603354761371545890230202385712031200981104610241032229945830078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G015082P03LogH1 = N3.frac (2508742439912893649907740654688125341238629943704271717240108162716836499714569934211128397773303) (7462762340761853201711070001388718514637434598697541481244350275108620008218067424663955489453125) := rfl
  have hInt19 : (966413190321900520670025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7462762340761853201711070001388718514637434598697541481244350275108620008218067424663955489453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7212111962349796666105203697518794904422713753619554839603354761371545890230202385712031200981104610241032229945830078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13560244015935125914441 : Int) * (2508742439912893649907740654688125341238629943704271717240108162716836499714569934211128397773303 : Int) * (7212111962349796666105203697518794904422713753619554839603354761371545890230202385712031200981104610241032229945830078125 : Int) = (34019159658351303305713435685663191445100469604305436477339410471895717815410376313427670447522197985457768156091968623 : Int) * 966413190321900520670025 * 7462762340761853201711070001388718514637434598697541481244350275108620008218067424663955489453125 := rfl
  have hBridge23 : ((q11EdgeS002G015082P03LogY ^ 2) * q11EdgeS002G015082P03LogH1) = N3.frac (34019159658351303305713435685663191445100469604305436477339410471895717815410376313427670447522197985457768156091968623) (7212111962349796666105203697518794904422713753619554839603354761371545890230202385712031200981104610241032229945830078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7212111962349796666105203697518794904422713753619554839603354761371545890230202385712031200981104610241032229945830078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7212111962349796666105203697518794904422713753619554839603354761371545890230202385712031200981104610241032229945830078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7212111962349796666105203697518794904422713753619554839603354761371545890230202385712031200981104610241032229945830078125 + (34019159658351303305713435685663191445100469604305436477339410471895717815410376313427670447522197985457768156091968623 : Int) * 1) * (7212111962349796666105203697518794904422713753619554839603354761371545890230202385712031200981104610241032229945830078125 : Int) = (7246131122008147969410917133204458095867814223223860276080694171843441608045612762025458871428626808226489998101922046748 : Int) * 1 * 7212111962349796666105203697518794904422713753619554839603354761371545890230202385712031200981104610241032229945830078125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G015082P03LogY ^ 2) * q11EdgeS002G015082P03LogH1)) = N3.frac (7246131122008147969410917133204458095867814223223860276080694171843441608045612762025458871428626808226489998101922046748) (7212111962349796666105203697518794904422713753619554839603354761371545890230202385712031200981104610241032229945830078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7212111962349796666105203697518794904422713753619554839603354761371545890230202385712031200981104610241032229945830078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7212111962349796666105203697518794904422713753619554839603354761371545890230202385712031200981104610241032229945830078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7246131122008147969410917133204458095867814223223860276080694171843441608045612762025458871428626808226489998101922046748 : Int) * 7212111962349796666105203697518794904422713753619554839603354761371545890230202385712031200981104610241032229945830078125 = (7246131122008147969410917133204458095867814223223860276080694171843441608045612762025458871428626808226489998101922046748 : Int) * 7212111962349796666105203697518794904422713753619554839603354761371545890230202385712031200981104610241032229945830078125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G015082P03LogY ^ 2) * q11EdgeS002G015082P03LogH1)) = q11EdgeS002G015082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G015082P03LogY ^ 2) 0 5 q11EdgeS002G015082P03LogH1 q11EdgeS002G015082P03LogH0 q11EdgeS002G015082P03LogH1_exact hBridge32
theorem q11EdgeS002G015082P03LogP0_exact : (q11EdgeS002G015082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G015082P03LogP0 := by
  have hBridge1 : q11EdgeS002G015082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G015082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G015082P03LogP1_exact : (q11EdgeS002G015082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G015082P03LogP1 := by
  have hBridge1 : q11EdgeS002G015082P03LogP1 = N3.frac (13560244015935125914441) (966413190321900520670025) := rfl
  have hBridge2 : q11EdgeS002G015082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G015082P03LogY = N3.frac (-116448460771) (983063167005) := rfl
  have hInt4 : (983063167005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (983063167005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (966413190321900520670025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-116448460771 : Int) * (-116448460771 : Int) * (966413190321900520670025 : Int) = (13560244015935125914441 : Int) * 983063167005 * 983063167005 := rfl
  have hBridge8 : (q11EdgeS002G015082P03LogY * q11EdgeS002G015082P03LogY) = N3.frac (13560244015935125914441) (966413190321900520670025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P03LogY ^ 2) = (q11EdgeS002G015082P03LogY * q11EdgeS002G015082P03LogY) := pow_two q11EdgeS002G015082P03LogY
  have hBridge10 : (q11EdgeS002G015082P03LogY ^ 2) = N3.frac (13560244015935125914441) (966413190321900520670025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (966413190321900520670025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (966413190321900520670025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (13560244015935125914441 : Int) * (966413190321900520670025 : Int) = (13560244015935125914441 : Int) * 1 * 966413190321900520670025 := rfl
  have hBridge15 : (q11EdgeS002G015082P03LogP0 * (q11EdgeS002G015082P03LogY ^ 2)) = N3.frac (13560244015935125914441) (966413190321900520670025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (966413190321900520670025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (966413190321900520670025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13560244015935125914441 : Int) * 966413190321900520670025 = (13560244015935125914441 : Int) * 966413190321900520670025 := rfl
  have hBridge19 : (q11EdgeS002G015082P03LogP0 * (q11EdgeS002G015082P03LogY ^ 2)) = q11EdgeS002G015082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P03LogY ^ 2) 0 q11EdgeS002G015082P03LogP0 q11EdgeS002G015082P03LogP1 q11EdgeS002G015082P03LogP0_exact hBridge19
theorem q11EdgeS002G015082P03LogP2_exact : (q11EdgeS002G015082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G015082P03LogP2 := by
  have hBridge1 : q11EdgeS002G015082P03LogP2 = N3.frac (183880217771704391395014405117089116452342481) (933954454428153918190379540467133192274933500625) := rfl
  have hBridge2 : q11EdgeS002G015082P03LogP1 = N3.frac (13560244015935125914441) (966413190321900520670025) := rfl
  have hBridge3 : q11EdgeS002G015082P03LogY = N3.frac (-116448460771) (983063167005) := rfl
  have hInt4 : (983063167005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (983063167005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (966413190321900520670025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-116448460771 : Int) * (-116448460771 : Int) * (966413190321900520670025 : Int) = (13560244015935125914441 : Int) * 983063167005 * 983063167005 := rfl
  have hBridge8 : (q11EdgeS002G015082P03LogY * q11EdgeS002G015082P03LogY) = N3.frac (13560244015935125914441) (966413190321900520670025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P03LogY ^ 2) = (q11EdgeS002G015082P03LogY * q11EdgeS002G015082P03LogY) := pow_two q11EdgeS002G015082P03LogY
  have hBridge10 : (q11EdgeS002G015082P03LogY ^ 2) = N3.frac (13560244015935125914441) (966413190321900520670025) := hBridge9.trans hBridge8
  have hInt11 : (966413190321900520670025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (966413190321900520670025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (933954454428153918190379540467133192274933500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13560244015935125914441 : Int) * (13560244015935125914441 : Int) * (933954454428153918190379540467133192274933500625 : Int) = (183880217771704391395014405117089116452342481 : Int) * 966413190321900520670025 * 966413190321900520670025 := rfl
  have hBridge15 : (q11EdgeS002G015082P03LogP1 * (q11EdgeS002G015082P03LogY ^ 2)) = N3.frac (183880217771704391395014405117089116452342481) (933954454428153918190379540467133192274933500625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (933954454428153918190379540467133192274933500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (933954454428153918190379540467133192274933500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (183880217771704391395014405117089116452342481 : Int) * 933954454428153918190379540467133192274933500625 = (183880217771704391395014405117089116452342481 : Int) * 933954454428153918190379540467133192274933500625 := rfl
  have hBridge19 : (q11EdgeS002G015082P03LogP1 * (q11EdgeS002G015082P03LogY ^ 2)) = q11EdgeS002G015082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P03LogY ^ 2) 1 q11EdgeS002G015082P03LogP1 q11EdgeS002G015082P03LogP2 q11EdgeS002G015082P03LogP1_exact hBridge19
theorem q11EdgeS002G015082P03LogP3_exact : (q11EdgeS002G015082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G015082P03LogP3 := by
  have hBridge1 : q11EdgeS002G015082P03LogP3 = N3.frac (2493460622687602266554836876206191282828000750409086715341635668121) (902585903919262279051875601247320740610542110480925237720620143756265625) := rfl
  have hBridge2 : q11EdgeS002G015082P03LogP2 = N3.frac (183880217771704391395014405117089116452342481) (933954454428153918190379540467133192274933500625) := rfl
  have hBridge3 : q11EdgeS002G015082P03LogY = N3.frac (-116448460771) (983063167005) := rfl
  have hInt4 : (983063167005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (983063167005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (966413190321900520670025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-116448460771 : Int) * (-116448460771 : Int) * (966413190321900520670025 : Int) = (13560244015935125914441 : Int) * 983063167005 * 983063167005 := rfl
  have hBridge8 : (q11EdgeS002G015082P03LogY * q11EdgeS002G015082P03LogY) = N3.frac (13560244015935125914441) (966413190321900520670025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P03LogY ^ 2) = (q11EdgeS002G015082P03LogY * q11EdgeS002G015082P03LogY) := pow_two q11EdgeS002G015082P03LogY
  have hBridge10 : (q11EdgeS002G015082P03LogY ^ 2) = N3.frac (13560244015935125914441) (966413190321900520670025) := hBridge9.trans hBridge8
  have hInt11 : (933954454428153918190379540467133192274933500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (966413190321900520670025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (902585903919262279051875601247320740610542110480925237720620143756265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (183880217771704391395014405117089116452342481 : Int) * (13560244015935125914441 : Int) * (902585903919262279051875601247320740610542110480925237720620143756265625 : Int) = (2493460622687602266554836876206191282828000750409086715341635668121 : Int) * 933954454428153918190379540467133192274933500625 * 966413190321900520670025 := rfl
  have hBridge15 : (q11EdgeS002G015082P03LogP2 * (q11EdgeS002G015082P03LogY ^ 2)) = N3.frac (2493460622687602266554836876206191282828000750409086715341635668121) (902585903919262279051875601247320740610542110480925237720620143756265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (902585903919262279051875601247320740610542110480925237720620143756265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (902585903919262279051875601247320740610542110480925237720620143756265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2493460622687602266554836876206191282828000750409086715341635668121 : Int) * 902585903919262279051875601247320740610542110480925237720620143756265625 = (2493460622687602266554836876206191282828000750409086715341635668121 : Int) * 902585903919262279051875601247320740610542110480925237720620143756265625 := rfl
  have hBridge19 : (q11EdgeS002G015082P03LogP2 * (q11EdgeS002G015082P03LogY ^ 2)) = q11EdgeS002G015082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P03LogY ^ 2) 2 q11EdgeS002G015082P03LogP2 q11EdgeS002G015082P03LogP3 q11EdgeS002G015082P03LogP2_exact hBridge19
theorem q11EdgeS002G015082P03LogP4_exact : (q11EdgeS002G015082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G015082P03LogP4 := by
  have hBridge1 : q11EdgeS002G015082P03LogP4 = N3.frac (33811934487769431494664030760462097313447471988370623995573555168467828663687312117235361) (872270922946190633966228961201278787425154693354258095210378603584124416544968919765916875390625) := rfl
  have hBridge2 : q11EdgeS002G015082P03LogP3 = N3.frac (2493460622687602266554836876206191282828000750409086715341635668121) (902585903919262279051875601247320740610542110480925237720620143756265625) := rfl
  have hBridge3 : q11EdgeS002G015082P03LogY = N3.frac (-116448460771) (983063167005) := rfl
  have hInt4 : (983063167005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (983063167005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (966413190321900520670025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-116448460771 : Int) * (-116448460771 : Int) * (966413190321900520670025 : Int) = (13560244015935125914441 : Int) * 983063167005 * 983063167005 := rfl
  have hBridge8 : (q11EdgeS002G015082P03LogY * q11EdgeS002G015082P03LogY) = N3.frac (13560244015935125914441) (966413190321900520670025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P03LogY ^ 2) = (q11EdgeS002G015082P03LogY * q11EdgeS002G015082P03LogY) := pow_two q11EdgeS002G015082P03LogY
  have hBridge10 : (q11EdgeS002G015082P03LogY ^ 2) = N3.frac (13560244015935125914441) (966413190321900520670025) := hBridge9.trans hBridge8
  have hInt11 : (902585903919262279051875601247320740610542110480925237720620143756265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (966413190321900520670025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (872270922946190633966228961201278787425154693354258095210378603584124416544968919765916875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2493460622687602266554836876206191282828000750409086715341635668121 : Int) * (13560244015935125914441 : Int) * (872270922946190633966228961201278787425154693354258095210378603584124416544968919765916875390625 : Int) = (33811934487769431494664030760462097313447471988370623995573555168467828663687312117235361 : Int) * 902585903919262279051875601247320740610542110480925237720620143756265625 * 966413190321900520670025 := rfl
  have hBridge15 : (q11EdgeS002G015082P03LogP3 * (q11EdgeS002G015082P03LogY ^ 2)) = N3.frac (33811934487769431494664030760462097313447471988370623995573555168467828663687312117235361) (872270922946190633966228961201278787425154693354258095210378603584124416544968919765916875390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (872270922946190633966228961201278787425154693354258095210378603584124416544968919765916875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (872270922946190633966228961201278787425154693354258095210378603584124416544968919765916875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33811934487769431494664030760462097313447471988370623995573555168467828663687312117235361 : Int) * 872270922946190633966228961201278787425154693354258095210378603584124416544968919765916875390625 = (33811934487769431494664030760462097313447471988370623995573555168467828663687312117235361 : Int) * 872270922946190633966228961201278787425154693354258095210378603584124416544968919765916875390625 := rfl
  have hBridge19 : (q11EdgeS002G015082P03LogP3 * (q11EdgeS002G015082P03LogY ^ 2)) = q11EdgeS002G015082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P03LogY ^ 2) 3 q11EdgeS002G015082P03LogP3 q11EdgeS002G015082P03LogP4 q11EdgeS002G015082P03LogP3_exact hBridge19
theorem q11EdgeS002G015082P03LogP5_exact : (q11EdgeS002G015082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G015082P03LogP5 := by
  have hBridge1 : q11EdgeS002G015082P03LogP5 = N3.frac (458498082304965940282365002112146460905971732425141200287136500246970688270002162057198091141133511751945748201) (842974125469456753181127704904794209607849659513973942291301205874596272884049629498808841673116123274925845058603515625) := rfl
  have hBridge2 : q11EdgeS002G015082P03LogP4 = N3.frac (33811934487769431494664030760462097313447471988370623995573555168467828663687312117235361) (872270922946190633966228961201278787425154693354258095210378603584124416544968919765916875390625) := rfl
  have hBridge3 : q11EdgeS002G015082P03LogY = N3.frac (-116448460771) (983063167005) := rfl
  have hInt4 : (983063167005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (983063167005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (966413190321900520670025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-116448460771 : Int) * (-116448460771 : Int) * (966413190321900520670025 : Int) = (13560244015935125914441 : Int) * 983063167005 * 983063167005 := rfl
  have hBridge8 : (q11EdgeS002G015082P03LogY * q11EdgeS002G015082P03LogY) = N3.frac (13560244015935125914441) (966413190321900520670025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P03LogY ^ 2) = (q11EdgeS002G015082P03LogY * q11EdgeS002G015082P03LogY) := pow_two q11EdgeS002G015082P03LogY
  have hBridge10 : (q11EdgeS002G015082P03LogY ^ 2) = N3.frac (13560244015935125914441) (966413190321900520670025) := hBridge9.trans hBridge8
  have hInt11 : (872270922946190633966228961201278787425154693354258095210378603584124416544968919765916875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (966413190321900520670025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (842974125469456753181127704904794209607849659513973942291301205874596272884049629498808841673116123274925845058603515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33811934487769431494664030760462097313447471988370623995573555168467828663687312117235361 : Int) * (13560244015935125914441 : Int) * (842974125469456753181127704904794209607849659513973942291301205874596272884049629498808841673116123274925845058603515625 : Int) = (458498082304965940282365002112146460905971732425141200287136500246970688270002162057198091141133511751945748201 : Int) * 872270922946190633966228961201278787425154693354258095210378603584124416544968919765916875390625 * 966413190321900520670025 := rfl
  have hBridge15 : (q11EdgeS002G015082P03LogP4 * (q11EdgeS002G015082P03LogY ^ 2)) = N3.frac (458498082304965940282365002112146460905971732425141200287136500246970688270002162057198091141133511751945748201) (842974125469456753181127704904794209607849659513973942291301205874596272884049629498808841673116123274925845058603515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (842974125469456753181127704904794209607849659513973942291301205874596272884049629498808841673116123274925845058603515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (842974125469456753181127704904794209607849659513973942291301205874596272884049629498808841673116123274925845058603515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (458498082304965940282365002112146460905971732425141200287136500246970688270002162057198091141133511751945748201 : Int) * 842974125469456753181127704904794209607849659513973942291301205874596272884049629498808841673116123274925845058603515625 = (458498082304965940282365002112146460905971732425141200287136500246970688270002162057198091141133511751945748201 : Int) * 842974125469456753181127704904794209607849659513973942291301205874596272884049629498808841673116123274925845058603515625 := rfl
  have hBridge19 : (q11EdgeS002G015082P03LogP4 * (q11EdgeS002G015082P03LogY ^ 2)) = q11EdgeS002G015082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P03LogY ^ 2) 4 q11EdgeS002G015082P03LogP4 q11EdgeS002G015082P03LogP5 q11EdgeS002G015082P03LogP4_exact hBridge19
theorem q11EdgeS002G015082P03LogP6_exact : (q11EdgeS002G015082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G015082P03LogP6 := by
  have hBridge1 : q11EdgeS002G015082P03LogP6 = N3.frac (6217345876893645234977663585878602375649890518065221070325316144459083149056564409281789427168764661774886633013615154762482055670641) (814661313953751758308793384478610241846095535535903948918482935025985564371373588059825797062130348454667477181143123463457185238906445556640625) := rfl
  have hBridge2 : q11EdgeS002G015082P03LogP5 = N3.frac (458498082304965940282365002112146460905971732425141200287136500246970688270002162057198091141133511751945748201) (842974125469456753181127704904794209607849659513973942291301205874596272884049629498808841673116123274925845058603515625) := rfl
  have hBridge3 : q11EdgeS002G015082P03LogY = N3.frac (-116448460771) (983063167005) := rfl
  have hInt4 : (983063167005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (983063167005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (966413190321900520670025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-116448460771 : Int) * (-116448460771 : Int) * (966413190321900520670025 : Int) = (13560244015935125914441 : Int) * 983063167005 * 983063167005 := rfl
  have hBridge8 : (q11EdgeS002G015082P03LogY * q11EdgeS002G015082P03LogY) = N3.frac (13560244015935125914441) (966413190321900520670025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P03LogY ^ 2) = (q11EdgeS002G015082P03LogY * q11EdgeS002G015082P03LogY) := pow_two q11EdgeS002G015082P03LogY
  have hBridge10 : (q11EdgeS002G015082P03LogY ^ 2) = N3.frac (13560244015935125914441) (966413190321900520670025) := hBridge9.trans hBridge8
  have hInt11 : (842974125469456753181127704904794209607849659513973942291301205874596272884049629498808841673116123274925845058603515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (966413190321900520670025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (814661313953751758308793384478610241846095535535903948918482935025985564371373588059825797062130348454667477181143123463457185238906445556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (458498082304965940282365002112146460905971732425141200287136500246970688270002162057198091141133511751945748201 : Int) * (13560244015935125914441 : Int) * (814661313953751758308793384478610241846095535535903948918482935025985564371373588059825797062130348454667477181143123463457185238906445556640625 : Int) = (6217345876893645234977663585878602375649890518065221070325316144459083149056564409281789427168764661774886633013615154762482055670641 : Int) * 842974125469456753181127704904794209607849659513973942291301205874596272884049629498808841673116123274925845058603515625 * 966413190321900520670025 := rfl
  have hBridge15 : (q11EdgeS002G015082P03LogP5 * (q11EdgeS002G015082P03LogY ^ 2)) = N3.frac (6217345876893645234977663585878602375649890518065221070325316144459083149056564409281789427168764661774886633013615154762482055670641) (814661313953751758308793384478610241846095535535903948918482935025985564371373588059825797062130348454667477181143123463457185238906445556640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (814661313953751758308793384478610241846095535535903948918482935025985564371373588059825797062130348454667477181143123463457185238906445556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (814661313953751758308793384478610241846095535535903948918482935025985564371373588059825797062130348454667477181143123463457185238906445556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6217345876893645234977663585878602375649890518065221070325316144459083149056564409281789427168764661774886633013615154762482055670641 : Int) * 814661313953751758308793384478610241846095535535903948918482935025985564371373588059825797062130348454667477181143123463457185238906445556640625 = (6217345876893645234977663585878602375649890518065221070325316144459083149056564409281789427168764661774886633013615154762482055670641 : Int) * 814661313953751758308793384478610241846095535535903948918482935025985564371373588059825797062130348454667477181143123463457185238906445556640625 := rfl
  have hBridge19 : (q11EdgeS002G015082P03LogP5 * (q11EdgeS002G015082P03LogY ^ 2)) = q11EdgeS002G015082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P03LogY ^ 2) 5 q11EdgeS002G015082P03LogP5 q11EdgeS002G015082P03LogP6 q11EdgeS002G015082P03LogP5_exact hBridge19
def q11EdgeS002G015082P03LogPositive : QI := ⟨((1262533418421 : Rat) / 1099511627776), ((1262533418427 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G015082P03LogPositive_exact : logPos q11EdgeS002G015082P03LogArgument q11EdgeS002G015082P03LogK = q11EdgeS002G015082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G015082P03LogArgument q11EdgeS002G015082P03LogK q11EdgeS002G015082P03LogDown q11EdgeS002G015082P03LogUp q11EdgeS002G015082P03LogY q11EdgeS002G015082P03LogH0 q11EdgeS002G015082P03LogP6 q11EdgeS002G015082P03LogPositive
    q11EdgeS002G015082P03LogDown_exact q11EdgeS002G015082P03LogUp_exact q11EdgeS002G015082P03LogY_exact q11EdgeS002G015082P03LogH0_exact q11EdgeS002G015082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082P03LogDown = N3.frac (433307353117) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G015082P03LogUp = N3.frac (866614706235) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G015082P03LogY = N3.frac (-116448460771) (983063167005) := rfl
  have hBridge7 : q11EdgeS002G015082P03LogH0 = N3.frac (7246131122008147969410917133204458095867814223223860276080694171843441608045612762025458871428626808226489998101922046748) (7212111962349796666105203697518794904422713753619554839603354761371545890230202385712031200981104610241032229945830078125) := rfl
  have hBridge8 : q11EdgeS002G015082P03LogP6 = N3.frac (6217345876893645234977663585878602375649890518065221070325316144459083149056564409281789427168764661774886633013615154762482055670641) (814661313953751758308793384478610241846095535535903948918482935025985564371373588059825797062130348454667477181143123463457185238906445556640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (433307353117 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 433307353116 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G015082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (983063167005 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 983063167004 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-116448460771 : Int) * 1 < (0 : Int) * 983063167005 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116448460770 rfl
  have hBridge16 : q11EdgeS002G015082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G015082P03LogY) = N3.frac (116448460771) (983063167005) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-116448460771) (983063167005))
  have hInt18 : (983063167005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7212111962349796666105203697518794904422713753619554839603354761371545890230202385712031200981104610241032229945830078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7089961626502236432199172085393462579252849263889810862518748729736457940342394845800175954367858361306755300370825116195149072265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-116448460771 : Int) * (7246131122008147969410917133204458095867814223223860276080694171843441608045612762025458871428626808226489998101922046748 : Int) * (7089961626502236432199172085393462579252849263889810862518748729736457940342394845800175954367858361306755300370825116195149072265625 : Int) = (-843800815702688033558310491765091120098976521774599530510367944900359342848128695697378605892830381604161360626995533920434506122708 : Int) * 983063167005 * 7212111962349796666105203697518794904422713753619554839603354761371545890230202385712031200981104610241032229945830078125 := rfl
  have hBridge22 : (q11EdgeS002G015082P03LogY * q11EdgeS002G015082P03LogH0) = N3.frac (-843800815702688033558310491765091120098976521774599530510367944900359342848128695697378605892830381604161360626995533920434506122708) (7089961626502236432199172085393462579252849263889810862518748729736457940342394845800175954367858361306755300370825116195149072265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7089961626502236432199172085393462579252849263889810862518748729736457940342394845800175954367858361306755300370825116195149072265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7089961626502236432199172085393462579252849263889810862518748729736457940342394845800175954367858361306755300370825116195149072265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-843800815702688033558310491765091120098976521774599530510367944900359342848128695697378605892830381604161360626995533920434506122708 : Int) * (7089961626502236432199172085393462579252849263889810862518748729736457940342394845800175954367858361306755300370825116195149072265625 : Int) = (-1687601631405376067116620983530182240197953043549199061020735889800718685696257391394757211785660763208322721253991067840869012245416 : Int) * 1 * 7089961626502236432199172085393462579252849263889810862518748729736457940342394845800175954367858361306755300370825116195149072265625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G015082P03LogY * q11EdgeS002G015082P03LogH0)) = N3.frac (-1687601631405376067116620983530182240197953043549199061020735889800718685696257391394757211785660763208322721253991067840869012245416) (7089961626502236432199172085393462579252849263889810862518748729736457940342394845800175954367858361306755300370825116195149072265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (983063167005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (814661313953751758308793384478610241846095535535903948918482935025985564371373588059825797062130348454667477181143123463457185238906445556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (800863531331829801624629747285735195030251654957717255909289578686693010882334811440102601468496285103969617791868129018163944907182307911818742921142578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (116448460771 : Int) * (6217345876893645234977663585878602375649890518065221070325316144459083149056564409281789427168764661774886633013615154762482055670641 : Int) * (800863531331829801624629747285735195030251654957717255909289578686693010882334811440102601468496285103969617791868129018163944907182307911818742921142578125 : Int) = (724000357445188242484487535141419618309173681623362762627220209256216513097540486274285244394344453313223969317458237858249985482354076584924211 : Int) * 983063167005 * 814661313953751758308793384478610241846095535535903948918482935025985564371373588059825797062130348454667477181143123463457185238906445556640625 := rfl
  have hBridge32 : ((-q11EdgeS002G015082P03LogY) * q11EdgeS002G015082P03LogP6) = N3.frac (724000357445188242484487535141419618309173681623362762627220209256216513097540486274285244394344453313223969317458237858249985482354076584924211) (800863531331829801624629747285735195030251654957717255909289578686693010882334811440102601468496285103969617791868129018163944907182307911818742921142578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (983063167005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (983063167005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (966413190321900520670025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-116448460771 : Int) * (-116448460771 : Int) * (966413190321900520670025 : Int) = (13560244015935125914441 : Int) * 983063167005 * 983063167005 := rfl
  have hBridge37 : (q11EdgeS002G015082P03LogY * q11EdgeS002G015082P03LogY) = N3.frac (13560244015935125914441) (966413190321900520670025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G015082P03LogY ^ 2) = (q11EdgeS002G015082P03LogY * q11EdgeS002G015082P03LogY) := pow_two q11EdgeS002G015082P03LogY
  have hBridge39 : (q11EdgeS002G015082P03LogY ^ 2) = N3.frac (13560244015935125914441) (966413190321900520670025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (966413190321900520670025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (966413190321900520670025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 966413190321900520670025 - (13560244015935125914441 : Int) * 1) * (966413190321900520670025 : Int) = (952852946305965394755584 : Int) * 1 * 966413190321900520670025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G015082P03LogY ^ 2)) = N3.frac (952852946305965394755584) (966413190321900520670025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (800863531331829801624629747285735195030251654957717255909289578686693010882334811440102601468496285103969617791868129018163944907182307911818742921142578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (966413190321900520670025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (789626200325714481958154363897084124204525299693761478165995891796815643020502838811137025994680155849168563035864897810888599826901505252576460800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (952852946305965394755584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (724000357445188242484487535141419618309173681623362762627220209256216513097540486274285244394344453313223969317458237858249985482354076584924211 : Int) * 966413190321900520670025 * (789626200325714481958154363897084124204525299693761478165995891796815643020502838811137025994680155849168563035864897810888599826901505252576460800000000000 : Int) = (724000357445188242484487535141419618309173681623362762627220209256216513097540486274285244394344453313223969317458237858249985482354076584924211 : Int) * 800863531331829801624629747285735195030251654957717255909289578686693010882334811440102601468496285103969617791868129018163944907182307911818742921142578125 * (952852946305965394755584 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G015082P03LogY) * q11EdgeS002G015082P03LogP6) / ((1 : Rat) - (q11EdgeS002G015082P03LogY ^ 2))) = N3.frac (724000357445188242484487535141419618309173681623362762627220209256216513097540486274285244394344453313223969317458237858249985482354076584924211) (789626200325714481958154363897084124204525299693761478165995891796815643020502838811137025994680155849168563035864897810888599826901505252576460800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (789626200325714481958154363897084124204525299693761478165995891796815643020502838811137025994680155849168563035864897810888599826901505252576460800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (394813100162857240979077181948542062102262649846880739082997945898407821510251419405568512997340077924584281517932448905444299913450752626288230400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (724000357445188242484487535141419618309173681623362762627220209256216513097540486274285244394344453313223969317458237858249985482354076584924211 : Int) * (394813100162857240979077181948542062102262649846880739082997945898407821510251419405568512997340077924584281517932448905444299913450752626288230400000000000 : Int) = (724000357445188242484487535141419618309173681623362762627220209256216513097540486274285244394344453313223969317458237858249985482354076584924211 : Int) * 1 * 789626200325714481958154363897084124204525299693761478165995891796815643020502838811137025994680155849168563035864897810888599826901505252576460800000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G015082P03LogY) * q11EdgeS002G015082P03LogP6) / ((1 : Rat) - (q11EdgeS002G015082P03LogY ^ 2)))) = N3.frac (724000357445188242484487535141419618309173681623362762627220209256216513097540486274285244394344453313223969317458237858249985482354076584924211) (394813100162857240979077181948542062102262649846880739082997945898407821510251419405568512997340077924584281517932448905444299913450752626288230400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G015082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G015082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G015082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G015082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((866614706235 : Int) * 549755813888 - (433307353117 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G015082P03LogUp - q11EdgeS002G015082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (866614706234 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (433307353117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (866614706234 : Int) = (1 : Int) * 1099511627776 * (433307353117 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G015082P03LogUp - q11EdgeS002G015082P03LogDown) / q11EdgeS002G015082P03LogDown) = N3.frac (1) (866614706234) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (7089961626502236432199172085393462579252849263889810862518748729736457940342394845800175954367858361306755300370825116195149072265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (394813100162857240979077181948542062102262649846880739082997945898407821510251419405568512997340077924584281517932448905444299913450752626288230400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (6080121742508001511077788602007547756374844807641963381878168366835480451257871858845755100159037200038597935376159713143842218667141590444838748160000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1687601631405376067116620983530182240197953043549199061020735889800718685696257391394757211785660763208322721253991067840869012245416 : Int) * 394813100162857240979077181948542062102262649846880739082997945898407821510251419405568512997340077924584281517932448905444299913450752626288230400000000000 - (724000357445188242484487535141419618309173681623362762627220209256216513097540486274285244394344453313223969317458237858249985482354076584924211 : Int) * 7089961626502236432199172085393462579252849263889810862518748729736457940342394845800175954367858361306755300370825116195149072265625) * (6080121742508001511077788602007547756374844807641963381878168366835480451257871858845755100159037200038597935376159713143842218667141590444838748160000000000 : Int) = (-1447232568018979370124427433525773920905379327076204536674321551652596498360778221850258041919832533857527384447774312888425144173705312586191885373517795499 : Int) * 7089961626502236432199172085393462579252849263889810862518748729736457940342394845800175954367858361306755300370825116195149072265625 * 394813100162857240979077181948542062102262649846880739082997945898407821510251419405568512997340077924584281517932448905444299913450752626288230400000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G015082P03LogY * q11EdgeS002G015082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G015082P03LogY) * q11EdgeS002G015082P03LogP6) / ((1 : Rat) - (q11EdgeS002G015082P03LogY ^ 2))))) = N3.frac (-1447232568018979370124427433525773920905379327076204536674321551652596498360778221850258041919832533857527384447774312888425144173705312586191885373517795499) (6080121742508001511077788602007547756374844807641963381878168366835480451257871858845755100159037200038597935376159713143842218667141590444838748160000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G015082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (6080121742508001511077788602007547756374844807641963381878168366835480451257871858845755100159037200038597935376159713143842218667141590444838748160000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (296880944458398511283095146582399792791740469123142743255769939786888693909075774357702885749952988283134664813289048493351670833356522970939392000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1447232568018979370124427433525773920905379327076204536674321551652596498360778221850258041919832533857527384447774312888425144173705312586191885373517795499 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 6080121742508001511077788602007547756374844807641963381878168366835480451257871858845755100159037200038597935376159713143842218667141590444838748160000000000) * (296880944458398511283095146582399792791740469123142743255769939786888693909075774357702885749952988283134664813289048493351670833356522970939392000000000000000000000 : Int) = (340898726491323568376832648542338183349716136096609737258338844065437037726469422192246877592213008577016041867221311837706222364136580932056577377701173296838099553 : Int) * 6080121742508001511077788602007547756374844807641963381878168366835480451257871858845755100159037200038597935376159713143842218667141590444838748160000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G015082P03LogY * q11EdgeS002G015082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G015082P03LogY) * q11EdgeS002G015082P03LogP6) / ((1 : Rat) - (q11EdgeS002G015082P03LogY ^ 2))))) + ((q11EdgeS002G015082P03LogK : Rat) * L2.lo)) = N3.frac (340898726491323568376832648542338183349716136096609737258338844065437037726469422192246877592213008577016041867221311837706222364136580932056577377701173296838099553) (296880944458398511283095146582399792791740469123142743255769939786888693909075774357702885749952988283134664813289048493351670833356522970939392000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (7089961626502236432199172085393462579252849263889810862518748729736457940342394845800175954367858361306755300370825116195149072265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (394813100162857240979077181948542062102262649846880739082997945898407821510251419405568512997340077924584281517932448905444299913450752626288230400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (30400608712540007555388943010037738781874224038209816909390841834177402256289359294228775500795186000192989676880798565719211093335707952224193740800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1687601631405376067116620983530182240197953043549199061020735889800718685696257391394757211785660763208322721253991067840869012245416 : Int) * 394813100162857240979077181948542062102262649846880739082997945898407821510251419405568512997340077924584281517932448905444299913450752626288230400000000000 + (724000357445188242484487535141419618309173681623362762627220209256216513097540486274285244394344453313223969317458237858249985482354076584924211 : Int) * 7089961626502236432199172085393462579252849263889810862518748729736457940342394845800175954367858361306755300370825116195149072265625) * (30400608712540007555388943010037738781874224038209816909390841834177402256289359294228775500795186000192989676880798565719211093335707952224193740800000000000 : Int) = (-7236162839983400795575578178286258524115118014161409936401609892818390579578433766234268974712922741650907876428635073167237152238356065166676899073510649001 : Int) * 7089961626502236432199172085393462579252849263889810862518748729736457940342394845800175954367858361306755300370825116195149072265625 * 394813100162857240979077181948542062102262649846880739082997945898407821510251419405568512997340077924584281517932448905444299913450752626288230400000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G015082P03LogY * q11EdgeS002G015082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G015082P03LogY) * q11EdgeS002G015082P03LogP6) / ((1 : Rat) - (q11EdgeS002G015082P03LogY ^ 2))))) = N3.frac (-7236162839983400795575578178286258524115118014161409936401609892818390579578433766234268974712922741650907876428635073167237152238356065166676899073510649001) (30400608712540007555388943010037738781874224038209816909390841834177402256289359294228775500795186000192989676880798565719211093335707952224193740800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (30400608712540007555388943010037738781874224038209816909390841834177402256289359294228775500795186000192989676880798565719211093335707952224193740800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (866614706234 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (30400608712540007555388943010037738781874224038209816909390841834177402256289359294228775500795186000192989676880798565719211093335707952224193740800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-7236162839983400795575578178286258524115118014161409936401609892818390579578433766234268974712922741650907876428635073167237152238356065166676899073510649001 : Int) * 866614706234 + (1 : Int) * 30400608712540007555388943010037738781874224038209816909390841834177402256289359294228775500795186000192989676880798565719211093335707952224193740800000000000) * (30400608712540007555388943010037738781874224038209816909390841834177402256289359294228775500795186000192989676880798565719211093335707952224193740800000000000 : Int) = (-7236162839948321066955866350942335773499390734848665339751495370883121177744253072989616053862327353737243894330925762120746764408680278034129007873510649001 : Int) * 30400608712540007555388943010037738781874224038209816909390841834177402256289359294228775500795186000192989676880798565719211093335707952224193740800000000000 * 866614706234 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G015082P03LogY * q11EdgeS002G015082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G015082P03LogY) * q11EdgeS002G015082P03LogP6) / ((1 : Rat) - (q11EdgeS002G015082P03LogY ^ 2))))) + ((q11EdgeS002G015082P03LogUp - q11EdgeS002G015082P03LogDown) / q11EdgeS002G015082P03LogDown)) = N3.frac (-7236162839948321066955866350942335773499390734848665339751495370883121177744253072989616053862327353737243894330925762120746764408680278034129007873510649001) (30400608712540007555388943010037738781874224038209816909390841834177402256289359294228775500795186000192989676880798565719211093335707952224193740800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G015082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (30400608712540007555388943010037738781874224038209816909390841834177402256289359294228775500795186000192989676880798565719211093335707952224193740800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (296880944458398511283095146582399792791740469123142743255769939786888693909075774357702885749952988283134664813289048493351670833356522970939392000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-7236162839948321066955866350942335773499390734848665339751495370883121177744253072989616053862327353737243894330925762120746764408680278034129007873510649001 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 30400608712540007555388943010037738781874224038209816909390841834177402256289359294228775500795186000192989676880798565719211093335707952224193740800000000000) * (296880944458398511283095146582399792791740469123142743255769939786888693909075774357702885749952988283134664813289048493351670833356522970939392000000000000000000000 : Int) = (340898726492754972514792336375459412315910313699660839027712485036689781358094614769688566657148692504153254551884751040067208065441345404988890279856932519479197087 : Int) * 30400608712540007555388943010037738781874224038209816909390841834177402256289359294228775500795186000192989676880798565719211093335707952224193740800000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G015082P03LogY * q11EdgeS002G015082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G015082P03LogY) * q11EdgeS002G015082P03LogP6) / ((1 : Rat) - (q11EdgeS002G015082P03LogY ^ 2))))) + ((q11EdgeS002G015082P03LogUp - q11EdgeS002G015082P03LogDown) / q11EdgeS002G015082P03LogDown)) + ((q11EdgeS002G015082P03LogK : Rat) * L2.hi)) = N3.frac (340898726492754972514792336375459412315910313699660839027712485036689781358094614769688566657148692504153254551884751040067208065441345404988890279856932519479197087) (296880944458398511283095146582399792791740469123142743255769939786888693909075774357702885749952988283134664813289048493351670833356522970939392000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (296880944458398511283095146582399792791740469123142743255769939786888693909075774357702885749952988283134664813289048493351670833356522970939392000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1262533418421 : Int) * 296880944458398511283095146582399792791740469123142743255769939786888693909075774357702885749952988283134664813289048493351670833356522970939392000000000000000000000 ≤ (340898726491323568376832648542338183349716136096609737258338844065437037726469422192246877592213008577016041867221311837706222364136580932056577377701173296838099553 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 123680933380649281856283880886959650828914962481052656684995854608557879539262809322990065486989466087222934040741816726054325453969228516174584511523273453367984128 rfl
  have hInt115 : (340898726491323568376832648542338183349716136096609737258338844065437037726469422192246877592213008577016041867221311837706222364136580932056577377701173296838099553 : Int) * 1099511627776 < ((1262533418421 : Int)+1) * 296880944458398511283095146582399792791740469123142743255769939786888693909075774357702885749952988283134664813289048493351670833356522970939392000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 173200011077749229426811265695440141962825506642090086570774085178330814369812965034712820262963522195911730772547231767297345379387294454764807488476726546632015871 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G015082P03LogY * q11EdgeS002G015082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G015082P03LogY) * q11EdgeS002G015082P03LogP6) / ((1 : Rat) - (q11EdgeS002G015082P03LogY ^ 2))))) + ((q11EdgeS002G015082P03LogK : Rat) * L2.lo))) = N3.frac (1262533418421) 1099511627776 := root129_rdn_cert (1262533418421 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (296880944458398511283095146582399792791740469123142743255769939786888693909075774357702885749952988283134664813289048493351670833356522970939392000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1262533418427 : Int)-1) * 296880944458398511283095146582399792791740469123142743255769939786888693909075774357702885749952988283134664813289048493351670833356522970939392000000000000000000000 < (340898726492754972514792336375459412315910313699660839027712485036689781358094614769688566657148692504153254551884751040067208065441345404988890279856932519479197087 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 213121704822015166304752855336722578894571507419584668656055927988347613146268419044768836211701423289362638076635025056758483985288664579323066890760816896887488511 rfl
  have hInt119 : (340898726492754972514792336375459412315910313699660839027712485036689781358094614769688566657148692504153254551884751040067208065441345404988890279856932519479197087 : Int) * 1099511627776 ≤ (1262533418427 : Int) * 296880944458398511283095146582399792791740469123142743255769939786888693909075774357702885749952988283134664813289048493351670833356522970939392000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83759239636383344978342291245677213897168961703558074599714011798541080762807355312934049538251564993772026736654023436593186848067858391616325109239183103112511488 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G015082P03LogY * q11EdgeS002G015082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G015082P03LogY) * q11EdgeS002G015082P03LogP6) / ((1 : Rat) - (q11EdgeS002G015082P03LogY ^ 2))))) + ((q11EdgeS002G015082P03LogUp - q11EdgeS002G015082P03LogDown) / q11EdgeS002G015082P03LogDown)) + ((q11EdgeS002G015082P03LogK : Rat) * L2.hi))) = N3.frac (1262533418427) 1099511627776 := root129_rup_cert (1262533418427 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G015082P03LogPositive.lo = N3.frac (1262533418421) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G015082P03LogPositive.hi = N3.frac (1262533418427) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1262533418421 : Int) * 1099511627776 = (1262533418421 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G015082P03LogY * q11EdgeS002G015082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G015082P03LogY) * q11EdgeS002G015082P03LogP6) / ((1 : Rat) - (q11EdgeS002G015082P03LogY ^ 2))))) + ((q11EdgeS002G015082P03LogK : Rat) * L2.lo))) = q11EdgeS002G015082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1262533418427 : Int) * 1099511627776 = (1262533418427 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G015082P03LogY * q11EdgeS002G015082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G015082P03LogY) * q11EdgeS002G015082P03LogP6) / ((1 : Rat) - (q11EdgeS002G015082P03LogY ^ 2))))) + ((q11EdgeS002G015082P03LogUp - q11EdgeS002G015082P03LogDown) / q11EdgeS002G015082P03LogDown)) + ((q11EdgeS002G015082P03LogK : Rat) * L2.hi))) = q11EdgeS002G015082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G015082P03LogValue : QI := ⟨((1262533418421 : Rat) / 1099511627776), ((1262533418427 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G015082P03LogValue_exact : logI q11EdgeS002G015082P03LogArgument = q11EdgeS002G015082P03LogValue := by
  refine q11LogI082_exact q11EdgeS002G015082P03LogArgument q11EdgeS002G015082P03LogK q11EdgeS002G015082P03LogPositive q11EdgeS002G015082P03LogValue q11EdgeS002G015082P03LogK_exact q11EdgeS002G015082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082P03LogArgument = N3.frac (4979326212823567553947540964861993398514401) (1579371729473596684321433835613901626562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1579371729473596684321433835613901626562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1579371729473596684321433835613901626562499 rfl
  have hInt7 : (0 : Int) * 1579371729473596684321433835613901626562500 < (4979326212823567553947540964861993398514401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4979326212823567553947540964861993398514400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G015082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G015082P03LogPositive.lo = N3.frac (1262533418421) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G015082P03LogPositive.hi = N3.frac (1262533418427) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G015082P03LogValue.lo = N3.frac (1262533418421) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G015082P03LogValue.hi = N3.frac (1262533418427) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1262533418421 : Int) * 1099511627776 = (1262533418421 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G015082P03LogPositive.lo = q11EdgeS002G015082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1262533418427 : Int) * 1099511627776 = (1262533418427 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G015082P03LogPositive.hi = q11EdgeS002G015082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G015082P03AtanMagnitude : Rat := ((2221532460932834055951 : Rat) / 210046989612500000000)
def q11EdgeS002G015082P03AtanReduced : Rat := ((210046989612500000000 : Rat) / 2221532460932834055951)
def q11EdgeS002G015082P03AtanRatio : Rat := ((210046989612500000000 : Rat) / 2221532460932834055951)
def q11EdgeS002G015082P03AtanDown : Rat := ((25989841643 : Rat) / 274877906944)
def q11EdgeS002G015082P03AtanUp : Rat := ((103959366573 : Rat) / 1099511627776)
def q11EdgeS002G015082P03AtanIndex : Nat := 0
theorem q11EdgeS002G015082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G015082P03AtanArgument = q11EdgeS002G015082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS002G015082P03AtanArgument = N3.frac (2221532460932834055951) (210046989612500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (210046989612500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 210046989612499999999 rfl
  have hInt5 : (0 : Int) * 210046989612500000000 ≤ (2221532460932834055951 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2221532460932834055951 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G015082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G015082P03AtanMagnitude = N3.frac (2221532460932834055951) (210046989612500000000) := rfl
  have hInt8 : (210046989612500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (210046989612500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2221532460932834055951 : Int) * 210046989612500000000 = (2221532460932834055951 : Int) * 210046989612500000000 := rfl
  have hBridge11 : q11EdgeS002G015082P03AtanArgument = q11EdgeS002G015082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G015082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS002G015082P03AtanMagnitude = q11EdgeS002G015082P03AtanReduced := by
  have hBridge1 : q11EdgeS002G015082P03AtanMagnitude = N3.frac (2221532460932834055951) (210046989612500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (210046989612500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 210046989612499999999 rfl
  have hInt5 : (1 : Int) * 210046989612500000000 < (2221532460932834055951 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2011485471320334055950 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G015082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (210046989612500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2221532460932834055951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2221532460932834055951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 210046989612500000000 * (2221532460932834055951 : Int) = (210046989612500000000 : Int) * 1 * (2221532460932834055951 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G015082P03AtanMagnitude) = N3.frac (210046989612500000000) (2221532460932834055951) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G015082P03AtanReduced = N3.frac (210046989612500000000) (2221532460932834055951) := rfl
  have hInt14 : (2221532460932834055951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2221532460932834055951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (210046989612500000000 : Int) * 2221532460932834055951 = (210046989612500000000 : Int) * 2221532460932834055951 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G015082P03AtanMagnitude) = q11EdgeS002G015082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G015082P03AtanIndex_exact : atIdx q11EdgeS002G015082P03AtanReduced = q11EdgeS002G015082P03AtanIndex := by
  have hBridge1 : q11EdgeS002G015082P03AtanReduced = N3.frac (210046989612500000000) (2221532460932834055951) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2221532460932834055951 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2221532460932834055950 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (210046989612500000000 : Int) * 8 < (1 : Int) * 2221532460932834055951 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 541156544032834055950 rfl
  have hBridge13 : q11EdgeS002G015082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G015082P03AtanIndex]
theorem q11EdgeS002G015082P03AtanRatio_exact : (q11EdgeS002G015082P03AtanReduced - (q11EdgeS002G015082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS002G015082P03AtanReduced * ((q11EdgeS002G015082P03AtanIndex : Rat) / 4)) = q11EdgeS002G015082P03AtanRatio := by
  have hBridge1 : q11EdgeS002G015082P03AtanReduced = N3.frac (210046989612500000000) (2221532460932834055951) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G015082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G015082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G015082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G015082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2221532460932834055951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2221532460932834055951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((210046989612500000000 : Int) * 1 - (0 : Int) * 2221532460932834055951) * (2221532460932834055951 : Int) = (210046989612500000000 : Int) * 2221532460932834055951 * 1 := rfl
  have hBridge16 : (q11EdgeS002G015082P03AtanReduced - ((q11EdgeS002G015082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (210046989612500000000) (2221532460932834055951) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2221532460932834055951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (210046989612500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2221532460932834055951 * 1 := rfl
  have hBridge22 : (q11EdgeS002G015082P03AtanReduced * ((q11EdgeS002G015082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G015082P03AtanReduced * ((q11EdgeS002G015082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2221532460932834055951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2221532460932834055951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (210046989612500000000 : Int) * 1 * (2221532460932834055951 : Int) = (210046989612500000000 : Int) * 2221532460932834055951 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G015082P03AtanReduced - ((q11EdgeS002G015082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G015082P03AtanReduced * ((q11EdgeS002G015082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (210046989612500000000) (2221532460932834055951) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G015082P03AtanRatio = N3.frac (210046989612500000000) (2221532460932834055951) := rfl
  have hInt35 : (2221532460932834055951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2221532460932834055951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (210046989612500000000 : Int) * 2221532460932834055951 = (210046989612500000000 : Int) * 2221532460932834055951 := rfl
  have hBridge38 : ((q11EdgeS002G015082P03AtanReduced - ((q11EdgeS002G015082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G015082P03AtanReduced * ((q11EdgeS002G015082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G015082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G015082P03AtanDown_exact : rdn q11EdgeS002G015082P03AtanRatio = q11EdgeS002G015082P03AtanDown := by
  have hBridge1 : q11EdgeS002G015082P03AtanRatio = N3.frac (210046989612500000000) (2221532460932834055951) := rfl
  have hInt2 : 0 < (2221532460932834055951 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (103959366572 : Int) * 2221532460932834055951 ≤ (210046989612500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 574673783344432930028 rfl
  have hInt4 : (210046989612500000000 : Int) * 1099511627776 < ((103959366572 : Int)+1) * 2221532460932834055951 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1646858677588401125922 rfl
  have hBridge5 : (rdn q11EdgeS002G015082P03AtanRatio) = N3.frac (103959366572) 1099511627776 := root129_rdn_cert (103959366572 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G015082P03AtanDown = N3.frac (25989841643) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (103959366572 : Int) * 274877906944 = (25989841643 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G015082P03AtanRatio) = q11EdgeS002G015082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G015082P03AtanUp_exact : rup q11EdgeS002G015082P03AtanRatio = q11EdgeS002G015082P03AtanUp := by
  have hBridge1 : q11EdgeS002G015082P03AtanRatio = N3.frac (210046989612500000000) (2221532460932834055951) := rfl
  have hInt2 : 0 < (2221532460932834055951 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((103959366573 : Int)-1) * 2221532460932834055951 < (210046989612500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 574673783344432930027 rfl
  have hInt4 : (210046989612500000000 : Int) * 1099511627776 ≤ (103959366573 : Int) * 2221532460932834055951 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1646858677588401125923 rfl
  have hBridge5 : (rup q11EdgeS002G015082P03AtanRatio) = N3.frac (103959366573) 1099511627776 := root129_rup_cert (103959366573 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G015082P03AtanUp = N3.frac (103959366573) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (103959366573 : Int) * 1099511627776 = (103959366573 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G015082P03AtanRatio) = q11EdgeS002G015082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G015082P03AtanH0 : Rat := ((8507704743324761674294691835580100526302782319453249432958211473323776945965218246884305360595178808429003694947712573 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS002G015082P03AtanH1 : Rat := ((37443785236063909551451615553399103279362280141534821394414698246659070247806972398861598517083 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS002G015082P03AtanH2 : Rat := ((297036214113346525711203053153259917502782453851766180794908583502629453 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS002G015082P03AtanH3 : Rat := ((561288965555176060012308522612614072561798353039 : Rat) / (693 * 2 ^ 152))
def q11EdgeS002G015082P03AtanH4 : Rat := ((825057254167403605155455 : Rat) / (99 * 2 ^ 76))
def q11EdgeS002G015082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G015082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G015082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G015082P03AtanP1 : Rat := ((675471868628216939449 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G015082P03AtanP2 : Rat := ((456262245308095163592374364474668532423601 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G015082P03AtanP3 : Rat := ((308192311422764947007087106263057587722311032884571042635535849 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G015082P03AtanP4 : Rat := ((208175236493584407123520614660332942579491175911297706519724257602703153826901807201 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G015082P03AtanP5 : Rat := ((140616515996442439434468346888010592469879284972961066053691441819525287627522557449031426709659289172249 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G015082P03AtanP6 : Rat := ((94982500820106533234543617732933752979868572308911110902756444136734430795466174095658219929118453397691316760475131364150801 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G015082P03AtanH6_exact : hsum (-q11EdgeS002G015082P03AtanDown ^ 2) 6 0 = q11EdgeS002G015082P03AtanH6 := by
  have hBridge1 : q11EdgeS002G015082P03AtanDown = N3.frac (25989841643) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25989841643 : Int) * (25989841643 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (675471868628216939449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G015082P03AtanDown * q11EdgeS002G015082P03AtanDown) = N3.frac (675471868628216939449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P03AtanDown ^ 2) = (q11EdgeS002G015082P03AtanDown * q11EdgeS002G015082P03AtanDown) := pow_two q11EdgeS002G015082P03AtanDown
  have hBridge8 : (q11EdgeS002G015082P03AtanDown ^ 2) = N3.frac (675471868628216939449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082P03AtanDown ^ 2)) = N3.frac (-675471868628216939449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (675471868628216939449) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G015082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G015082P03AtanH5_exact : hsum (-q11EdgeS002G015082P03AtanDown ^ 2) 5 1 = q11EdgeS002G015082P03AtanH5 := by
  have hBridge1 : q11EdgeS002G015082P03AtanDown = N3.frac (25989841643) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25989841643 : Int) * (25989841643 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (675471868628216939449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G015082P03AtanDown * q11EdgeS002G015082P03AtanDown) = N3.frac (675471868628216939449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P03AtanDown ^ 2) = (q11EdgeS002G015082P03AtanDown * q11EdgeS002G015082P03AtanDown) := pow_two q11EdgeS002G015082P03AtanDown
  have hBridge8 : (q11EdgeS002G015082P03AtanDown ^ 2) = N3.frac (675471868628216939449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082P03AtanDown ^ 2)) = N3.frac (-675471868628216939449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (675471868628216939449) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G015082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-675471868628216939449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G015082P03AtanDown ^ 2)) * q11EdgeS002G015082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G015082P03AtanDown ^ 2)) * q11EdgeS002G015082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G015082P03AtanDown ^ 2)) * q11EdgeS002G015082P03AtanH6)) = q11EdgeS002G015082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G015082P03AtanDown ^ 2) 5 0 q11EdgeS002G015082P03AtanH6 q11EdgeS002G015082P03AtanH5 q11EdgeS002G015082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5801b48d1ae20b52 : q11EdgeS002G015082P03AtanH4 = N3.frac (825057254167403605155455) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G015082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P03AtanH4_exact : hsum (-q11EdgeS002G015082P03AtanDown ^ 2) 4 2 = q11EdgeS002G015082P03AtanH4 := by
  have hBridge1 : q11EdgeS002G015082P03AtanDown = N3.frac (25989841643) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25989841643 : Int) * (25989841643 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (675471868628216939449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G015082P03AtanDown * q11EdgeS002G015082P03AtanDown) = N3.frac (675471868628216939449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P03AtanDown ^ 2) = (q11EdgeS002G015082P03AtanDown * q11EdgeS002G015082P03AtanDown) := pow_two q11EdgeS002G015082P03AtanDown
  have hBridge8 : (q11EdgeS002G015082P03AtanDown ^ 2) = N3.frac (675471868628216939449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082P03AtanDown ^ 2)) = N3.frac (-675471868628216939449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (675471868628216939449) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082P03AtanH4 = N3.frac (825057254167403605155455) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_5801b48d1ae20b52
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G015082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-675471868628216939449 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-675471868628216939449 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G015082P03AtanDown ^ 2)) * q11EdgeS002G015082P03AtanH5) = N3.frac (-675471868628216939449) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-675471868628216939449 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (825057254167403605155455 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G015082P03AtanDown ^ 2)) * q11EdgeS002G015082P03AtanH5)) = N3.frac (825057254167403605155455) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (825057254167403605155455 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (825057254167403605155455 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G015082P03AtanDown ^ 2)) * q11EdgeS002G015082P03AtanH5)) = q11EdgeS002G015082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G015082P03AtanDown ^ 2) 4 1 q11EdgeS002G015082P03AtanH5 q11EdgeS002G015082P03AtanH4 q11EdgeS002G015082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_aadafe2731506c44 : q11EdgeS002G015082P03AtanH3 = N3.frac (561288965555176060012308522612614072561798353039) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G015082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P03AtanH3_exact : hsum (-q11EdgeS002G015082P03AtanDown ^ 2) 3 3 = q11EdgeS002G015082P03AtanH3 := by
  have hBridge1 : q11EdgeS002G015082P03AtanDown = N3.frac (25989841643) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25989841643 : Int) * (25989841643 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (675471868628216939449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G015082P03AtanDown * q11EdgeS002G015082P03AtanDown) = N3.frac (675471868628216939449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P03AtanDown ^ 2) = (q11EdgeS002G015082P03AtanDown * q11EdgeS002G015082P03AtanDown) := pow_two q11EdgeS002G015082P03AtanDown
  have hBridge8 : (q11EdgeS002G015082P03AtanDown ^ 2) = N3.frac (675471868628216939449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082P03AtanDown ^ 2)) = N3.frac (-675471868628216939449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (675471868628216939449) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082P03AtanH3 = N3.frac (561288965555176060012308522612614072561798353039) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_aadafe2731506c44
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G015082P03AtanH4 = N3.frac (825057254167403605155455) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_5801b48d1ae20b52
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-675471868628216939449 : Int) * (825057254167403605155455 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-557302965197721840967531612769428777967044295 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G015082P03AtanDown ^ 2)) * q11EdgeS002G015082P03AtanH4) = N3.frac (-557302965197721840967531612769428777967044295) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-557302965197721840967531612769428777967044295 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (561288965555176060012308522612614072561798353039 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G015082P03AtanDown ^ 2)) * q11EdgeS002G015082P03AtanH4)) = N3.frac (561288965555176060012308522612614072561798353039) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (561288965555176060012308522612614072561798353039 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (561288965555176060012308522612614072561798353039 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G015082P03AtanDown ^ 2)) * q11EdgeS002G015082P03AtanH4)) = q11EdgeS002G015082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G015082P03AtanDown ^ 2) 3 2 q11EdgeS002G015082P03AtanH4 q11EdgeS002G015082P03AtanH3 q11EdgeS002G015082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c5bbadc7fc411930 : q11EdgeS002G015082P03AtanH2 = N3.frac (297036214113346525711203053153259917502782453851766180794908583502629453) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G015082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P03AtanH2_exact : hsum (-q11EdgeS002G015082P03AtanDown ^ 2) 2 4 = q11EdgeS002G015082P03AtanH2 := by
  have hBridge1 : q11EdgeS002G015082P03AtanDown = N3.frac (25989841643) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25989841643 : Int) * (25989841643 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (675471868628216939449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G015082P03AtanDown * q11EdgeS002G015082P03AtanDown) = N3.frac (675471868628216939449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P03AtanDown ^ 2) = (q11EdgeS002G015082P03AtanDown * q11EdgeS002G015082P03AtanDown) := pow_two q11EdgeS002G015082P03AtanDown
  have hBridge8 : (q11EdgeS002G015082P03AtanDown ^ 2) = N3.frac (675471868628216939449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082P03AtanDown ^ 2)) = N3.frac (-675471868628216939449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (675471868628216939449) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082P03AtanH2 = N3.frac (297036214113346525711203053153259917502782453851766180794908583502629453) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_c5bbadc7fc411930
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G015082P03AtanH3 = N3.frac (561288965555176060012308522612614072561798353039) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_aadafe2731506c44
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-675471868628216939449 : Int) * (561288965555176060012308522612614072561798353039 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-379134906403953666412962026322749481301240701072737375113649388135511 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G015082P03AtanDown ^ 2)) * q11EdgeS002G015082P03AtanH3) = N3.frac (-379134906403953666412962026322749481301240701072737375113649388135511) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-379134906403953666412962026322749481301240701072737375113649388135511 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (297036214113346525711203053153259917502782453851766180794908583502629453 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G015082P03AtanDown ^ 2)) * q11EdgeS002G015082P03AtanH3)) = N3.frac (297036214113346525711203053153259917502782453851766180794908583502629453) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (297036214113346525711203053153259917502782453851766180794908583502629453 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (297036214113346525711203053153259917502782453851766180794908583502629453 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G015082P03AtanDown ^ 2)) * q11EdgeS002G015082P03AtanH3)) = q11EdgeS002G015082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G015082P03AtanDown ^ 2) 2 3 q11EdgeS002G015082P03AtanH3 q11EdgeS002G015082P03AtanH2 q11EdgeS002G015082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7e58338ed8870d74 : q11EdgeS002G015082P03AtanH1 = N3.frac (37443785236063909551451615553399103279362280141534821394414698246659070247806972398861598517083) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G015082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P03AtanH1_exact : hsum (-q11EdgeS002G015082P03AtanDown ^ 2) 1 5 = q11EdgeS002G015082P03AtanH1 := by
  have hBridge1 : q11EdgeS002G015082P03AtanDown = N3.frac (25989841643) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25989841643 : Int) * (25989841643 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (675471868628216939449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G015082P03AtanDown * q11EdgeS002G015082P03AtanDown) = N3.frac (675471868628216939449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P03AtanDown ^ 2) = (q11EdgeS002G015082P03AtanDown * q11EdgeS002G015082P03AtanDown) := pow_two q11EdgeS002G015082P03AtanDown
  have hBridge8 : (q11EdgeS002G015082P03AtanDown ^ 2) = N3.frac (675471868628216939449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082P03AtanDown ^ 2)) = N3.frac (-675471868628216939449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (675471868628216939449) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082P03AtanH1 = N3.frac (37443785236063909551451615553399103279362280141534821394414698246659070247806972398861598517083) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_7e58338ed8870d74
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G015082P03AtanH2 = N3.frac (297036214113346525711203053153259917502782453851766180794908583502629453) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_c5bbadc7fc411930
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-675471868628216939449 : Int) * (297036214113346525711203053153259917502782453851766180794908583502629453 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-200639606597393322789260768406205136868855773411680517341177257409896171819489931407584991397 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G015082P03AtanDown ^ 2)) * q11EdgeS002G015082P03AtanH2) = N3.frac (-200639606597393322789260768406205136868855773411680517341177257409896171819489931407584991397) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-200639606597393322789260768406205136868855773411680517341177257409896171819489931407584991397 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37443785236063909551451615553399103279362280141534821394414698246659070247806972398861598517083 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G015082P03AtanDown ^ 2)) * q11EdgeS002G015082P03AtanH2)) = N3.frac (37443785236063909551451615553399103279362280141534821394414698246659070247806972398861598517083) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37443785236063909551451615553399103279362280141534821394414698246659070247806972398861598517083 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37443785236063909551451615553399103279362280141534821394414698246659070247806972398861598517083 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G015082P03AtanDown ^ 2)) * q11EdgeS002G015082P03AtanH2)) = q11EdgeS002G015082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G015082P03AtanDown ^ 2) 1 4 q11EdgeS002G015082P03AtanH2 q11EdgeS002G015082P03AtanH1 q11EdgeS002G015082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d3affde5234283b1 : q11EdgeS002G015082P03AtanH0 = N3.frac (8507704743324761674294691835580100526302782319453249432958211473323776945965218246884305360595178808429003694947712573) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G015082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P03AtanH0_exact : hsum (-q11EdgeS002G015082P03AtanDown ^ 2) 0 6 = q11EdgeS002G015082P03AtanH0 := by
  have hBridge1 : q11EdgeS002G015082P03AtanDown = N3.frac (25989841643) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25989841643 : Int) * (25989841643 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (675471868628216939449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G015082P03AtanDown * q11EdgeS002G015082P03AtanDown) = N3.frac (675471868628216939449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P03AtanDown ^ 2) = (q11EdgeS002G015082P03AtanDown * q11EdgeS002G015082P03AtanDown) := pow_two q11EdgeS002G015082P03AtanDown
  have hBridge8 : (q11EdgeS002G015082P03AtanDown ^ 2) = N3.frac (675471868628216939449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082P03AtanDown ^ 2)) = N3.frac (-675471868628216939449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (675471868628216939449) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082P03AtanH0 = N3.frac (8507704743324761674294691835580100526302782319453249432958211473323776945965218246884305360595178808429003694947712573) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_d3affde5234283b1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G015082P03AtanH1 = N3.frac (37443785236063909551451615553399103279362280141534821394414698246659070247806972398861598517083) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_7e58338ed8870d74
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-675471868628216939449 : Int) * (37443785236063909551451615553399103279362280141534821394414698246659070247806972398861598517083 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-25292223581917730114487786107250838359798716306923861069340817033187175174646426150096675228335735033181679203107267 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G015082P03AtanDown ^ 2)) * q11EdgeS002G015082P03AtanH1) = N3.frac (-25292223581917730114487786107250838359798716306923861069340817033187175174646426150096675228335735033181679203107267) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-25292223581917730114487786107250838359798716306923861069340817033187175174646426150096675228335735033181679203107267 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8507704743324761674294691835580100526302782319453249432958211473323776945965218246884305360595178808429003694947712573 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G015082P03AtanDown ^ 2)) * q11EdgeS002G015082P03AtanH1)) = N3.frac (8507704743324761674294691835580100526302782319453249432958211473323776945965218246884305360595178808429003694947712573) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8507704743324761674294691835580100526302782319453249432958211473323776945965218246884305360595178808429003694947712573 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8507704743324761674294691835580100526302782319453249432958211473323776945965218246884305360595178808429003694947712573 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G015082P03AtanDown ^ 2)) * q11EdgeS002G015082P03AtanH1)) = q11EdgeS002G015082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G015082P03AtanDown ^ 2) 0 5 q11EdgeS002G015082P03AtanH1 q11EdgeS002G015082P03AtanH0 q11EdgeS002G015082P03AtanH1_exact hBridge33
theorem q11EdgeS002G015082P03AtanP0_exact : (q11EdgeS002G015082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G015082P03AtanP0 := by
  have hBridge1 : q11EdgeS002G015082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G015082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2d3e9d9de38e539c : q11EdgeS002G015082P03AtanP1 = N3.frac (675471868628216939449) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G015082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P03AtanP1_exact : (q11EdgeS002G015082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G015082P03AtanP1 := by
  have hBridge1 : q11EdgeS002G015082P03AtanP1 = N3.frac (675471868628216939449) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_2d3e9d9de38e539c
  have hBridge2 : q11EdgeS002G015082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G015082P03AtanDown = N3.frac (25989841643) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25989841643 : Int) * (25989841643 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (675471868628216939449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G015082P03AtanDown * q11EdgeS002G015082P03AtanDown) = N3.frac (675471868628216939449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P03AtanDown ^ 2) = (q11EdgeS002G015082P03AtanDown * q11EdgeS002G015082P03AtanDown) := pow_two q11EdgeS002G015082P03AtanDown
  have hBridge10 : (q11EdgeS002G015082P03AtanDown ^ 2) = N3.frac (675471868628216939449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (675471868628216939449 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (675471868628216939449 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082P03AtanP0 * (q11EdgeS002G015082P03AtanDown ^ 2)) = N3.frac (675471868628216939449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (675471868628216939449 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (675471868628216939449 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G015082P03AtanP0 * (q11EdgeS002G015082P03AtanDown ^ 2)) = q11EdgeS002G015082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P03AtanDown ^ 2) 0 q11EdgeS002G015082P03AtanP0 q11EdgeS002G015082P03AtanP1 q11EdgeS002G015082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_78422fe52427def8 : q11EdgeS002G015082P03AtanP2 = N3.frac (456262245308095163592374364474668532423601) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G015082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P03AtanP2_exact : (q11EdgeS002G015082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G015082P03AtanP2 := by
  have hBridge1 : q11EdgeS002G015082P03AtanP2 = N3.frac (456262245308095163592374364474668532423601) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_78422fe52427def8
  have hBridge2 : q11EdgeS002G015082P03AtanP1 = N3.frac (675471868628216939449) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_2d3e9d9de38e539c
  have hBridge3 : q11EdgeS002G015082P03AtanDown = N3.frac (25989841643) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25989841643 : Int) * (25989841643 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (675471868628216939449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G015082P03AtanDown * q11EdgeS002G015082P03AtanDown) = N3.frac (675471868628216939449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P03AtanDown ^ 2) = (q11EdgeS002G015082P03AtanDown * q11EdgeS002G015082P03AtanDown) := pow_two q11EdgeS002G015082P03AtanDown
  have hBridge10 : (q11EdgeS002G015082P03AtanDown ^ 2) = N3.frac (675471868628216939449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (675471868628216939449 : Int) * (675471868628216939449 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (456262245308095163592374364474668532423601 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082P03AtanP1 * (q11EdgeS002G015082P03AtanDown ^ 2)) = N3.frac (456262245308095163592374364474668532423601) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (456262245308095163592374364474668532423601 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (456262245308095163592374364474668532423601 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G015082P03AtanP1 * (q11EdgeS002G015082P03AtanDown ^ 2)) = q11EdgeS002G015082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P03AtanDown ^ 2) 1 q11EdgeS002G015082P03AtanP1 q11EdgeS002G015082P03AtanP2 q11EdgeS002G015082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a3c69d29b80abcf1 : q11EdgeS002G015082P03AtanP3 = N3.frac (308192311422764947007087106263057587722311032884571042635535849) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G015082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P03AtanP3_exact : (q11EdgeS002G015082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G015082P03AtanP3 := by
  have hBridge1 : q11EdgeS002G015082P03AtanP3 = N3.frac (308192311422764947007087106263057587722311032884571042635535849) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_a3c69d29b80abcf1
  have hBridge2 : q11EdgeS002G015082P03AtanP2 = N3.frac (456262245308095163592374364474668532423601) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_78422fe52427def8
  have hBridge3 : q11EdgeS002G015082P03AtanDown = N3.frac (25989841643) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25989841643 : Int) * (25989841643 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (675471868628216939449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G015082P03AtanDown * q11EdgeS002G015082P03AtanDown) = N3.frac (675471868628216939449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P03AtanDown ^ 2) = (q11EdgeS002G015082P03AtanDown * q11EdgeS002G015082P03AtanDown) := pow_two q11EdgeS002G015082P03AtanDown
  have hBridge10 : (q11EdgeS002G015082P03AtanDown ^ 2) = N3.frac (675471868628216939449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (456262245308095163592374364474668532423601 : Int) * (675471868628216939449 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (308192311422764947007087106263057587722311032884571042635535849 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082P03AtanP2 * (q11EdgeS002G015082P03AtanDown ^ 2)) = N3.frac (308192311422764947007087106263057587722311032884571042635535849) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (308192311422764947007087106263057587722311032884571042635535849 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (308192311422764947007087106263057587722311032884571042635535849 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G015082P03AtanP2 * (q11EdgeS002G015082P03AtanDown ^ 2)) = q11EdgeS002G015082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P03AtanDown ^ 2) 2 q11EdgeS002G015082P03AtanP2 q11EdgeS002G015082P03AtanP3 q11EdgeS002G015082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_127223729e1cf1d9 : q11EdgeS002G015082P03AtanP4 = N3.frac (208175236493584407123520614660332942579491175911297706519724257602703153826901807201) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G015082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P03AtanP4_exact : (q11EdgeS002G015082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G015082P03AtanP4 := by
  have hBridge1 : q11EdgeS002G015082P03AtanP4 = N3.frac (208175236493584407123520614660332942579491175911297706519724257602703153826901807201) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_127223729e1cf1d9
  have hBridge2 : q11EdgeS002G015082P03AtanP3 = N3.frac (308192311422764947007087106263057587722311032884571042635535849) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_a3c69d29b80abcf1
  have hBridge3 : q11EdgeS002G015082P03AtanDown = N3.frac (25989841643) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25989841643 : Int) * (25989841643 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (675471868628216939449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G015082P03AtanDown * q11EdgeS002G015082P03AtanDown) = N3.frac (675471868628216939449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P03AtanDown ^ 2) = (q11EdgeS002G015082P03AtanDown * q11EdgeS002G015082P03AtanDown) := pow_two q11EdgeS002G015082P03AtanDown
  have hBridge10 : (q11EdgeS002G015082P03AtanDown ^ 2) = N3.frac (675471868628216939449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (308192311422764947007087106263057587722311032884571042635535849 : Int) * (675471868628216939449 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (208175236493584407123520614660332942579491175911297706519724257602703153826901807201 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082P03AtanP3 * (q11EdgeS002G015082P03AtanDown ^ 2)) = N3.frac (208175236493584407123520614660332942579491175911297706519724257602703153826901807201) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (208175236493584407123520614660332942579491175911297706519724257602703153826901807201 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (208175236493584407123520614660332942579491175911297706519724257602703153826901807201 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G015082P03AtanP3 * (q11EdgeS002G015082P03AtanDown ^ 2)) = q11EdgeS002G015082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P03AtanDown ^ 2) 3 q11EdgeS002G015082P03AtanP3 q11EdgeS002G015082P03AtanP4 q11EdgeS002G015082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_07edc1321b74b5ee : q11EdgeS002G015082P03AtanP5 = N3.frac (140616515996442439434468346888010592469879284972961066053691441819525287627522557449031426709659289172249) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G015082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P03AtanP5_exact : (q11EdgeS002G015082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G015082P03AtanP5 := by
  have hBridge1 : q11EdgeS002G015082P03AtanP5 = N3.frac (140616515996442439434468346888010592469879284972961066053691441819525287627522557449031426709659289172249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_07edc1321b74b5ee
  have hBridge2 : q11EdgeS002G015082P03AtanP4 = N3.frac (208175236493584407123520614660332942579491175911297706519724257602703153826901807201) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_127223729e1cf1d9
  have hBridge3 : q11EdgeS002G015082P03AtanDown = N3.frac (25989841643) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25989841643 : Int) * (25989841643 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (675471868628216939449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G015082P03AtanDown * q11EdgeS002G015082P03AtanDown) = N3.frac (675471868628216939449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P03AtanDown ^ 2) = (q11EdgeS002G015082P03AtanDown * q11EdgeS002G015082P03AtanDown) := pow_two q11EdgeS002G015082P03AtanDown
  have hBridge10 : (q11EdgeS002G015082P03AtanDown ^ 2) = N3.frac (675471868628216939449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (208175236493584407123520614660332942579491175911297706519724257602703153826901807201 : Int) * (675471868628216939449 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (140616515996442439434468346888010592469879284972961066053691441819525287627522557449031426709659289172249 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082P03AtanP4 * (q11EdgeS002G015082P03AtanDown ^ 2)) = N3.frac (140616515996442439434468346888010592469879284972961066053691441819525287627522557449031426709659289172249) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (140616515996442439434468346888010592469879284972961066053691441819525287627522557449031426709659289172249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (140616515996442439434468346888010592469879284972961066053691441819525287627522557449031426709659289172249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G015082P03AtanP4 * (q11EdgeS002G015082P03AtanDown ^ 2)) = q11EdgeS002G015082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P03AtanDown ^ 2) 4 q11EdgeS002G015082P03AtanP4 q11EdgeS002G015082P03AtanP5 q11EdgeS002G015082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_21704727936421d3 : q11EdgeS002G015082P03AtanP6 = N3.frac (94982500820106533234543617732933752979868572308911110902756444136734430795466174095658219929118453397691316760475131364150801) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G015082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P03AtanP6_exact : (q11EdgeS002G015082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G015082P03AtanP6 := by
  have hBridge1 : q11EdgeS002G015082P03AtanP6 = N3.frac (94982500820106533234543617732933752979868572308911110902756444136734430795466174095658219929118453397691316760475131364150801) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_21704727936421d3
  have hBridge2 : q11EdgeS002G015082P03AtanP5 = N3.frac (140616515996442439434468346888010592469879284972961066053691441819525287627522557449031426709659289172249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_07edc1321b74b5ee
  have hBridge3 : q11EdgeS002G015082P03AtanDown = N3.frac (25989841643) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25989841643 : Int) * (25989841643 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (675471868628216939449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G015082P03AtanDown * q11EdgeS002G015082P03AtanDown) = N3.frac (675471868628216939449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P03AtanDown ^ 2) = (q11EdgeS002G015082P03AtanDown * q11EdgeS002G015082P03AtanDown) := pow_two q11EdgeS002G015082P03AtanDown
  have hBridge10 : (q11EdgeS002G015082P03AtanDown ^ 2) = N3.frac (675471868628216939449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (140616515996442439434468346888010592469879284972961066053691441819525287627522557449031426709659289172249 : Int) * (675471868628216939449 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (94982500820106533234543617732933752979868572308911110902756444136734430795466174095658219929118453397691316760475131364150801 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082P03AtanP5 * (q11EdgeS002G015082P03AtanDown ^ 2)) = N3.frac (94982500820106533234543617732933752979868572308911110902756444136734430795466174095658219929118453397691316760475131364150801) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (94982500820106533234543617732933752979868572308911110902756444136734430795466174095658219929118453397691316760475131364150801 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (94982500820106533234543617732933752979868572308911110902756444136734430795466174095658219929118453397691316760475131364150801 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G015082P03AtanP5 * (q11EdgeS002G015082P03AtanDown ^ 2)) = q11EdgeS002G015082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P03AtanDown ^ 2) 5 q11EdgeS002G015082P03AtanP5 q11EdgeS002G015082P03AtanP6 q11EdgeS002G015082P03AtanP5_exact hBridge19
def q11EdgeS002G015082P03AtanSeries : QI := ⟨((217189620055087315406739661662459463993293943231352315737952834688336173122032081692966586196249091724139869923352456310837118617318626386755386143206157 : Rat) / (45045 * 2 ^ 494)), ((217189620057199811488712313712040346263629742798446633636330629563885847733180271804492891766570368315699341384384845222412489496309020359162656692573427 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS002G015082P03AtanShifted : QI := ⟨((217189620055087315406739661662459463993293943231352315737952834688336173122032081692966586196249091724139869923352456310837118617318626386755386143206157 : Rat) / (45045 * 2 ^ 494)), ((217189620057199811488712313712040346263629742798446633636330629563885847733180271804492891766570368315699341384384845222412489496309020359162656692573427 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS002G015082P03AtanPositive : QI := ⟨((64883707195801788975135117233122409107810862243240678616211611918997012760318362453758273841124287230569723371081918731292454250703318015064188150006964836548223852313 : Rat) / (859165191650390625 * 2 ^ 494)), ((64883707195842081640492557684159275122403274900311444220157514527884932079687219141756191758732251665337503281661294550896592443144785935375614155300409326280738447591 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS002G015082P03AtanValue : QI := ⟨((405864400073 : Rat) / 274877906944), ((811728800147 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_d36fdf7276e4f954 : q11EdgeS002G015082P03AtanSeries.lo = N3.frac (217189620055087315406739661662459463993293943231352315737952834688336173122032081692966586196249091724139869923352456310837118617318626386755386143206157) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G015082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8021aa09062c3a97 : q11EdgeS002G015082P03AtanSeries.hi = N3.frac (217189620057199811488712313712040346263629742798446633636330629563885847733180271804492891766570368315699341384384845222412489496309020359162656692573427) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G015082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P03AtanSeries_exact : atser q11EdgeS002G015082P03AtanRatio = q11EdgeS002G015082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G015082P03AtanRatio q11EdgeS002G015082P03AtanDown q11EdgeS002G015082P03AtanUp q11EdgeS002G015082P03AtanH0 q11EdgeS002G015082P03AtanP6 q11EdgeS002G015082P03AtanSeries
    q11EdgeS002G015082P03AtanDown_exact q11EdgeS002G015082P03AtanUp_exact q11EdgeS002G015082P03AtanH0_exact q11EdgeS002G015082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082P03AtanDown = N3.frac (25989841643) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G015082P03AtanUp = N3.frac (103959366573) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G015082P03AtanH0 = N3.frac (8507704743324761674294691835580100526302782319453249432958211473323776945965218246884305360595178808429003694947712573) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_d3affde5234283b1
  have hBridge7 : q11EdgeS002G015082P03AtanP6 = N3.frac (94982500820106533234543617732933752979868572308911110902756444136734430795466174095658219929118453397691316760475131364150801) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_21704727936421d3
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (25989841643 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25989841643 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G015082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (25989841643 : Int) * (8507704743324761674294691835580100526302782319453249432958211473323776945965218246884305360595178808429003694947712573 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (221113899024410517235634584522211805720630268752890191104363461228190681692290190022457174463924709460339239639952928937350077439 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G015082P03AtanDown * q11EdgeS002G015082P03AtanH0) = N3.frac (221113899024410517235634584522211805720630268752890191104363461228190681692290190022457174463924709460339239639952928937350077439) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (25989841643 : Int) * (94982500820106533234543617732933752979868572308911110902756444136734430795466174095658219929118453397691316760475131364150801 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (2468580155170686429155505202255274905756463561261094650125850755311503695519908387109225869809055288395072624400900425593901885161606043 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G015082P03AtanDown * q11EdgeS002G015082P03AtanP6) = N3.frac (2468580155170686429155505202255274905756463561261094650125850755311503695519908387109225869809055288395072624400900425593901885161606043) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2468580155170686429155505202255274905756463561261094650125850755311503695519908387109225869809055288395072624400900425593901885161606043 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (2468580155170686429155505202255274905756463561261094650125850755311503695519908387109225869809055288395072624400900425593901885161606043 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G015082P03AtanDown * q11EdgeS002G015082P03AtanP6) / (13 : Rat)) = N3.frac (2468580155170686429155505202255274905756463561261094650125850755311503695519908387109225869809055288395072624400900425593901885161606043) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((221113899024410517235634584522211805720630268752890191104363461228190681692290190022457174463924709460339239639952928937350077439 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (2468580155170686429155505202255274905756463561261094650125850755311503695519908387109225869809055288395072624400900425593901885161606043 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (217189620055087315406739661662459463993293943231352315737952834688336173122032081692966586196249091724139869923352456310837118617318626386755386143206157 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G015082P03AtanDown * q11EdgeS002G015082P03AtanH0) - ((q11EdgeS002G015082P03AtanDown * q11EdgeS002G015082P03AtanP6) / (13 : Rat))) = N3.frac (217189620055087315406739661662459463993293943231352315737952834688336173122032081692966586196249091724139869923352456310837118617318626386755386143206157) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((221113899024410517235634584522211805720630268752890191104363461228190681692290190022457174463924709460339239639952928937350077439 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (2468580155170686429155505202255274905756463561261094650125850755311503695519908387109225869809055288395072624400900425593901885161606043 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (217189620055104422667214994519413511644345572286449208030432374074261545267766390413576539161371758659417646676501034164124216857267992126819556073084147 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G015082P03AtanDown * q11EdgeS002G015082P03AtanH0) + ((q11EdgeS002G015082P03AtanDown * q11EdgeS002G015082P03AtanP6) / (13 : Rat))) = N3.frac (217189620055104422667214994519413511644345572286449208030432374074261545267766390413576539161371758659417646676501034164124216857267992126819556073084147) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((103959366573 : Int) * 274877906944 - (25989841643 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS002G015082P03AtanUp - q11EdgeS002G015082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((217189620055104422667214994519413511644345572286449208030432374074261545267766390413576539161371758659417646676501034164124216857267992126819556073084147 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (217189620057199811488712313712040346263629742798446633636330629563885847733180271804492891766570368315699341384384845222412489496309020359162656692573427 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G015082P03AtanDown * q11EdgeS002G015082P03AtanH0) + ((q11EdgeS002G015082P03AtanDown * q11EdgeS002G015082P03AtanP6) / (13 : Rat))) + (q11EdgeS002G015082P03AtanUp - q11EdgeS002G015082P03AtanDown)) = N3.frac (217189620057199811488712313712040346263629742798446633636330629563885847733180271804492891766570368315699341384384845222412489496309020359162656692573427) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G015082P03AtanSeries.lo = N3.frac (217189620055087315406739661662459463993293943231352315737952834688336173122032081692966586196249091724139869923352456310837118617318626386755386143206157) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d36fdf7276e4f954
  have hBridge52 : q11EdgeS002G015082P03AtanSeries.hi = N3.frac (217189620057199811488712313712040346263629742798446633636330629563885847733180271804492891766570368315699341384384845222412489496309020359162656692573427) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8021aa09062c3a97
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (217189620055087315406739661662459463993293943231352315737952834688336173122032081692966586196249091724139869923352456310837118617318626386755386143206157 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (217189620055087315406739661662459463993293943231352315737952834688336173122032081692966586196249091724139869923352456310837118617318626386755386143206157 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G015082P03AtanDown * q11EdgeS002G015082P03AtanH0) - ((q11EdgeS002G015082P03AtanDown * q11EdgeS002G015082P03AtanP6) / (13 : Rat))) = q11EdgeS002G015082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (217189620057199811488712313712040346263629742798446633636330629563885847733180271804492891766570368315699341384384845222412489496309020359162656692573427 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (217189620057199811488712313712040346263629742798446633636330629563885847733180271804492891766570368315699341384384845222412489496309020359162656692573427 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G015082P03AtanDown * q11EdgeS002G015082P03AtanH0) + ((q11EdgeS002G015082P03AtanDown * q11EdgeS002G015082P03AtanP6) / (13 : Rat))) + (q11EdgeS002G015082P03AtanUp - q11EdgeS002G015082P03AtanDown)) = q11EdgeS002G015082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_4dc6ec4c468f24c9 : q11EdgeS002G015082P03AtanShifted.lo = N3.frac (217189620055087315406739661662459463993293943231352315737952834688336173122032081692966586196249091724139869923352456310837118617318626386755386143206157) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G015082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1e9358dc69fc9caf : q11EdgeS002G015082P03AtanShifted.hi = N3.frac (217189620057199811488712313712040346263629742798446633636330629563885847733180271804492891766570368315699341384384845222412489496309020359162656692573427) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G015082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P03AtanShifted_exact : atanS q11EdgeS002G015082P03AtanReduced = q11EdgeS002G015082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G015082P03AtanReduced q11EdgeS002G015082P03AtanRatio q11EdgeS002G015082P03AtanIndex q11EdgeS002G015082P03AtanSeries q11EdgeS002G015082P03AtanShifted
    q11EdgeS002G015082P03AtanIndex_exact q11EdgeS002G015082P03AtanRatio_exact q11EdgeS002G015082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082P03AtanSeries.lo = N3.frac (217189620055087315406739661662459463993293943231352315737952834688336173122032081692966586196249091724139869923352456310837118617318626386755386143206157) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d36fdf7276e4f954
  have hBridge5 : q11EdgeS002G015082P03AtanSeries.hi = N3.frac (217189620057199811488712313712040346263629742798446633636330629563885847733180271804492891766570368315699341384384845222412489496309020359162656692573427) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8021aa09062c3a97
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (217189620055087315406739661662459463993293943231352315737952834688336173122032081692966586196249091724139869923352456310837118617318626386755386143206157 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (217189620055087315406739661662459463993293943231352315737952834688336173122032081692966586196249091724139869923352456310837118617318626386755386143206157 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G015082P03AtanSeries.lo) = N3.frac (217189620055087315406739661662459463993293943231352315737952834688336173122032081692966586196249091724139869923352456310837118617318626386755386143206157) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (217189620057199811488712313712040346263629742798446633636330629563885847733180271804492891766570368315699341384384845222412489496309020359162656692573427 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (217189620057199811488712313712040346263629742798446633636330629563885847733180271804492891766570368315699341384384845222412489496309020359162656692573427 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G015082P03AtanSeries.hi) = N3.frac (217189620057199811488712313712040346263629742798446633636330629563885847733180271804492891766570368315699341384384845222412489496309020359162656692573427) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G015082P03AtanShifted.lo = N3.frac (217189620055087315406739661662459463993293943231352315737952834688336173122032081692966586196249091724139869923352456310837118617318626386755386143206157) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4dc6ec4c468f24c9
  have hBridge17 : q11EdgeS002G015082P03AtanShifted.hi = N3.frac (217189620057199811488712313712040346263629742798446633636330629563885847733180271804492891766570368315699341384384845222412489496309020359162656692573427) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1e9358dc69fc9caf
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (217189620055087315406739661662459463993293943231352315737952834688336173122032081692966586196249091724139869923352456310837118617318626386755386143206157 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (217189620055087315406739661662459463993293943231352315737952834688336173122032081692966586196249091724139869923352456310837118617318626386755386143206157 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G015082P03AtanSeries.lo) = q11EdgeS002G015082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (217189620057199811488712313712040346263629742798446633636330629563885847733180271804492891766570368315699341384384845222412489496309020359162656692573427 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (217189620057199811488712313712040346263629742798446633636330629563885847733180271804492891766570368315699341384384845222412489496309020359162656692573427 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G015082P03AtanSeries.hi) = q11EdgeS002G015082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G015082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_8199777b3c07af32 : q11EdgeS002G015082P03AtanPositive.lo = N3.frac (64883707195801788975135117233122409107810862243240678616211611918997012760318362453758273841124287230569723371081918731292454250703318015064188150006964836548223852313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G015082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a59cb9bb16b7fc6a : q11EdgeS002G015082P03AtanPositive.hi = N3.frac (64883707195842081640492557684159275122403274900311444220157514527884932079687219141756191758732251665337503281661294550896592443144785935375614155300409326280738447591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G015082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P03AtanPositive_exact : atanP q11EdgeS002G015082P03AtanMagnitude = q11EdgeS002G015082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G015082P03AtanMagnitude q11EdgeS002G015082P03AtanReduced q11EdgeS002G015082P03AtanShifted q11EdgeS002G015082P03AtanPositive
    q11EdgeS002G015082P03AtanReduced_exact q11EdgeS002G015082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082P03AtanMagnitude = N3.frac (2221532460932834055951) (210046989612500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (210046989612500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 210046989612499999999 rfl
  have hInt7 : (1 : Int) * 210046989612500000000 < (2221532460932834055951 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2011485471320334055950 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G015082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G015082P03AtanShifted.lo = N3.frac (217189620055087315406739661662459463993293943231352315737952834688336173122032081692966586196249091724139869923352456310837118617318626386755386143206157) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4dc6ec4c468f24c9
  have hBridge24 : q11EdgeS002G015082P03AtanShifted.hi = N3.frac (217189620057199811488712313712040346263629742798446633636330629563885847733180271804492891766570368315699341384384845222412489496309020359162656692573427) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1e9358dc69fc9caf
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (217189620057199811488712313712040346263629742798446633636330629563885847733180271804492891766570368315699341384384845222412489496309020359162656692573427 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (64883707195801788975135117233122409107810862243240678616211611918997012760318362453758273841124287230569723371081918731292454250703318015064188150006964836548223852313 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G015082P03AtanShifted.hi) = N3.frac (64883707195801788975135117233122409107810862243240678616211611918997012760318362453758273841124287230569723371081918731292454250703318015064188150006964836548223852313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (217189620055087315406739661662459463993293943231352315737952834688336173122032081692966586196249091724139869923352456310837118617318626386755386143206157 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (64883707195842081640492557684159275122403274900311444220157514527884932079687219141756191758732251665337503281661294550896592443144785935375614155300409326280738447591 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G015082P03AtanShifted.lo) = N3.frac (64883707195842081640492557684159275122403274900311444220157514527884932079687219141756191758732251665337503281661294550896592443144785935375614155300409326280738447591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G015082P03AtanPositive.lo = N3.frac (64883707195801788975135117233122409107810862243240678616211611918997012760318362453758273841124287230569723371081918731292454250703318015064188150006964836548223852313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8199777b3c07af32
  have hBridge46 : q11EdgeS002G015082P03AtanPositive.hi = N3.frac (64883707195842081640492557684159275122403274900311444220157514527884932079687219141756191758732251665337503281661294550896592443144785935375614155300409326280738447591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a59cb9bb16b7fc6a
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (64883707195801788975135117233122409107810862243240678616211611918997012760318362453758273841124287230569723371081918731292454250703318015064188150006964836548223852313 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (64883707195801788975135117233122409107810862243240678616211611918997012760318362453758273841124287230569723371081918731292454250703318015064188150006964836548223852313 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G015082P03AtanShifted.hi) = q11EdgeS002G015082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (64883707195842081640492557684159275122403274900311444220157514527884932079687219141756191758732251665337503281661294550896592443144785935375614155300409326280738447591 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (64883707195842081640492557684159275122403274900311444220157514527884932079687219141756191758732251665337503281661294550896592443144785935375614155300409326280738447591 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G015082P03AtanShifted.lo) = q11EdgeS002G015082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G015082P03AtanValue_exact : atanI q11EdgeS002G015082P03AtanArgument = q11EdgeS002G015082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G015082P03AtanArgument q11EdgeS002G015082P03AtanMagnitude q11EdgeS002G015082P03AtanPositive q11EdgeS002G015082P03AtanValue
    q11EdgeS002G015082P03AtanMagnitude_exact q11EdgeS002G015082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082P03AtanArgument = N3.frac (2221532460932834055951) (210046989612500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (210046989612500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 210046989612499999999 rfl
  have hInt7 : (0 : Int) * 210046989612500000000 ≤ (2221532460932834055951 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2221532460932834055951 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G015082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G015082P03AtanPositive.lo = N3.frac (64883707195801788975135117233122409107810862243240678616211611918997012760318362453758273841124287230569723371081918731292454250703318015064188150006964836548223852313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8199777b3c07af32
  have hBridge10 : q11EdgeS002G015082P03AtanPositive.hi = N3.frac (64883707195842081640492557684159275122403274900311444220157514527884932079687219141756191758732251665337503281661294550896592443144785935375614155300409326280738447591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a59cb9bb16b7fc6a
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1623457600292 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (64883707195801788975135117233122409107810862243240678616211611918997012760318362453758273841124287230569723371081918731292454250703318015064188150006964836548223852313 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11179393998089429186495673060652525447616402325237112944960431731033119466076942780606632712440715591132958651501127030724203473685808628952423935131384978296052645888 rfl
  have hInt13 : (64883707195801788975135117233122409107810862243240678616211611918997012760318362453758273841124287230569723371081918731292454250703318015064188150006964836548223852313 : Int) * 1099511627776 < ((1623457600292 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 32764094579718030208061841694357842128147848717370270020805419908443402401153164206368113666463970609146542633612548384377500921462172874679401370468615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS002G015082P03AtanPositive.lo) = N3.frac (1623457600292) 1099511627776 := root129_rdn_cert (1623457600292 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1623457600294 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (64883707195842081640492557684159275122403274900311444220157514527884932079687219141756191758732251665337503281661294550896592443144785935375614155300409326280738447591 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11538159494874964984470336995759567626834916499740836123115836072566219579501727881601114226973487429694688033387567532591231743039287057292942077226226466087675887615 rfl
  have hInt17 : (64883707195842081640492557684159275122403274900311444220157514527884932079687219141756191758732251665337503281661294550896592443144785935375614155300409326280738447591 : Int) * 1099511627776 ≤ (1623457600294 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 32405329082932494410087177759250799948929334542866546842650015566910302287728379105373632151931198770584813251726107882510472652108694446338883228373773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS002G015082P03AtanPositive.hi) = N3.frac (1623457600294) 1099511627776 := root129_rup_cert (1623457600294 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G015082P03AtanValue.lo = N3.frac (405864400073) (274877906944) := rfl
  have hBridge20 : q11EdgeS002G015082P03AtanValue.hi = N3.frac (811728800147) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1623457600292 : Int) * 274877906944 = (405864400073 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G015082P03AtanPositive.lo) = q11EdgeS002G015082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1623457600294 : Int) * 549755813888 = (811728800147 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G015082P03AtanPositive.hi) = q11EdgeS002G015082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G015082P03 : EV := ⟨⟨((-278189661485 : Rat) / 549755813888), ((-556379322963 : Rat) / 1099511627776)⟩, ⟨((1262533418421 : Rat) / 2199023255552), ((1262533418427 : Rat) / 2199023255552)⟩, ⟨((405864400073 : Rat) / 274877906944), ((811728800147 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G015082P03AtU_exact : edge q11EdgeS002G015082P03U q11EdgeS002G015082Y = q11EdgeS002G015082P03 := by
  refine q11Edge082_exact q11EdgeS002G015082P03U q11EdgeS002G015082Y q11EdgeS002G015082P03LogArgument q11EdgeS002G015082P03AtanArgument q11EdgeS002G015082P03LogValue q11EdgeS002G015082P03AtanValue q11EdgeS002G015082P03
    q11EdgeS002G015082P03LogArgument_exact q11EdgeS002G015082P03AtanArgument_exact q11EdgeS002G015082P03LogValue_exact q11EdgeS002G015082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082P03U = N3.frac (2221532460932834055951) (1256730571552071651250) := rfl
  have hBridge5 : q11EdgeS002G015082Y = N3.frac (168037591690000000) (1005384457241657321) := rfl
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
  have hInt17 : 0 < (1256730571552071651250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1256730571552071651249 rfl
  have hInt18 : (0 : Int) * 1256730571552071651250 ≤ (2221532460932834055951 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2221532460932834055951 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G015082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1005384457241657321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1005384457241657320 rfl
  have hInt22 : (0 : Int) * 1005384457241657321 ≤ (168037591690000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 168037591690000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G015082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G015082P03LogValue.lo = N3.frac (1262533418421) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G015082P03LogValue.hi = N3.frac (1262533418427) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1262533418421 : Int) * (2199023255552 : Int) = (1262533418421 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P03LogValue.lo) = N3.frac (1262533418421) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1262533418427 : Int) * (2199023255552 : Int) = (1262533418427 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P03LogValue.hi) = N3.frac (1262533418427) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G015082P03AtanValue.lo = N3.frac (405864400073) (274877906944) := rfl
  have hBridge37 : q11EdgeS002G015082P03AtanValue.hi = N3.frac (811728800147) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1262533418421 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-936489837131 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P03LogValue.lo) - (1 : Rat)) = N3.frac (-936489837131) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1256730571552071651250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2763579752806162280021743370240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2221532460932834055951 : Int) * (-936489837131 : Int) * (2763579752806162280021743370240000 : Int) = (-2080442572520219385387802131316581 : Int) * 1256730571552071651250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G015082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P03LogValue.lo) - (1 : Rat))) = N3.frac (-2080442572520219385387802131316581) (2763579752806162280021743370240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1005384457241657321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2159046681879814281266987008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (168037591690000000 : Int) * (405864400073 : Int) * (2159046681879814281266987008 : Int) = (532816221413856095260703125 : Int) * 1005384457241657321 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS002G015082Y * q11EdgeS002G015082P03AtanValue.lo) = N3.frac (532816221413856095260703125) (2159046681879814281266987008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2763579752806162280021743370240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2159046681879814281266987008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2763579752806162280021743370240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2080442572520219385387802131316581 : Int) * 2159046681879814281266987008 + (532816221413856095260703125 : Int) * 2763579752806162280021743370240000) * (2763579752806162280021743370240000 : Int) = (-1398437809110483583454102131316581 : Int) * 2763579752806162280021743370240000 * 2159046681879814281266987008 := rfl
  have hBridge57 : ((q11EdgeS002G015082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G015082Y * q11EdgeS002G015082P03AtanValue.lo)) = N3.frac (-1398437809110483583454102131316581) (2763579752806162280021743370240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1262533418427 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-936489837125 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P03LogValue.hi) - (1 : Rat)) = N3.frac (-936489837125) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1256730571552071651250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (22108638022449298240173946961920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2221532460932834055951 : Int) * (-936489837125 : Int) * (22108638022449298240173946961920 : Int) = (-16643540580055121524977641015847 : Int) * 1256730571552071651250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G015082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P03LogValue.hi) - (1 : Rat))) = N3.frac (-16643540580055121524977641015847) (22108638022449298240173946961920) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1005384457241657321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4318093363759628562533974016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (168037591690000000 : Int) * (811728800147 : Int) * (4318093363759628562533974016 : Int) = (1065632442829024984206484375 : Int) * 1005384457241657321 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G015082Y * q11EdgeS002G015082P03AtanValue.hi) = N3.frac (1065632442829024984206484375) (4318093363759628562533974016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (22108638022449298240173946961920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4318093363759628562533974016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (22108638022449298240173946961920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-16643540580055121524977641015847 : Int) * 4318093363759628562533974016 + (1065632442829024984206484375 : Int) * 22108638022449298240173946961920) * (22108638022449298240173946961920 : Int) = (-11187502472770513605840441015847 : Int) * 22108638022449298240173946961920 * 4318093363759628562533974016 := rfl
  have hBridge77 : ((q11EdgeS002G015082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G015082Y * q11EdgeS002G015082P03AtanValue.hi)) = N3.frac (-11187502472770513605840441015847) (22108638022449298240173946961920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2763579752806162280021743370240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-556379322970 : Int) * 2763579752806162280021743370240000 ≤ (-1398437809110483583454102131316581 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1321559532303758224772365123846144 rfl
  have hInt80 : (-1398437809110483583454102131316581 : Int) * 1099511627776 < ((-556379322970 : Int)+1) * 2763579752806162280021743370240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1442020220502404055249378246393855 rfl
  have hBridge81 : (rdn ((q11EdgeS002G015082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G015082Y * q11EdgeS002G015082P03AtanValue.lo))) = N3.frac (-556379322970) 1099511627776 := root129_rdn_cert (-556379322970 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (22108638022449298240173946961920 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-556379322963 : Int)-1) * 22108638022449298240173946961920 < (-11187502472770513605840441015847 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2555856631718714401044308164607 rfl
  have hInt84 : (-11187502472770513605840441015847 : Int) * 1099511627776 ≤ (-556379322963 : Int) * 22108638022449298240173946961920 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19552781390730583839129638797312 rfl
  have hBridge85 : (rup ((q11EdgeS002G015082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G015082Y * q11EdgeS002G015082P03AtanValue.hi))) = N3.frac (-556379322963) 1099511627776 := root129_rup_cert (-556379322963 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G015082P03.g.lo = N3.frac (-278189661485) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-556379322970 : Int) * 549755813888 = (-278189661485 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G015082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G015082Y * q11EdgeS002G015082P03AtanValue.lo))) = q11EdgeS002G015082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G015082P03.g.hi = N3.frac (-556379322963) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-556379322963 : Int) * 1099511627776 = (-556379322963 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G015082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G015082Y * q11EdgeS002G015082P03AtanValue.hi))) = q11EdgeS002G015082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G015082P03.l.lo = N3.frac (1262533418421) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1262533418421 : Int) * 2199023255552 = (1262533418421 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P03LogValue.lo) = q11EdgeS002G015082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G015082P03.l.hi = N3.frac (1262533418427) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1262533418427 : Int) * 2199023255552 = (1262533418427 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P03LogValue.hi) = q11EdgeS002G015082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G015082P03.a.lo = N3.frac (405864400073) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (405864400073 : Int) * 274877906944 = (405864400073 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS002G015082P03AtanValue.lo = q11EdgeS002G015082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G015082P03.a.hi = N3.frac (811728800147) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (811728800147 : Int) * 549755813888 = (811728800147 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G015082P03AtanValue.hi = q11EdgeS002G015082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G015082P03_exact : edge (q11EdgeS002G015082X - pinnedEdge 3) q11EdgeS002G015082Y = q11EdgeS002G015082P03 := by
  rw [q11EdgeS002G015082P03U_exact]
  exact q11EdgeS002G015082P03AtU_exact

end Li2Lean.P0.Q11Data
end
