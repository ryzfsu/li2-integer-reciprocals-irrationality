/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G011.Coordinates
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
def q11EdgeS000G011082P03U : Rat := ((556668652150114258911 : Rat) / 312524313531844351250)
def q11EdgeS000G011082P03LogArgument : Rat := ((309919832846732709077379069172398742905921 : Rat) / 97671446548550550277532296456533376562500)
def q11EdgeS000G011082P03AtanArgument : Rat := ((185556217383371419637 : Rat) / 2104084918750000000)
theorem q11EdgeS000G011082P03U_exact : q11EdgeS000G011082X - pinnedEdge 3 = q11EdgeS000G011082P03U := by
  have hBridge1 : q11EdgeS000G011082X = N3.frac (3007985392430067913769) (1250097254127377405000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (312524313531844351250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007985392430067913769 : Int) * 32 - (20 : Int) * 1250097254127377405000) * (312524313531844351250 : Int) = (556668652150114258911 : Int) * 1250097254127377405000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G011082X - pinnedEdge 3) = N3.frac (556668652150114258911) (312524313531844351250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G011082P03U = N3.frac (556668652150114258911) (312524313531844351250) := rfl
  have hInt9 : (312524313531844351250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (312524313531844351250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (556668652150114258911 : Int) * 312524313531844351250 = (556668652150114258911 : Int) * 312524313531844351250 := rfl
  have hBridge12 : (q11EdgeS000G011082X - pinnedEdge 3) = q11EdgeS000G011082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G011082P03LogArgument_exact : q11EdgeS000G011082P03U ^ 2 + q11EdgeS000G011082Y ^ 2 = q11EdgeS000G011082P03LogArgument := by
  have hBridge1 : q11EdgeS000G011082P03U = N3.frac (556668652150114258911) (312524313531844351250) := rfl
  have hInt2 : (312524313531844351250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (312524313531844351250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (97671446548550550277532296456533376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (556668652150114258911 : Int) * (556668652150114258911 : Int) * (97671446548550550277532296456533376562500 : Int) = (309879988286624908330465006672398742905921 : Int) * 312524313531844351250 * 312524313531844351250 := rfl
  have hBridge6 : (q11EdgeS000G011082P03U * q11EdgeS000G011082P03U) = N3.frac (309879988286624908330465006672398742905921) (97671446548550550277532296456533376562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P03U ^ 2) = (q11EdgeS000G011082P03U * q11EdgeS000G011082P03U) := pow_two q11EdgeS000G011082P03U
  have hBridge8 : (q11EdgeS000G011082P03U ^ 2) = N3.frac (309879988286624908330465006672398742905921) (97671446548550550277532296456533376562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082Y = N3.frac (5049803805000000) (250019450825475481) := rfl
  have hInt10 : (250019450825475481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250019450825475481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62509725791072352177620669732181361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5049803805000000 : Int) * (5049803805000000 : Int) * (62509725791072352177620669732181361 : Int) = (25500518468992478025000000000000 : Int) * 250019450825475481 * 250019450825475481 := rfl
  have hBridge14 : (q11EdgeS000G011082Y * q11EdgeS000G011082Y) = N3.frac (25500518468992478025000000000000) (62509725791072352177620669732181361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G011082Y ^ 2) = (q11EdgeS000G011082Y * q11EdgeS000G011082Y) := pow_two q11EdgeS000G011082Y
  have hBridge16 : (q11EdgeS000G011082Y ^ 2) = N3.frac (25500518468992478025000000000000) (62509725791072352177620669732181361) := hBridge15.trans hBridge14
  have hInt17 : (97671446548550550277532296456533376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62509725791072352177620669732181361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (97671446548550550277532296456533376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((309879988286624908330465006672398742905921 : Int) * 62509725791072352177620669732181361 + (25500518468992478025000000000000 : Int) * 97671446548550550277532296456533376562500) * (97671446548550550277532296456533376562500 : Int) = (309919832846732709077379069172398742905921 : Int) * 97671446548550550277532296456533376562500 * 62509725791072352177620669732181361 := rfl
  have hBridge21 : ((q11EdgeS000G011082P03U ^ 2) + (q11EdgeS000G011082Y ^ 2)) = N3.frac (309919832846732709077379069172398742905921) (97671446548550550277532296456533376562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G011082P03LogArgument = N3.frac (309919832846732709077379069172398742905921) (97671446548550550277532296456533376562500) := rfl
  have hInt23 : (97671446548550550277532296456533376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97671446548550550277532296456533376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (309919832846732709077379069172398742905921 : Int) * 97671446548550550277532296456533376562500 = (309919832846732709077379069172398742905921 : Int) * 97671446548550550277532296456533376562500 := rfl
  have hBridge26 : ((q11EdgeS000G011082P03U ^ 2) + (q11EdgeS000G011082Y ^ 2)) = q11EdgeS000G011082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G011082P03AtanArgument_exact : q11EdgeS000G011082P03U / q11EdgeS000G011082Y = q11EdgeS000G011082P03AtanArgument := by
  have hBridge1 : q11EdgeS000G011082P03U = N3.frac (556668652150114258911) (312524313531844351250) := rfl
  have hBridge2 : q11EdgeS000G011082Y = N3.frac (5049803805000000) (250019450825475481) := rfl
  have hInt3 : (312524313531844351250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250019450825475481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2104084918750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5049803805000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (556668652150114258911 : Int) * 250019450825475481 * (2104084918750000000 : Int) = (185556217383371419637 : Int) * 312524313531844351250 * (5049803805000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G011082P03U / q11EdgeS000G011082Y) = N3.frac (185556217383371419637) (2104084918750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G011082P03AtanArgument = N3.frac (185556217383371419637) (2104084918750000000) := rfl
  have hInt10 : (2104084918750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2104084918750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (185556217383371419637 : Int) * 2104084918750000000 = (185556217383371419637 : Int) * 2104084918750000000 := rfl
  have hBridge13 : (q11EdgeS000G011082P03U / q11EdgeS000G011082Y) = q11EdgeS000G011082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G011082P03LogK : Int := 2
def q11EdgeS000G011082P03LogDown : Rat := ((872211050247 : Rat) / 1099511627776)
def q11EdgeS000G011082P03LogUp : Rat := ((109026381281 : Rat) / 137438953472)
def q11EdgeS000G011082P03LogY : Rat := ((-227300577529 : Rat) / 1971722678023)
theorem q11EdgeS000G011082P03LogK_exact : logRed q11EdgeS000G011082P03LogArgument = q11EdgeS000G011082P03LogK := by
  have hBridge1 : q11EdgeS000G011082P03LogArgument = N3.frac (309919832846732709077379069172398742905921) (97671446548550550277532296456533376562500) := rfl
  have hInt2 : (97671446548550550277532296456533376562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-12660974937772806333173225238712007787519 : Int) * 309919832846732709077379069172398742905921 + (40174353662723047970804364754323869646064 : Int) * 97671446548550550277532296456533376562500 = 1 := rfl
  have hBridge4 : q11EdgeS000G011082P03LogArgument.num = (309919832846732709077379069172398742905921 : Int) ∧ q11EdgeS000G011082P03LogArgument.den = (97671446548550550277532296456533376562500 : Nat) := N3.canonical hInt2 (-12660974937772806333173225238712007787519) (40174353662723047970804364754323869646064) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 309919832846732709077379069172398742905921 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (309919832846732709077379069172398742905921 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 309919832846732709077379069172398742905921 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 97671446548550550277532296456533376562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (97671446548550550277532296456533376562500 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 97671446548550550277532296456533376562500 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (97671446548550550277532296456533376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (195342893097101100555064592913066753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (309919832846732709077379069172398742905921 : Int) * 1 * (195342893097101100555064592913066753125000 : Int) = (309919832846732709077379069172398742905921 : Int) * 97671446548550550277532296456533376562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G011082P03LogArgument / pow2z (1 : Int)) = N3.frac (309919832846732709077379069172398742905921) (195342893097101100555064592913066753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (195342893097101100555064592913066753125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195342893097101100555064592913066753124999 rfl
  have hInt41 : (4 : Int) * 195342893097101100555064592913066753125000 < (309919832846732709077379069172398742905921 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 148387926151793725011878835864929216217762 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G011082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (137 : Int) - 136 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G011082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G011082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 309919832846732709077379069172398742905921 : Int) - (Nat.log2 97671446548550550277532296456533376562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G011082P03LogArgument (1) he hBridge42
theorem q11EdgeS000G011082P03LogDown_exact : rdn (q11EdgeS000G011082P03LogArgument / pow2z q11EdgeS000G011082P03LogK) = q11EdgeS000G011082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G011082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G011082P03LogK]
  have hBridge8 : pow2z q11EdgeS000G011082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082P03LogArgument = N3.frac (309919832846732709077379069172398742905921) (97671446548550550277532296456533376562500) := rfl
  have hInt10 : (97671446548550550277532296456533376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (390685786194202201110129185826133506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (309919832846732709077379069172398742905921 : Int) * 1 * (390685786194202201110129185826133506250000 : Int) = (309919832846732709077379069172398742905921 : Int) * 97671446548550550277532296456533376562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082P03LogArgument / pow2z q11EdgeS000G011082P03LogK) = N3.frac (309919832846732709077379069172398742905921) (390685786194202201110129185826133506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (390685786194202201110129185826133506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (872211050247 : Int) * 390685786194202201110129185826133506250000 ≤ (309919832846732709077379069172398742905921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 356917948306425006276911157476292594711696 rfl
  have hInt18 : (309919832846732709077379069172398742905921 : Int) * 1099511627776 < ((872211050247 : Int)+1) * 390685786194202201110129185826133506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33767837887777194833218028349840911538303 rfl
  have hBridge19 : (rdn (q11EdgeS000G011082P03LogArgument / pow2z q11EdgeS000G011082P03LogK)) = N3.frac (872211050247) 1099511627776 := root129_rdn_cert (872211050247 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G011082P03LogDown = N3.frac (872211050247) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (872211050247 : Int) * 1099511627776 = (872211050247 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G011082P03LogArgument / pow2z q11EdgeS000G011082P03LogK)) = q11EdgeS000G011082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G011082P03LogUp_exact : rup (q11EdgeS000G011082P03LogArgument / pow2z q11EdgeS000G011082P03LogK) = q11EdgeS000G011082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G011082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G011082P03LogK]
  have hBridge8 : pow2z q11EdgeS000G011082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082P03LogArgument = N3.frac (309919832846732709077379069172398742905921) (97671446548550550277532296456533376562500) := rfl
  have hInt10 : (97671446548550550277532296456533376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (390685786194202201110129185826133506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (309919832846732709077379069172398742905921 : Int) * 1 * (390685786194202201110129185826133506250000 : Int) = (309919832846732709077379069172398742905921 : Int) * 97671446548550550277532296456533376562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082P03LogArgument / pow2z q11EdgeS000G011082P03LogK) = N3.frac (309919832846732709077379069172398742905921) (390685786194202201110129185826133506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (390685786194202201110129185826133506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((872211050248 : Int)-1) * 390685786194202201110129185826133506250000 < (309919832846732709077379069172398742905921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 356917948306425006276911157476292594711695 rfl
  have hInt18 : (309919832846732709077379069172398742905921 : Int) * 1099511627776 ≤ (872211050248 : Int) * 390685786194202201110129185826133506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33767837887777194833218028349840911538304 rfl
  have hBridge19 : (rup (q11EdgeS000G011082P03LogArgument / pow2z q11EdgeS000G011082P03LogK)) = N3.frac (872211050248) 1099511627776 := root129_rup_cert (872211050248 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G011082P03LogUp = N3.frac (109026381281) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (872211050248 : Int) * 137438953472 = (109026381281 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G011082P03LogArgument / pow2z q11EdgeS000G011082P03LogK)) = q11EdgeS000G011082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G011082P03LogY_exact : logCoordinate q11EdgeS000G011082P03LogDown = q11EdgeS000G011082P03LogY := by
  have hBridge1 : q11EdgeS000G011082P03LogDown = N3.frac (872211050247) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((872211050247 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-227300577529 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G011082P03LogDown - (1 : Rat)) = N3.frac (-227300577529) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((872211050247 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1971722678023 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G011082P03LogDown + (1 : Rat)) = N3.frac (1971722678023) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1971722678023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1971722678023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-227300577529 : Int) * 1099511627776 * (1971722678023 : Int) = (-227300577529 : Int) * 1099511627776 * (1971722678023 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G011082P03LogDown - (1 : Rat)) / (q11EdgeS000G011082P03LogDown + (1 : Rat))) = N3.frac (-227300577529) (1971722678023) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G011082P03LogDown = ((q11EdgeS000G011082P03LogDown - (1 : Rat)) / (q11EdgeS000G011082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G011082P03LogDown = N3.frac (-227300577529) (1971722678023) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G011082P03LogY = N3.frac (-227300577529) (1971722678023) := rfl
  have hInt23 : (1971722678023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1971722678023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-227300577529 : Int) * 1971722678023 = (-227300577529 : Int) * 1971722678023 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G011082P03LogDown = q11EdgeS000G011082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G011082P03LogH0 : Rat := ((441568963243154647386941590690311687325609633974291451738219547962247429613851196095442211262916848626902423344458772784802036 : Rat) / 439605902069977745561574886521691919407732771227359643379504333208376113597287427606375305466964876004874817176389693825056255)
def q11EdgeS000G011082P03LogH1 : Rat := ((37995551706651319824333544664556272633646998617855429631769087752990990256291904250346797556791054341 : Rat) / 113076368227714246897469682870372601937213903815985679479577367040185494556496782490519683450079074095)
def q11EdgeS000G011082P03LogH2 : Rat := ((5872945301717661241803354881547892727232152574089305656257875979764940664736 : Rat) / 29085744734915477020522865618542838116497496623737489451011544288600043145055)
def q11EdgeS000G011082P03LogH3 : Rat := ((215990546838532968500721339054312039937594064012345 : Rat) / 1496299465651425703458880897784214500899242609200259)
def q11EdgeS000G011082P03LogH4 : Rat := ((43229583482237252656786388 : Rat) / 384881341583988901791664371)
def q11EdgeS000G011082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G011082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G011082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G011082P03LogP1 : Rat := ((51665552545016939745841 : Rat) / 3887690319030190927188529)
def q11EdgeS000G011082P03LogP2 : Rat := ((2669329319781906379682694548385679157676797281 : Rat) / 15114136016681067711705867654386005059588309183841)
def q11EdgeS000G011082P03LogP3 : Rat := ((137912374231146409760010010524427632738337599730593846054963019858321 : Rat) / 58759080272556519233379526502106743669691912371186847375780897552727359889)
def q11EdgeS000G011082P03LogP4 : Rat := ((7125319017447335009611702536443213076676443034050758927202623110346131835049998793568992961 : Rat) / 228437107530735852318120571455298185731745260234314503999146196040778776881811681799029663535513281)
def q11EdgeS000G011082P03LogP5 : Rat := ((368133544095933759802503099143182206154724524609097016140503688934339381717870761742148639824371051111057658025201 : Rat) / 888092731454500496083989669740791756379258123691635643190917844865406290095530156780556172660535103040151145810888270353649)
def q11EdgeS000G011082P03LogP6 : Rat := ((19019822966071776276588164375320050695451042657631662171778154096733377988243734839571694104717919177091098757709162537078188598912939041 : Rat) / 3452629514476740710598428712814404392684765141163686126673625871223219315898567532192565596343135324804738163618088437197735462568015235864126092321)
theorem q11EdgeS000G011082P03LogH6_exact : hsum (q11EdgeS000G011082P03LogY ^ 2) 6 0 = q11EdgeS000G011082P03LogH6 := by
  have hBridge1 : q11EdgeS000G011082P03LogY = N3.frac (-227300577529) (1971722678023) := rfl
  have hInt2 : (1971722678023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971722678023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3887690319030190927188529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227300577529 : Int) * (-227300577529 : Int) * (3887690319030190927188529 : Int) = (51665552545016939745841 : Int) * 1971722678023 * 1971722678023 := rfl
  have hBridge6 : (q11EdgeS000G011082P03LogY * q11EdgeS000G011082P03LogY) = N3.frac (51665552545016939745841) (3887690319030190927188529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P03LogY ^ 2) = (q11EdgeS000G011082P03LogY * q11EdgeS000G011082P03LogY) := pow_two q11EdgeS000G011082P03LogY
  have hBridge8 : (q11EdgeS000G011082P03LogY ^ 2) = N3.frac (51665552545016939745841) (3887690319030190927188529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G011082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G011082P03LogH5_exact : hsum (q11EdgeS000G011082P03LogY ^ 2) 5 1 = q11EdgeS000G011082P03LogH5 := by
  have hBridge1 : q11EdgeS000G011082P03LogY = N3.frac (-227300577529) (1971722678023) := rfl
  have hInt2 : (1971722678023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971722678023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3887690319030190927188529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227300577529 : Int) * (-227300577529 : Int) * (3887690319030190927188529 : Int) = (51665552545016939745841 : Int) * 1971722678023 * 1971722678023 := rfl
  have hBridge6 : (q11EdgeS000G011082P03LogY * q11EdgeS000G011082P03LogY) = N3.frac (51665552545016939745841) (3887690319030190927188529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P03LogY ^ 2) = (q11EdgeS000G011082P03LogY * q11EdgeS000G011082P03LogY) := pow_two q11EdgeS000G011082P03LogY
  have hBridge8 : (q11EdgeS000G011082P03LogY ^ 2) = N3.frac (51665552545016939745841) (3887690319030190927188529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G011082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3887690319030190927188529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51665552545016939745841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3887690319030190927188529 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G011082P03LogY ^ 2) * q11EdgeS000G011082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G011082P03LogY ^ 2) * q11EdgeS000G011082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G011082P03LogY ^ 2) * q11EdgeS000G011082P03LogH6)) = q11EdgeS000G011082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G011082P03LogY ^ 2) 5 0 q11EdgeS000G011082P03LogH6 q11EdgeS000G011082P03LogH5 q11EdgeS000G011082P03LogH6_exact hBridge32
theorem q11EdgeS000G011082P03LogH4_exact : hsum (q11EdgeS000G011082P03LogY ^ 2) 4 2 = q11EdgeS000G011082P03LogH4 := by
  have hBridge1 : q11EdgeS000G011082P03LogY = N3.frac (-227300577529) (1971722678023) := rfl
  have hInt2 : (1971722678023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971722678023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3887690319030190927188529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227300577529 : Int) * (-227300577529 : Int) * (3887690319030190927188529 : Int) = (51665552545016939745841 : Int) * 1971722678023 * 1971722678023 := rfl
  have hBridge6 : (q11EdgeS000G011082P03LogY * q11EdgeS000G011082P03LogY) = N3.frac (51665552545016939745841) (3887690319030190927188529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P03LogY ^ 2) = (q11EdgeS000G011082P03LogY * q11EdgeS000G011082P03LogY) := pow_two q11EdgeS000G011082P03LogY
  have hBridge8 : (q11EdgeS000G011082P03LogY ^ 2) = N3.frac (51665552545016939745841) (3887690319030190927188529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082P03LogH4 = N3.frac (43229583482237252656786388) (384881341583988901791664371) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G011082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3887690319030190927188529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42764593509332100199073819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51665552545016939745841 : Int) * (1 : Int) * (42764593509332100199073819 : Int) = (51665552545016939745841 : Int) * 3887690319030190927188529 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G011082P03LogY ^ 2) * q11EdgeS000G011082P03LogH5) = N3.frac (51665552545016939745841) (42764593509332100199073819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42764593509332100199073819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (384881341583988901791664371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42764593509332100199073819 + (51665552545016939745841 : Int) * 9) * (384881341583988901791664371 : Int) = (43229583482237252656786388 : Int) * 9 * 42764593509332100199073819 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G011082P03LogY ^ 2) * q11EdgeS000G011082P03LogH5)) = N3.frac (43229583482237252656786388) (384881341583988901791664371) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (384881341583988901791664371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (384881341583988901791664371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (43229583482237252656786388 : Int) * 384881341583988901791664371 = (43229583482237252656786388 : Int) * 384881341583988901791664371 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G011082P03LogY ^ 2) * q11EdgeS000G011082P03LogH5)) = q11EdgeS000G011082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G011082P03LogY ^ 2) 4 1 q11EdgeS000G011082P03LogH5 q11EdgeS000G011082P03LogH4 q11EdgeS000G011082P03LogH5_exact hBridge32
theorem q11EdgeS000G011082P03LogH3_exact : hsum (q11EdgeS000G011082P03LogY ^ 2) 3 3 = q11EdgeS000G011082P03LogH3 := by
  have hBridge1 : q11EdgeS000G011082P03LogY = N3.frac (-227300577529) (1971722678023) := rfl
  have hInt2 : (1971722678023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971722678023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3887690319030190927188529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227300577529 : Int) * (-227300577529 : Int) * (3887690319030190927188529 : Int) = (51665552545016939745841 : Int) * 1971722678023 * 1971722678023 := rfl
  have hBridge6 : (q11EdgeS000G011082P03LogY * q11EdgeS000G011082P03LogY) = N3.frac (51665552545016939745841) (3887690319030190927188529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P03LogY ^ 2) = (q11EdgeS000G011082P03LogY * q11EdgeS000G011082P03LogY) := pow_two q11EdgeS000G011082P03LogY
  have hBridge8 : (q11EdgeS000G011082P03LogY ^ 2) = N3.frac (51665552545016939745841) (3887690319030190927188529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082P03LogH3 = N3.frac (215990546838532968500721339054312039937594064012345) (1496299465651425703458880897784214500899242609200259) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G011082P03LogH4 = N3.frac (43229583482237252656786388) (384881341583988901791664371) := rfl
  have hInt19 : (3887690319030190927188529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (384881341583988901791664371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1496299465651425703458880897784214500899242609200259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51665552545016939745841 : Int) * (43229583482237252656786388 : Int) * (1496299465651425703458880897784214500899242609200259 : Int) = (2233480316900725149452639370852825523416548412308 : Int) * 3887690319030190927188529 * 384881341583988901791664371 := rfl
  have hBridge23 : ((q11EdgeS000G011082P03LogY ^ 2) * q11EdgeS000G011082P03LogH4) = N3.frac (2233480316900725149452639370852825523416548412308) (1496299465651425703458880897784214500899242609200259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1496299465651425703458880897784214500899242609200259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1496299465651425703458880897784214500899242609200259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1496299465651425703458880897784214500899242609200259 + (2233480316900725149452639370852825523416548412308 : Int) * 7) * (1496299465651425703458880897784214500899242609200259 : Int) = (215990546838532968500721339054312039937594064012345 : Int) * 7 * 1496299465651425703458880897784214500899242609200259 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G011082P03LogY ^ 2) * q11EdgeS000G011082P03LogH4)) = N3.frac (215990546838532968500721339054312039937594064012345) (1496299465651425703458880897784214500899242609200259) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1496299465651425703458880897784214500899242609200259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1496299465651425703458880897784214500899242609200259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (215990546838532968500721339054312039937594064012345 : Int) * 1496299465651425703458880897784214500899242609200259 = (215990546838532968500721339054312039937594064012345 : Int) * 1496299465651425703458880897784214500899242609200259 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G011082P03LogY ^ 2) * q11EdgeS000G011082P03LogH4)) = q11EdgeS000G011082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G011082P03LogY ^ 2) 3 2 q11EdgeS000G011082P03LogH4 q11EdgeS000G011082P03LogH3 q11EdgeS000G011082P03LogH4_exact hBridge32
theorem q11EdgeS000G011082P03LogH2_exact : hsum (q11EdgeS000G011082P03LogY ^ 2) 2 4 = q11EdgeS000G011082P03LogH2 := by
  have hBridge1 : q11EdgeS000G011082P03LogY = N3.frac (-227300577529) (1971722678023) := rfl
  have hInt2 : (1971722678023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971722678023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3887690319030190927188529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227300577529 : Int) * (-227300577529 : Int) * (3887690319030190927188529 : Int) = (51665552545016939745841 : Int) * 1971722678023 * 1971722678023 := rfl
  have hBridge6 : (q11EdgeS000G011082P03LogY * q11EdgeS000G011082P03LogY) = N3.frac (51665552545016939745841) (3887690319030190927188529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P03LogY ^ 2) = (q11EdgeS000G011082P03LogY * q11EdgeS000G011082P03LogY) := pow_two q11EdgeS000G011082P03LogY
  have hBridge8 : (q11EdgeS000G011082P03LogY ^ 2) = N3.frac (51665552545016939745841) (3887690319030190927188529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082P03LogH2 = N3.frac (5872945301717661241803354881547892727232152574089305656257875979764940664736) (29085744734915477020522865618542838116497496623737489451011544288600043145055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G011082P03LogH3 = N3.frac (215990546838532968500721339054312039937594064012345) (1496299465651425703458880897784214500899242609200259) := rfl
  have hInt19 : (3887690319030190927188529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1496299465651425703458880897784214500899242609200259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5817148946983095404104573123708567623299499324747497890202308857720008629011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51665552545016939745841 : Int) * (215990546838532968500721339054312039937594064012345 : Int) * (5817148946983095404104573123708567623299499324747497890202308857720008629011 : Int) = (11159270946913167539756351567865020786530649868361553211113424408986407145 : Int) * 3887690319030190927188529 * 1496299465651425703458880897784214500899242609200259 := rfl
  have hBridge23 : ((q11EdgeS000G011082P03LogY ^ 2) * q11EdgeS000G011082P03LogH3) = N3.frac (11159270946913167539756351567865020786530649868361553211113424408986407145) (5817148946983095404104573123708567623299499324747497890202308857720008629011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5817148946983095404104573123708567623299499324747497890202308857720008629011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (29085744734915477020522865618542838116497496623737489451011544288600043145055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5817148946983095404104573123708567623299499324747497890202308857720008629011 + (11159270946913167539756351567865020786530649868361553211113424408986407145 : Int) * 5) * (29085744734915477020522865618542838116497496623737489451011544288600043145055 : Int) = (5872945301717661241803354881547892727232152574089305656257875979764940664736 : Int) * 5 * 5817148946983095404104573123708567623299499324747497890202308857720008629011 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G011082P03LogY ^ 2) * q11EdgeS000G011082P03LogH3)) = N3.frac (5872945301717661241803354881547892727232152574089305656257875979764940664736) (29085744734915477020522865618542838116497496623737489451011544288600043145055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29085744734915477020522865618542838116497496623737489451011544288600043145055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29085744734915477020522865618542838116497496623737489451011544288600043145055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5872945301717661241803354881547892727232152574089305656257875979764940664736 : Int) * 29085744734915477020522865618542838116497496623737489451011544288600043145055 = (5872945301717661241803354881547892727232152574089305656257875979764940664736 : Int) * 29085744734915477020522865618542838116497496623737489451011544288600043145055 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G011082P03LogY ^ 2) * q11EdgeS000G011082P03LogH3)) = q11EdgeS000G011082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G011082P03LogY ^ 2) 2 3 q11EdgeS000G011082P03LogH3 q11EdgeS000G011082P03LogH2 q11EdgeS000G011082P03LogH3_exact hBridge32
theorem q11EdgeS000G011082P03LogH1_exact : hsum (q11EdgeS000G011082P03LogY ^ 2) 1 5 = q11EdgeS000G011082P03LogH1 := by
  have hBridge1 : q11EdgeS000G011082P03LogY = N3.frac (-227300577529) (1971722678023) := rfl
  have hInt2 : (1971722678023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971722678023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3887690319030190927188529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227300577529 : Int) * (-227300577529 : Int) * (3887690319030190927188529 : Int) = (51665552545016939745841 : Int) * 1971722678023 * 1971722678023 := rfl
  have hBridge6 : (q11EdgeS000G011082P03LogY * q11EdgeS000G011082P03LogY) = N3.frac (51665552545016939745841) (3887690319030190927188529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P03LogY ^ 2) = (q11EdgeS000G011082P03LogY * q11EdgeS000G011082P03LogY) := pow_two q11EdgeS000G011082P03LogY
  have hBridge8 : (q11EdgeS000G011082P03LogY ^ 2) = N3.frac (51665552545016939745841) (3887690319030190927188529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082P03LogH1 = N3.frac (37995551706651319824333544664556272633646998617855429631769087752990990256291904250346797556791054341) (113076368227714246897469682870372601937213903815985679479577367040185494556496782490519683450079074095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G011082P03LogH2 = N3.frac (5872945301717661241803354881547892727232152574089305656257875979764940664736) (29085744734915477020522865618542838116497496623737489451011544288600043145055) := rfl
  have hInt19 : (3887690319030190927188529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29085744734915477020522865618542838116497496623737489451011544288600043145055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (113076368227714246897469682870372601937213903815985679479577367040185494556496782490519683450079074095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51665552545016939745841 : Int) * (5872945301717661241803354881547892727232152574089305656257875979764940664736 : Int) * (113076368227714246897469682870372601937213903815985679479577367040185494556496782490519683450079074095 : Int) = (303428964079904191843650374432071987909030679193536471909965406262492070792976753506903073431362976 : Int) * 3887690319030190927188529 * 29085744734915477020522865618542838116497496623737489451011544288600043145055 := rfl
  have hBridge23 : ((q11EdgeS000G011082P03LogY ^ 2) * q11EdgeS000G011082P03LogH2) = N3.frac (303428964079904191843650374432071987909030679193536471909965406262492070792976753506903073431362976) (113076368227714246897469682870372601937213903815985679479577367040185494556496782490519683450079074095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (113076368227714246897469682870372601937213903815985679479577367040185494556496782490519683450079074095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (113076368227714246897469682870372601937213903815985679479577367040185494556496782490519683450079074095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 113076368227714246897469682870372601937213903815985679479577367040185494556496782490519683450079074095 + (303428964079904191843650374432071987909030679193536471909965406262492070792976753506903073431362976 : Int) * 3) * (113076368227714246897469682870372601937213903815985679479577367040185494556496782490519683450079074095 : Int) = (37995551706651319824333544664556272633646998617855429631769087752990990256291904250346797556791054341 : Int) * 3 * 113076368227714246897469682870372601937213903815985679479577367040185494556496782490519683450079074095 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G011082P03LogY ^ 2) * q11EdgeS000G011082P03LogH2)) = N3.frac (37995551706651319824333544664556272633646998617855429631769087752990990256291904250346797556791054341) (113076368227714246897469682870372601937213903815985679479577367040185494556496782490519683450079074095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (113076368227714246897469682870372601937213903815985679479577367040185494556496782490519683450079074095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (113076368227714246897469682870372601937213903815985679479577367040185494556496782490519683450079074095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (37995551706651319824333544664556272633646998617855429631769087752990990256291904250346797556791054341 : Int) * 113076368227714246897469682870372601937213903815985679479577367040185494556496782490519683450079074095 = (37995551706651319824333544664556272633646998617855429631769087752990990256291904250346797556791054341 : Int) * 113076368227714246897469682870372601937213903815985679479577367040185494556496782490519683450079074095 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G011082P03LogY ^ 2) * q11EdgeS000G011082P03LogH2)) = q11EdgeS000G011082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G011082P03LogY ^ 2) 1 4 q11EdgeS000G011082P03LogH2 q11EdgeS000G011082P03LogH1 q11EdgeS000G011082P03LogH2_exact hBridge32
theorem q11EdgeS000G011082P03LogH0_exact : hsum (q11EdgeS000G011082P03LogY ^ 2) 0 6 = q11EdgeS000G011082P03LogH0 := by
  have hBridge1 : q11EdgeS000G011082P03LogY = N3.frac (-227300577529) (1971722678023) := rfl
  have hInt2 : (1971722678023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971722678023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3887690319030190927188529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227300577529 : Int) * (-227300577529 : Int) * (3887690319030190927188529 : Int) = (51665552545016939745841 : Int) * 1971722678023 * 1971722678023 := rfl
  have hBridge6 : (q11EdgeS000G011082P03LogY * q11EdgeS000G011082P03LogY) = N3.frac (51665552545016939745841) (3887690319030190927188529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P03LogY ^ 2) = (q11EdgeS000G011082P03LogY * q11EdgeS000G011082P03LogY) := pow_two q11EdgeS000G011082P03LogY
  have hBridge8 : (q11EdgeS000G011082P03LogY ^ 2) = N3.frac (51665552545016939745841) (3887690319030190927188529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082P03LogH0 = N3.frac (441568963243154647386941590690311687325609633974291451738219547962247429613851196095442211262916848626902423344458772784802036) (439605902069977745561574886521691919407732771227359643379504333208376113597287427606375305466964876004874817176389693825056255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G011082P03LogH1 = N3.frac (37995551706651319824333544664556272633646998617855429631769087752990990256291904250346797556791054341) (113076368227714246897469682870372601937213903815985679479577367040185494556496782490519683450079074095) := rfl
  have hInt19 : (3887690319030190927188529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (113076368227714246897469682870372601937213903815985679479577367040185494556496782490519683450079074095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (439605902069977745561574886521691919407732771227359643379504333208376113597287427606375305466964876004874817176389693825056255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51665552545016939745841 : Int) * (37995551706651319824333544664556272633646998617855429631769087752990990256291904250346797556791054341 : Int) * (439605902069977745561574886521691919407732771227359643379504333208376113597287427606375305466964876004874817176389693825056255 : Int) = (1963061173176901825366704168619767917876862746931808358715214753871316016563768489066905795951972622027606168069078959745781 : Int) * 3887690319030190927188529 * 113076368227714246897469682870372601937213903815985679479577367040185494556496782490519683450079074095 := rfl
  have hBridge23 : ((q11EdgeS000G011082P03LogY ^ 2) * q11EdgeS000G011082P03LogH1) = N3.frac (1963061173176901825366704168619767917876862746931808358715214753871316016563768489066905795951972622027606168069078959745781) (439605902069977745561574886521691919407732771227359643379504333208376113597287427606375305466964876004874817176389693825056255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (439605902069977745561574886521691919407732771227359643379504333208376113597287427606375305466964876004874817176389693825056255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (439605902069977745561574886521691919407732771227359643379504333208376113597287427606375305466964876004874817176389693825056255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 439605902069977745561574886521691919407732771227359643379504333208376113597287427606375305466964876004874817176389693825056255 + (1963061173176901825366704168619767917876862746931808358715214753871316016563768489066905795951972622027606168069078959745781 : Int) * 1) * (439605902069977745561574886521691919407732771227359643379504333208376113597287427606375305466964876004874817176389693825056255 : Int) = (441568963243154647386941590690311687325609633974291451738219547962247429613851196095442211262916848626902423344458772784802036 : Int) * 1 * 439605902069977745561574886521691919407732771227359643379504333208376113597287427606375305466964876004874817176389693825056255 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G011082P03LogY ^ 2) * q11EdgeS000G011082P03LogH1)) = N3.frac (441568963243154647386941590690311687325609633974291451738219547962247429613851196095442211262916848626902423344458772784802036) (439605902069977745561574886521691919407732771227359643379504333208376113597287427606375305466964876004874817176389693825056255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (439605902069977745561574886521691919407732771227359643379504333208376113597287427606375305466964876004874817176389693825056255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (439605902069977745561574886521691919407732771227359643379504333208376113597287427606375305466964876004874817176389693825056255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (441568963243154647386941590690311687325609633974291451738219547962247429613851196095442211262916848626902423344458772784802036 : Int) * 439605902069977745561574886521691919407732771227359643379504333208376113597287427606375305466964876004874817176389693825056255 = (441568963243154647386941590690311687325609633974291451738219547962247429613851196095442211262916848626902423344458772784802036 : Int) * 439605902069977745561574886521691919407732771227359643379504333208376113597287427606375305466964876004874817176389693825056255 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G011082P03LogY ^ 2) * q11EdgeS000G011082P03LogH1)) = q11EdgeS000G011082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G011082P03LogY ^ 2) 0 5 q11EdgeS000G011082P03LogH1 q11EdgeS000G011082P03LogH0 q11EdgeS000G011082P03LogH1_exact hBridge32
theorem q11EdgeS000G011082P03LogP0_exact : (q11EdgeS000G011082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G011082P03LogP0 := by
  have hBridge1 : q11EdgeS000G011082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G011082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G011082P03LogP1_exact : (q11EdgeS000G011082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G011082P03LogP1 := by
  have hBridge1 : q11EdgeS000G011082P03LogP1 = N3.frac (51665552545016939745841) (3887690319030190927188529) := rfl
  have hBridge2 : q11EdgeS000G011082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G011082P03LogY = N3.frac (-227300577529) (1971722678023) := rfl
  have hInt4 : (1971722678023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971722678023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3887690319030190927188529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227300577529 : Int) * (-227300577529 : Int) * (3887690319030190927188529 : Int) = (51665552545016939745841 : Int) * 1971722678023 * 1971722678023 := rfl
  have hBridge8 : (q11EdgeS000G011082P03LogY * q11EdgeS000G011082P03LogY) = N3.frac (51665552545016939745841) (3887690319030190927188529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P03LogY ^ 2) = (q11EdgeS000G011082P03LogY * q11EdgeS000G011082P03LogY) := pow_two q11EdgeS000G011082P03LogY
  have hBridge10 : (q11EdgeS000G011082P03LogY ^ 2) = N3.frac (51665552545016939745841) (3887690319030190927188529) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3887690319030190927188529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3887690319030190927188529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (51665552545016939745841 : Int) * (3887690319030190927188529 : Int) = (51665552545016939745841 : Int) * 1 * 3887690319030190927188529 := rfl
  have hBridge15 : (q11EdgeS000G011082P03LogP0 * (q11EdgeS000G011082P03LogY ^ 2)) = N3.frac (51665552545016939745841) (3887690319030190927188529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3887690319030190927188529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3887690319030190927188529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (51665552545016939745841 : Int) * 3887690319030190927188529 = (51665552545016939745841 : Int) * 3887690319030190927188529 := rfl
  have hBridge19 : (q11EdgeS000G011082P03LogP0 * (q11EdgeS000G011082P03LogY ^ 2)) = q11EdgeS000G011082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P03LogY ^ 2) 0 q11EdgeS000G011082P03LogP0 q11EdgeS000G011082P03LogP1 q11EdgeS000G011082P03LogP0_exact hBridge19
theorem q11EdgeS000G011082P03LogP2_exact : (q11EdgeS000G011082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G011082P03LogP2 := by
  have hBridge1 : q11EdgeS000G011082P03LogP2 = N3.frac (2669329319781906379682694548385679157676797281) (15114136016681067711705867654386005059588309183841) := rfl
  have hBridge2 : q11EdgeS000G011082P03LogP1 = N3.frac (51665552545016939745841) (3887690319030190927188529) := rfl
  have hBridge3 : q11EdgeS000G011082P03LogY = N3.frac (-227300577529) (1971722678023) := rfl
  have hInt4 : (1971722678023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971722678023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3887690319030190927188529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227300577529 : Int) * (-227300577529 : Int) * (3887690319030190927188529 : Int) = (51665552545016939745841 : Int) * 1971722678023 * 1971722678023 := rfl
  have hBridge8 : (q11EdgeS000G011082P03LogY * q11EdgeS000G011082P03LogY) = N3.frac (51665552545016939745841) (3887690319030190927188529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P03LogY ^ 2) = (q11EdgeS000G011082P03LogY * q11EdgeS000G011082P03LogY) := pow_two q11EdgeS000G011082P03LogY
  have hBridge10 : (q11EdgeS000G011082P03LogY ^ 2) = N3.frac (51665552545016939745841) (3887690319030190927188529) := hBridge9.trans hBridge8
  have hInt11 : (3887690319030190927188529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3887690319030190927188529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15114136016681067711705867654386005059588309183841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (51665552545016939745841 : Int) * (51665552545016939745841 : Int) * (15114136016681067711705867654386005059588309183841 : Int) = (2669329319781906379682694548385679157676797281 : Int) * 3887690319030190927188529 * 3887690319030190927188529 := rfl
  have hBridge15 : (q11EdgeS000G011082P03LogP1 * (q11EdgeS000G011082P03LogY ^ 2)) = N3.frac (2669329319781906379682694548385679157676797281) (15114136016681067711705867654386005059588309183841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15114136016681067711705867654386005059588309183841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15114136016681067711705867654386005059588309183841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2669329319781906379682694548385679157676797281 : Int) * 15114136016681067711705867654386005059588309183841 = (2669329319781906379682694548385679157676797281 : Int) * 15114136016681067711705867654386005059588309183841 := rfl
  have hBridge19 : (q11EdgeS000G011082P03LogP1 * (q11EdgeS000G011082P03LogY ^ 2)) = q11EdgeS000G011082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P03LogY ^ 2) 1 q11EdgeS000G011082P03LogP1 q11EdgeS000G011082P03LogP2 q11EdgeS000G011082P03LogP1_exact hBridge19
theorem q11EdgeS000G011082P03LogP3_exact : (q11EdgeS000G011082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G011082P03LogP3 := by
  have hBridge1 : q11EdgeS000G011082P03LogP3 = N3.frac (137912374231146409760010010524427632738337599730593846054963019858321) (58759080272556519233379526502106743669691912371186847375780897552727359889) := rfl
  have hBridge2 : q11EdgeS000G011082P03LogP2 = N3.frac (2669329319781906379682694548385679157676797281) (15114136016681067711705867654386005059588309183841) := rfl
  have hBridge3 : q11EdgeS000G011082P03LogY = N3.frac (-227300577529) (1971722678023) := rfl
  have hInt4 : (1971722678023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971722678023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3887690319030190927188529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227300577529 : Int) * (-227300577529 : Int) * (3887690319030190927188529 : Int) = (51665552545016939745841 : Int) * 1971722678023 * 1971722678023 := rfl
  have hBridge8 : (q11EdgeS000G011082P03LogY * q11EdgeS000G011082P03LogY) = N3.frac (51665552545016939745841) (3887690319030190927188529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P03LogY ^ 2) = (q11EdgeS000G011082P03LogY * q11EdgeS000G011082P03LogY) := pow_two q11EdgeS000G011082P03LogY
  have hBridge10 : (q11EdgeS000G011082P03LogY ^ 2) = N3.frac (51665552545016939745841) (3887690319030190927188529) := hBridge9.trans hBridge8
  have hInt11 : (15114136016681067711705867654386005059588309183841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3887690319030190927188529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (58759080272556519233379526502106743669691912371186847375780897552727359889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2669329319781906379682694548385679157676797281 : Int) * (51665552545016939745841 : Int) * (58759080272556519233379526502106743669691912371186847375780897552727359889 : Int) = (137912374231146409760010010524427632738337599730593846054963019858321 : Int) * 15114136016681067711705867654386005059588309183841 * 3887690319030190927188529 := rfl
  have hBridge15 : (q11EdgeS000G011082P03LogP2 * (q11EdgeS000G011082P03LogY ^ 2)) = N3.frac (137912374231146409760010010524427632738337599730593846054963019858321) (58759080272556519233379526502106743669691912371186847375780897552727359889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (58759080272556519233379526502106743669691912371186847375780897552727359889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (58759080272556519233379526502106743669691912371186847375780897552727359889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137912374231146409760010010524427632738337599730593846054963019858321 : Int) * 58759080272556519233379526502106743669691912371186847375780897552727359889 = (137912374231146409760010010524427632738337599730593846054963019858321 : Int) * 58759080272556519233379526502106743669691912371186847375780897552727359889 := rfl
  have hBridge19 : (q11EdgeS000G011082P03LogP2 * (q11EdgeS000G011082P03LogY ^ 2)) = q11EdgeS000G011082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P03LogY ^ 2) 2 q11EdgeS000G011082P03LogP2 q11EdgeS000G011082P03LogP3 q11EdgeS000G011082P03LogP2_exact hBridge19
theorem q11EdgeS000G011082P03LogP4_exact : (q11EdgeS000G011082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G011082P03LogP4 := by
  have hBridge1 : q11EdgeS000G011082P03LogP4 = N3.frac (7125319017447335009611702536443213076676443034050758927202623110346131835049998793568992961) (228437107530735852318120571455298185731745260234314503999146196040778776881811681799029663535513281) := rfl
  have hBridge2 : q11EdgeS000G011082P03LogP3 = N3.frac (137912374231146409760010010524427632738337599730593846054963019858321) (58759080272556519233379526502106743669691912371186847375780897552727359889) := rfl
  have hBridge3 : q11EdgeS000G011082P03LogY = N3.frac (-227300577529) (1971722678023) := rfl
  have hInt4 : (1971722678023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971722678023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3887690319030190927188529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227300577529 : Int) * (-227300577529 : Int) * (3887690319030190927188529 : Int) = (51665552545016939745841 : Int) * 1971722678023 * 1971722678023 := rfl
  have hBridge8 : (q11EdgeS000G011082P03LogY * q11EdgeS000G011082P03LogY) = N3.frac (51665552545016939745841) (3887690319030190927188529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P03LogY ^ 2) = (q11EdgeS000G011082P03LogY * q11EdgeS000G011082P03LogY) := pow_two q11EdgeS000G011082P03LogY
  have hBridge10 : (q11EdgeS000G011082P03LogY ^ 2) = N3.frac (51665552545016939745841) (3887690319030190927188529) := hBridge9.trans hBridge8
  have hInt11 : (58759080272556519233379526502106743669691912371186847375780897552727359889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3887690319030190927188529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (228437107530735852318120571455298185731745260234314503999146196040778776881811681799029663535513281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137912374231146409760010010524427632738337599730593846054963019858321 : Int) * (51665552545016939745841 : Int) * (228437107530735852318120571455298185731745260234314503999146196040778776881811681799029663535513281 : Int) = (7125319017447335009611702536443213076676443034050758927202623110346131835049998793568992961 : Int) * 58759080272556519233379526502106743669691912371186847375780897552727359889 * 3887690319030190927188529 := rfl
  have hBridge15 : (q11EdgeS000G011082P03LogP3 * (q11EdgeS000G011082P03LogY ^ 2)) = N3.frac (7125319017447335009611702536443213076676443034050758927202623110346131835049998793568992961) (228437107530735852318120571455298185731745260234314503999146196040778776881811681799029663535513281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (228437107530735852318120571455298185731745260234314503999146196040778776881811681799029663535513281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (228437107530735852318120571455298185731745260234314503999146196040778776881811681799029663535513281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7125319017447335009611702536443213076676443034050758927202623110346131835049998793568992961 : Int) * 228437107530735852318120571455298185731745260234314503999146196040778776881811681799029663535513281 = (7125319017447335009611702536443213076676443034050758927202623110346131835049998793568992961 : Int) * 228437107530735852318120571455298185731745260234314503999146196040778776881811681799029663535513281 := rfl
  have hBridge19 : (q11EdgeS000G011082P03LogP3 * (q11EdgeS000G011082P03LogY ^ 2)) = q11EdgeS000G011082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P03LogY ^ 2) 3 q11EdgeS000G011082P03LogP3 q11EdgeS000G011082P03LogP4 q11EdgeS000G011082P03LogP3_exact hBridge19
theorem q11EdgeS000G011082P03LogP5_exact : (q11EdgeS000G011082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G011082P03LogP5 := by
  have hBridge1 : q11EdgeS000G011082P03LogP5 = N3.frac (368133544095933759802503099143182206154724524609097016140503688934339381717870761742148639824371051111057658025201) (888092731454500496083989669740791756379258123691635643190917844865406290095530156780556172660535103040151145810888270353649) := rfl
  have hBridge2 : q11EdgeS000G011082P03LogP4 = N3.frac (7125319017447335009611702536443213076676443034050758927202623110346131835049998793568992961) (228437107530735852318120571455298185731745260234314503999146196040778776881811681799029663535513281) := rfl
  have hBridge3 : q11EdgeS000G011082P03LogY = N3.frac (-227300577529) (1971722678023) := rfl
  have hInt4 : (1971722678023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971722678023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3887690319030190927188529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227300577529 : Int) * (-227300577529 : Int) * (3887690319030190927188529 : Int) = (51665552545016939745841 : Int) * 1971722678023 * 1971722678023 := rfl
  have hBridge8 : (q11EdgeS000G011082P03LogY * q11EdgeS000G011082P03LogY) = N3.frac (51665552545016939745841) (3887690319030190927188529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P03LogY ^ 2) = (q11EdgeS000G011082P03LogY * q11EdgeS000G011082P03LogY) := pow_two q11EdgeS000G011082P03LogY
  have hBridge10 : (q11EdgeS000G011082P03LogY ^ 2) = N3.frac (51665552545016939745841) (3887690319030190927188529) := hBridge9.trans hBridge8
  have hInt11 : (228437107530735852318120571455298185731745260234314503999146196040778776881811681799029663535513281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3887690319030190927188529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (888092731454500496083989669740791756379258123691635643190917844865406290095530156780556172660535103040151145810888270353649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7125319017447335009611702536443213076676443034050758927202623110346131835049998793568992961 : Int) * (51665552545016939745841 : Int) * (888092731454500496083989669740791756379258123691635643190917844865406290095530156780556172660535103040151145810888270353649 : Int) = (368133544095933759802503099143182206154724524609097016140503688934339381717870761742148639824371051111057658025201 : Int) * 228437107530735852318120571455298185731745260234314503999146196040778776881811681799029663535513281 * 3887690319030190927188529 := rfl
  have hBridge15 : (q11EdgeS000G011082P03LogP4 * (q11EdgeS000G011082P03LogY ^ 2)) = N3.frac (368133544095933759802503099143182206154724524609097016140503688934339381717870761742148639824371051111057658025201) (888092731454500496083989669740791756379258123691635643190917844865406290095530156780556172660535103040151145810888270353649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (888092731454500496083989669740791756379258123691635643190917844865406290095530156780556172660535103040151145810888270353649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (888092731454500496083989669740791756379258123691635643190917844865406290095530156780556172660535103040151145810888270353649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (368133544095933759802503099143182206154724524609097016140503688934339381717870761742148639824371051111057658025201 : Int) * 888092731454500496083989669740791756379258123691635643190917844865406290095530156780556172660535103040151145810888270353649 = (368133544095933759802503099143182206154724524609097016140503688934339381717870761742148639824371051111057658025201 : Int) * 888092731454500496083989669740791756379258123691635643190917844865406290095530156780556172660535103040151145810888270353649 := rfl
  have hBridge19 : (q11EdgeS000G011082P03LogP4 * (q11EdgeS000G011082P03LogY ^ 2)) = q11EdgeS000G011082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P03LogY ^ 2) 4 q11EdgeS000G011082P03LogP4 q11EdgeS000G011082P03LogP5 q11EdgeS000G011082P03LogP4_exact hBridge19
theorem q11EdgeS000G011082P03LogP6_exact : (q11EdgeS000G011082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G011082P03LogP6 := by
  have hBridge1 : q11EdgeS000G011082P03LogP6 = N3.frac (19019822966071776276588164375320050695451042657631662171778154096733377988243734839571694104717919177091098757709162537078188598912939041) (3452629514476740710598428712814404392684765141163686126673625871223219315898567532192565596343135324804738163618088437197735462568015235864126092321) := rfl
  have hBridge2 : q11EdgeS000G011082P03LogP5 = N3.frac (368133544095933759802503099143182206154724524609097016140503688934339381717870761742148639824371051111057658025201) (888092731454500496083989669740791756379258123691635643190917844865406290095530156780556172660535103040151145810888270353649) := rfl
  have hBridge3 : q11EdgeS000G011082P03LogY = N3.frac (-227300577529) (1971722678023) := rfl
  have hInt4 : (1971722678023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971722678023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3887690319030190927188529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227300577529 : Int) * (-227300577529 : Int) * (3887690319030190927188529 : Int) = (51665552545016939745841 : Int) * 1971722678023 * 1971722678023 := rfl
  have hBridge8 : (q11EdgeS000G011082P03LogY * q11EdgeS000G011082P03LogY) = N3.frac (51665552545016939745841) (3887690319030190927188529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P03LogY ^ 2) = (q11EdgeS000G011082P03LogY * q11EdgeS000G011082P03LogY) := pow_two q11EdgeS000G011082P03LogY
  have hBridge10 : (q11EdgeS000G011082P03LogY ^ 2) = N3.frac (51665552545016939745841) (3887690319030190927188529) := hBridge9.trans hBridge8
  have hInt11 : (888092731454500496083989669740791756379258123691635643190917844865406290095530156780556172660535103040151145810888270353649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3887690319030190927188529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3452629514476740710598428712814404392684765141163686126673625871223219315898567532192565596343135324804738163618088437197735462568015235864126092321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (368133544095933759802503099143182206154724524609097016140503688934339381717870761742148639824371051111057658025201 : Int) * (51665552545016939745841 : Int) * (3452629514476740710598428712814404392684765141163686126673625871223219315898567532192565596343135324804738163618088437197735462568015235864126092321 : Int) = (19019822966071776276588164375320050695451042657631662171778154096733377988243734839571694104717919177091098757709162537078188598912939041 : Int) * 888092731454500496083989669740791756379258123691635643190917844865406290095530156780556172660535103040151145810888270353649 * 3887690319030190927188529 := rfl
  have hBridge15 : (q11EdgeS000G011082P03LogP5 * (q11EdgeS000G011082P03LogY ^ 2)) = N3.frac (19019822966071776276588164375320050695451042657631662171778154096733377988243734839571694104717919177091098757709162537078188598912939041) (3452629514476740710598428712814404392684765141163686126673625871223219315898567532192565596343135324804738163618088437197735462568015235864126092321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3452629514476740710598428712814404392684765141163686126673625871223219315898567532192565596343135324804738163618088437197735462568015235864126092321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3452629514476740710598428712814404392684765141163686126673625871223219315898567532192565596343135324804738163618088437197735462568015235864126092321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19019822966071776276588164375320050695451042657631662171778154096733377988243734839571694104717919177091098757709162537078188598912939041 : Int) * 3452629514476740710598428712814404392684765141163686126673625871223219315898567532192565596343135324804738163618088437197735462568015235864126092321 = (19019822966071776276588164375320050695451042657631662171778154096733377988243734839571694104717919177091098757709162537078188598912939041 : Int) * 3452629514476740710598428712814404392684765141163686126673625871223219315898567532192565596343135324804738163618088437197735462568015235864126092321 := rfl
  have hBridge19 : (q11EdgeS000G011082P03LogP5 * (q11EdgeS000G011082P03LogY ^ 2)) = q11EdgeS000G011082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P03LogY ^ 2) 5 q11EdgeS000G011082P03LogP5 q11EdgeS000G011082P03LogP6 q11EdgeS000G011082P03LogP5_exact hBridge19
def q11EdgeS000G011082P03LogPositive : QI := ⟨((634805457437 : Rat) / 549755813888), ((1269610914879 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G011082P03LogPositive_exact : logPos q11EdgeS000G011082P03LogArgument q11EdgeS000G011082P03LogK = q11EdgeS000G011082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G011082P03LogArgument q11EdgeS000G011082P03LogK q11EdgeS000G011082P03LogDown q11EdgeS000G011082P03LogUp q11EdgeS000G011082P03LogY q11EdgeS000G011082P03LogH0 q11EdgeS000G011082P03LogP6 q11EdgeS000G011082P03LogPositive
    q11EdgeS000G011082P03LogDown_exact q11EdgeS000G011082P03LogUp_exact q11EdgeS000G011082P03LogY_exact q11EdgeS000G011082P03LogH0_exact q11EdgeS000G011082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082P03LogDown = N3.frac (872211050247) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G011082P03LogUp = N3.frac (109026381281) (137438953472) := rfl
  have hBridge6 : q11EdgeS000G011082P03LogY = N3.frac (-227300577529) (1971722678023) := rfl
  have hBridge7 : q11EdgeS000G011082P03LogH0 = N3.frac (441568963243154647386941590690311687325609633974291451738219547962247429613851196095442211262916848626902423344458772784802036) (439605902069977745561574886521691919407732771227359643379504333208376113597287427606375305466964876004874817176389693825056255) := rfl
  have hBridge8 : q11EdgeS000G011082P03LogP6 = N3.frac (19019822966071776276588164375320050695451042657631662171778154096733377988243734839571694104717919177091098757709162537078188598912939041) (3452629514476740710598428712814404392684765141163686126673625871223219315898567532192565596343135324804738163618088437197735462568015235864126092321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (872211050247 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 872211050246 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G011082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1971722678023 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1971722678022 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-227300577529 : Int) * 1 < (0 : Int) * 1971722678023 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 227300577528 rfl
  have hBridge16 : q11EdgeS000G011082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G011082P03LogY) = N3.frac (227300577529) (1971722678023) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-227300577529) (1971722678023))
  have hInt18 : (1971722678023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (439605902069977745561574886521691919407732771227359643379504333208376113597287427606375305466964876004874817176389693825056255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (866780926504133199626680537298012718815573947739148756651590525983952282397068430908511058003338657874009907725903606275396945567227183865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-227300577529 : Int) * (441568963243154647386941590690311687325609633974291451738219547962247429613851196095442211262916848626902423344458772784802036 : Int) * (866780926504133199626680537298012718815573947739148756651590525983952282397068430908511058003338657874009907725903606275396945567227183865 : Int) = (-100368880364050824206912174296897776314129539274362746518665134174016155840024154330361444424705828153999591472525130755916090416735049044 : Int) * 1971722678023 * 439605902069977745561574886521691919407732771227359643379504333208376113597287427606375305466964876004874817176389693825056255 := rfl
  have hBridge22 : (q11EdgeS000G011082P03LogY * q11EdgeS000G011082P03LogH0) = N3.frac (-100368880364050824206912174296897776314129539274362746518665134174016155840024154330361444424705828153999591472525130755916090416735049044) (866780926504133199626680537298012718815573947739148756651590525983952282397068430908511058003338657874009907725903606275396945567227183865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (866780926504133199626680537298012718815573947739148756651590525983952282397068430908511058003338657874009907725903606275396945567227183865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (866780926504133199626680537298012718815573947739148756651590525983952282397068430908511058003338657874009907725903606275396945567227183865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-100368880364050824206912174296897776314129539274362746518665134174016155840024154330361444424705828153999591472525130755916090416735049044 : Int) * (866780926504133199626680537298012718815573947739148756651590525983952282397068430908511058003338657874009907725903606275396945567227183865 : Int) = (-200737760728101648413824348593795552628259078548725493037330268348032311680048308660722888849411656307999182945050261511832180833470098088 : Int) * 1 * 866780926504133199626680537298012718815573947739148756651590525983952282397068430908511058003338657874009907725903606275396945567227183865 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G011082P03LogY * q11EdgeS000G011082P03LogH0)) = N3.frac (-200737760728101648413824348593795552628259078548725493037330268348032311680048308660722888849411656307999182945050261511832180833470098088) (866780926504133199626680537298012718815573947739148756651590525983952282397068430908511058003338657874009907725903606275396945567227183865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1971722678023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3452629514476740710598428712814404392684765141163686126673625871223219315898567532192565596343135324804738163618088437197735462568015235864126092321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6807627912505329441445721880566274206514100034968060844283133615691822520362985595204243702552782798256290271528368480395569815845723673641880693305712255761383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (227300577529 : Int) * (19019822966071776276588164375320050695451042657631662171778154096733377988243734839571694104717919177091098757709162537078188598912939041 : Int) * (6807627912505329441445721880566274206514100034968060844283133615691822520362985595204243702552782798256290271528368480395569815845723673641880693305712255761383 : Int) = (4323216744687452520135371004196231037289580089224891831001396831053054149058857101450584233003307632587951173872467085692803144762094385610071409689 : Int) * 1971722678023 * 3452629514476740710598428712814404392684765141163686126673625871223219315898567532192565596343135324804738163618088437197735462568015235864126092321 := rfl
  have hBridge32 : ((-q11EdgeS000G011082P03LogY) * q11EdgeS000G011082P03LogP6) = N3.frac (4323216744687452520135371004196231037289580089224891831001396831053054149058857101450584233003307632587951173872467085692803144762094385610071409689) (6807627912505329441445721880566274206514100034968060844283133615691822520362985595204243702552782798256290271528368480395569815845723673641880693305712255761383) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1971722678023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1971722678023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3887690319030190927188529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-227300577529 : Int) * (-227300577529 : Int) * (3887690319030190927188529 : Int) = (51665552545016939745841 : Int) * 1971722678023 * 1971722678023 := rfl
  have hBridge37 : (q11EdgeS000G011082P03LogY * q11EdgeS000G011082P03LogY) = N3.frac (51665552545016939745841) (3887690319030190927188529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G011082P03LogY ^ 2) = (q11EdgeS000G011082P03LogY * q11EdgeS000G011082P03LogY) := pow_two q11EdgeS000G011082P03LogY
  have hBridge39 : (q11EdgeS000G011082P03LogY ^ 2) = N3.frac (51665552545016939745841) (3887690319030190927188529) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3887690319030190927188529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3887690319030190927188529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3887690319030190927188529 - (51665552545016939745841 : Int) * 1) * (3887690319030190927188529 : Int) = (3836024766485173987442688 : Int) * 1 * 3887690319030190927188529 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G011082P03LogY ^ 2)) = N3.frac (3836024766485173987442688) (3887690319030190927188529) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6807627912505329441445721880566274206514100034968060844283133615691822520362985595204243702552782798256290271528368480395569815845723673641880693305712255761383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3887690319030190927188529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6717157780175394572691002599352664116549597659983048328603171169682627684858628041205914695780160351670702894875323813710998289984474276763418410019856136011776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3836024766485173987442688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (4323216744687452520135371004196231037289580089224891831001396831053054149058857101450584233003307632587951173872467085692803144762094385610071409689 : Int) * 3887690319030190927188529 * (6717157780175394572691002599352664116549597659983048328603171169682627684858628041205914695780160351670702894875323813710998289984474276763418410019856136011776 : Int) = (4323216744687452520135371004196231037289580089224891831001396831053054149058857101450584233003307632587951173872467085692803144762094385610071409689 : Int) * 6807627912505329441445721880566274206514100034968060844283133615691822520362985595204243702552782798256290271528368480395569815845723673641880693305712255761383 * (3836024766485173987442688 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G011082P03LogY) * q11EdgeS000G011082P03LogP6) / ((1 : Rat) - (q11EdgeS000G011082P03LogY ^ 2))) = N3.frac (4323216744687452520135371004196231037289580089224891831001396831053054149058857101450584233003307632587951173872467085692803144762094385610071409689) (6717157780175394572691002599352664116549597659983048328603171169682627684858628041205914695780160351670702894875323813710998289984474276763418410019856136011776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (6717157780175394572691002599352664116549597659983048328603171169682627684858628041205914695780160351670702894875323813710998289984474276763418410019856136011776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3358578890087697286345501299676332058274798829991524164301585584841313842429314020602957347890080175835351447437661906855499144992237138381709205009928068005888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (4323216744687452520135371004196231037289580089224891831001396831053054149058857101450584233003307632587951173872467085692803144762094385610071409689 : Int) * (3358578890087697286345501299676332058274798829991524164301585584841313842429314020602957347890080175835351447437661906855499144992237138381709205009928068005888 : Int) = (4323216744687452520135371004196231037289580089224891831001396831053054149058857101450584233003307632587951173872467085692803144762094385610071409689 : Int) * 1 * 6717157780175394572691002599352664116549597659983048328603171169682627684858628041205914695780160351670702894875323813710998289984474276763418410019856136011776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G011082P03LogY) * q11EdgeS000G011082P03LogP6) / ((1 : Rat) - (q11EdgeS000G011082P03LogY ^ 2)))) = N3.frac (4323216744687452520135371004196231037289580089224891831001396831053054149058857101450584233003307632587951173872467085692803144762094385610071409689) (3358578890087697286345501299676332058274798829991524164301585584841313842429314020602957347890080175835351447437661906855499144992237138381709205009928068005888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G011082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G011082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G011082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G011082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((109026381281 : Int) * 1099511627776 - (872211050247 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G011082P03LogUp - q11EdgeS000G011082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (872211050247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (872211050247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (872211050247 : Int) = (1 : Int) * 1099511627776 * (872211050247 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G011082P03LogUp - q11EdgeS000G011082P03LogDown) / q11EdgeS000G011082P03LogDown) = N3.frac (1) (872211050247) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (866780926504133199626680537298012718815573947739148756651590525983952282397068430908511058003338657874009907725903606275396945567227183865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3358578890087697286345501299676332058274798829991524164301585584841313842429314020602957347890080175835351447437661906855499144992237138381709205009928068005888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (554165516864470052247007714446594789615341806948601487109761621498816784000836813399487962401863229012832988827214214631157358923719127832982018826638131220971520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-200737760728101648413824348593795552628259078548725493037330268348032311680048308660722888849411656307999182945050261511832180833470098088 : Int) * 3358578890087697286345501299676332058274798829991524164301585584841313842429314020602957347890080175835351447437661906855499144992237138381709205009928068005888 - (4323216744687452520135371004196231037289580089224891831001396831053054149058857101450584233003307632587951173872467085692803144762094385610071409689 : Int) * 866780926504133199626680537298012718815573947739148756651590525983952282397068430908511058003338657874009907725903606275396945567227183865) * (554165516864470052247007714446594789615341806948601487109761621498816784000836813399487962401863229012832988827214214631157358923719127832982018826638131220971520 : Int) = (-128339170287675473310144115582993379795793531744329660820903698501201615837923884300600499313065202744477209059238950471027761620080728352893559308866203055662109 : Int) * 866780926504133199626680537298012718815573947739148756651590525983952282397068430908511058003338657874009907725903606275396945567227183865 * 3358578890087697286345501299676332058274798829991524164301585584841313842429314020602957347890080175835351447437661906855499144992237138381709205009928068005888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G011082P03LogY * q11EdgeS000G011082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G011082P03LogY) * q11EdgeS000G011082P03LogP6) / ((1 : Rat) - (q11EdgeS000G011082P03LogY ^ 2))))) = N3.frac (-128339170287675473310144115582993379795793531744329660820903698501201615837923884300600499313065202744477209059238950471027761620080728352893559308866203055662109) (554165516864470052247007714446594789615341806948601487109761621498816784000836813399487962401863229012832988827214214631157358923719127832982018826638131220971520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G011082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (554165516864470052247007714446594789615341806948601487109761621498816784000836813399487962401863229012832988827214214631157358923719127832982018826638131220971520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (52849342047163968300534030384692648850950413412914417944885408544427565002521210994671627273737261678012179262849256003490196125385201247499658472694218752000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-128339170287675473310144115582993379795793531744329660820903698501201615837923884300600499313065202744477209059238950471027761620080728352893559308866203055662109 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 554165516864470052247007714446594789615341806948601487109761621498816784000836813399487962401863229012832988827214214631157358923719127832982018826638131220971520) * (52849342047163968300534030384692648850950413412914417944885408544427565002521210994671627273737261678012179262849256003490196125385201247499658472694218752000000000000000000000 : Int) = (61025367819655323803577693552892044049235380696019226422412168403364797103720439169785016935761547336612498045700276238362684254830825856094865955505089042307761977525929597043 : Int) * 554165516864470052247007714446594789615341806948601487109761621498816784000836813399487962401863229012832988827214214631157358923719127832982018826638131220971520 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G011082P03LogY * q11EdgeS000G011082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G011082P03LogY) * q11EdgeS000G011082P03LogP6) / ((1 : Rat) - (q11EdgeS000G011082P03LogY ^ 2))))) + ((q11EdgeS000G011082P03LogK : Rat) * L2.lo)) = N3.frac (61025367819655323803577693552892044049235380696019226422412168403364797103720439169785016935761547336612498045700276238362684254830825856094865955505089042307761977525929597043) (52849342047163968300534030384692648850950413412914417944885408544427565002521210994671627273737261678012179262849256003490196125385201247499658472694218752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (866780926504133199626680537298012718815573947739148756651590525983952282397068430908511058003338657874009907725903606275396945567227183865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3358578890087697286345501299676332058274798829991524164301585584841313842429314020602957347890080175835351447437661906855499144992237138381709205009928068005888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (554165516864470052247007714446594789615341806948601487109761621498816784000836813399487962401863229012832988827214214631157358923719127832982018826638131220971520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-200737760728101648413824348593795552628259078548725493037330268348032311680048308660722888849411656307999182945050261511832180833470098088 : Int) * 3358578890087697286345501299676332058274798829991524164301585584841313842429314020602957347890080175835351447437661906855499144992237138381709205009928068005888 + (4323216744687452520135371004196231037289580089224891831001396831053054149058857101450584233003307632587951173872467085692803144762094385610071409689 : Int) * 866780926504133199626680537298012718815573947739148756651590525983952282397068430908511058003338657874009907725903606275396945567227183865) * (554165516864470052247007714446594789615341806948601487109761621498816784000836813399487962401863229012832988827214214631157358923719127832982018826638131220971520 : Int) = (-128339170286248811784397256251348707364408775502024099391459484196971154883676376431411076469586509947586117540484926583649847481802103315122068161614879490464739 : Int) * 866780926504133199626680537298012718815573947739148756651590525983952282397068430908511058003338657874009907725903606275396945567227183865 * 3358578890087697286345501299676332058274798829991524164301585584841313842429314020602957347890080175835351447437661906855499144992237138381709205009928068005888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G011082P03LogY * q11EdgeS000G011082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G011082P03LogY) * q11EdgeS000G011082P03LogP6) / ((1 : Rat) - (q11EdgeS000G011082P03LogY ^ 2))))) = N3.frac (-128339170286248811784397256251348707364408775502024099391459484196971154883676376431411076469586509947586117540484926583649847481802103315122068161614879490464739) (554165516864470052247007714446594789615341806948601487109761621498816784000836813399487962401863229012832988827214214631157358923719127832982018826638131220971520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (554165516864470052247007714446594789615341806948601487109761621498816784000836813399487962401863229012832988827214214631157358923719127832982018826638131220971520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (872211050247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (554165516864470052247007714446594789615341806948601487109761621498816784000836813399487962401863229012832988827214214631157358923719127832982018826638131220971520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-128339170286248811784397256251348707364408775502024099391459484196971154883676376431411076469586509947586117540484926583649847481802103315122068161614879490464739 : Int) * 872211050247 + (1 : Int) * 554165516864470052247007714446594789615341806948601487109761621498816784000836813399487962401863229012832988827214214631157358923719127832982018826638131220971520) * (554165516864470052247007714446594789615341806948601487109761621498816784000836813399487962401863229012832988827214214631157358923719127832982018826638131220971520 : Int) = (-128339170285613454646113423641006404249019391338507523995447237660660090345993686166029535708494057158307619647043833388204474260084549779014627875901411095108579 : Int) * 554165516864470052247007714446594789615341806948601487109761621498816784000836813399487962401863229012832988827214214631157358923719127832982018826638131220971520 * 872211050247 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G011082P03LogY * q11EdgeS000G011082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G011082P03LogY) * q11EdgeS000G011082P03LogP6) / ((1 : Rat) - (q11EdgeS000G011082P03LogY ^ 2))))) + ((q11EdgeS000G011082P03LogUp - q11EdgeS000G011082P03LogDown) / q11EdgeS000G011082P03LogDown)) = N3.frac (-128339170285613454646113423641006404249019391338507523995447237660660090345993686166029535708494057158307619647043833388204474260084549779014627875901411095108579) (554165516864470052247007714446594789615341806948601487109761621498816784000836813399487962401863229012832988827214214631157358923719127832982018826638131220971520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G011082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (554165516864470052247007714446594789615341806948601487109761621498816784000836813399487962401863229012832988827214214631157358923719127832982018826638131220971520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (52849342047163968300534030384692648850950413412914417944885408544427565002521210994671627273737261678012179262849256003490196125385201247499658472694218752000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-128339170285613454646113423641006404249019391338507523995447237660660090345993686166029535708494057158307619647043833388204474260084549779014627875901411095108579 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 554165516864470052247007714446594789615341806948601487109761621498816784000836813399487962401863229012832988827214214631157358923719127832982018826638131220971520) * (52849342047163968300534030384692648850950413412914417944885408544427565002521210994671627273737261678012179262849256003490196125385201247499658472694218752000000000000000000000 : Int) = (61025367819851973227667032139290732904527525074177350049568153706713217100568518982556680331888563329060214313953492365839276637037800553507475642434050816773274638282353190797 : Int) * 554165516864470052247007714446594789615341806948601487109761621498816784000836813399487962401863229012832988827214214631157358923719127832982018826638131220971520 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G011082P03LogY * q11EdgeS000G011082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G011082P03LogY) * q11EdgeS000G011082P03LogP6) / ((1 : Rat) - (q11EdgeS000G011082P03LogY ^ 2))))) + ((q11EdgeS000G011082P03LogUp - q11EdgeS000G011082P03LogDown) / q11EdgeS000G011082P03LogDown)) + ((q11EdgeS000G011082P03LogK : Rat) * L2.hi)) = N3.frac (61025367819851973227667032139290732904527525074177350049568153706713217100568518982556680331888563329060214313953492365839276637037800553507475642434050816773274638282353190797) (52849342047163968300534030384692648850950413412914417944885408544427565002521210994671627273737261678012179262849256003490196125385201247499658472694218752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (52849342047163968300534030384692648850950413412914417944885408544427565002521210994671627273737261678012179262849256003490196125385201247499658472694218752000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1269610914874 : Int) * 52849342047163968300534030384692648850950413412914417944885408544427565002521210994671627273737261678012179262849256003490196125385201247499658472694218752000000000000000000000 ≤ (61025367819655323803577693552892044049235380696019226422412168403364797103720439169785016935761547336612498045700276238362684254830825856094865955505089042307761977525929597043 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29551231406724231343884032017108479672352593427545798389525541572571569676481764795011306142701804352994730113584302245771557038607298894073423782221786221095580492324686266368 rfl
  have hInt115 : (61025367819655323803577693552892044049235380696019226422412168403364797103720439169785016935761547336612498045700276238362684254830825856094865955505089042307761977525929597043 : Int) * 1099511627776 < ((1269610914874 : Int)+1) * 52849342047163968300534030384692648850950413412914417944885408544427565002521210994671627273737261678012179262849256003490196125385201247499658472694218752000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23298110640439736956649998367584169178597819985368619555359866971855995326039446199660321131035457325017449149264953757718639086777902353426234690472432530904419507675313733631 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G011082P03LogY * q11EdgeS000G011082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G011082P03LogY) * q11EdgeS000G011082P03LogP6) / ((1 : Rat) - (q11EdgeS000G011082P03LogY ^ 2))))) + ((q11EdgeS000G011082P03LogK : Rat) * L2.lo))) = N3.frac (1269610914874) 1099511627776 := root129_rdn_cert (1269610914874 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (52849342047163968300534030384692648850950413412914417944885408544427565002521210994671627273737261678012179262849256003490196125385201247499658472694218752000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1269610914879 : Int)-1) * 52849342047163968300534030384692648850950413412914417944885408544427565002521210994671627273737261678012179262849256003490196125385201247499658472694218752000000000000000000000 < (61025367819851973227667032139290732904527525074177350049568153706713217100568518982556680331888563329060214313953492365839276637037800553507475642434050816773274638282353190797 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34372191599749973720177107472753661522796749788010844955738321407002333986933855699096444953525394321835949531110487729843061429650026287483301011702129215727761508956972777471 rfl
  have hInt119 : (61025367819851973227667032139290732904527525074177350049568153706713217100568518982556680331888563329060214313953492365839276637037800553507475642434050816773274638282353190797 : Int) * 1099511627776 ≤ (1269610914879 : Int) * 52849342047163968300534030384692648850950413412914417944885408544427565002521210994671627273737261678012179262849256003490196125385201247499658472694218752000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18477150447413994580356922911938987328153663624903572989147087137425231015587355295575182320211867356176229731738768273647134695735174960016357460992089536272238491043027222528 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G011082P03LogY * q11EdgeS000G011082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G011082P03LogY) * q11EdgeS000G011082P03LogP6) / ((1 : Rat) - (q11EdgeS000G011082P03LogY ^ 2))))) + ((q11EdgeS000G011082P03LogUp - q11EdgeS000G011082P03LogDown) / q11EdgeS000G011082P03LogDown)) + ((q11EdgeS000G011082P03LogK : Rat) * L2.hi))) = N3.frac (1269610914879) 1099511627776 := root129_rup_cert (1269610914879 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G011082P03LogPositive.lo = N3.frac (634805457437) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G011082P03LogPositive.hi = N3.frac (1269610914879) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1269610914874 : Int) * 549755813888 = (634805457437 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G011082P03LogY * q11EdgeS000G011082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G011082P03LogY) * q11EdgeS000G011082P03LogP6) / ((1 : Rat) - (q11EdgeS000G011082P03LogY ^ 2))))) + ((q11EdgeS000G011082P03LogK : Rat) * L2.lo))) = q11EdgeS000G011082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1269610914879 : Int) * 1099511627776 = (1269610914879 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G011082P03LogY * q11EdgeS000G011082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G011082P03LogY) * q11EdgeS000G011082P03LogP6) / ((1 : Rat) - (q11EdgeS000G011082P03LogY ^ 2))))) + ((q11EdgeS000G011082P03LogUp - q11EdgeS000G011082P03LogDown) / q11EdgeS000G011082P03LogDown)) + ((q11EdgeS000G011082P03LogK : Rat) * L2.hi))) = q11EdgeS000G011082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G011082P03LogValue : QI := ⟨((634805457437 : Rat) / 549755813888), ((1269610914879 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G011082P03LogValue_exact : logI q11EdgeS000G011082P03LogArgument = q11EdgeS000G011082P03LogValue := by
  refine q11LogI082_exact q11EdgeS000G011082P03LogArgument q11EdgeS000G011082P03LogK q11EdgeS000G011082P03LogPositive q11EdgeS000G011082P03LogValue q11EdgeS000G011082P03LogK_exact q11EdgeS000G011082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082P03LogArgument = N3.frac (309919832846732709077379069172398742905921) (97671446548550550277532296456533376562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97671446548550550277532296456533376562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97671446548550550277532296456533376562499 rfl
  have hInt7 : (0 : Int) * 97671446548550550277532296456533376562500 < (309919832846732709077379069172398742905921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 309919832846732709077379069172398742905920 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G011082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G011082P03LogPositive.lo = N3.frac (634805457437) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G011082P03LogPositive.hi = N3.frac (1269610914879) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G011082P03LogValue.lo = N3.frac (634805457437) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G011082P03LogValue.hi = N3.frac (1269610914879) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (634805457437 : Int) * 549755813888 = (634805457437 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G011082P03LogPositive.lo = q11EdgeS000G011082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1269610914879 : Int) * 1099511627776 = (1269610914879 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G011082P03LogPositive.hi = q11EdgeS000G011082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G011082P03AtanMagnitude : Rat := ((185556217383371419637 : Rat) / 2104084918750000000)
def q11EdgeS000G011082P03AtanReduced : Rat := ((2104084918750000000 : Rat) / 185556217383371419637)
def q11EdgeS000G011082P03AtanRatio : Rat := ((2104084918750000000 : Rat) / 185556217383371419637)
def q11EdgeS000G011082P03AtanDown : Rat := ((6233867737 : Rat) / 549755813888)
def q11EdgeS000G011082P03AtanUp : Rat := ((12467735475 : Rat) / 1099511627776)
def q11EdgeS000G011082P03AtanIndex : Nat := 0
theorem q11EdgeS000G011082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G011082P03AtanArgument = q11EdgeS000G011082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS000G011082P03AtanArgument = N3.frac (185556217383371419637) (2104084918750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2104084918750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2104084918749999999 rfl
  have hInt5 : (0 : Int) * 2104084918750000000 ≤ (185556217383371419637 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 185556217383371419637 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G011082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G011082P03AtanMagnitude = N3.frac (185556217383371419637) (2104084918750000000) := rfl
  have hInt8 : (2104084918750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2104084918750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (185556217383371419637 : Int) * 2104084918750000000 = (185556217383371419637 : Int) * 2104084918750000000 := rfl
  have hBridge11 : q11EdgeS000G011082P03AtanArgument = q11EdgeS000G011082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G011082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS000G011082P03AtanMagnitude = q11EdgeS000G011082P03AtanReduced := by
  have hBridge1 : q11EdgeS000G011082P03AtanMagnitude = N3.frac (185556217383371419637) (2104084918750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2104084918750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2104084918749999999 rfl
  have hInt5 : (1 : Int) * 2104084918750000000 < (185556217383371419637 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 183452132464621419636 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G011082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2104084918750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (185556217383371419637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (185556217383371419637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2104084918750000000 * (185556217383371419637 : Int) = (2104084918750000000 : Int) * 1 * (185556217383371419637 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G011082P03AtanMagnitude) = N3.frac (2104084918750000000) (185556217383371419637) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G011082P03AtanReduced = N3.frac (2104084918750000000) (185556217383371419637) := rfl
  have hInt14 : (185556217383371419637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (185556217383371419637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2104084918750000000 : Int) * 185556217383371419637 = (2104084918750000000 : Int) * 185556217383371419637 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G011082P03AtanMagnitude) = q11EdgeS000G011082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G011082P03AtanIndex_exact : atIdx q11EdgeS000G011082P03AtanReduced = q11EdgeS000G011082P03AtanIndex := by
  have hBridge1 : q11EdgeS000G011082P03AtanReduced = N3.frac (2104084918750000000) (185556217383371419637) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (185556217383371419637 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 185556217383371419636 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (2104084918750000000 : Int) * 8 < (1 : Int) * 185556217383371419637 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 168723538033371419636 rfl
  have hBridge13 : q11EdgeS000G011082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G011082P03AtanIndex]
theorem q11EdgeS000G011082P03AtanRatio_exact : (q11EdgeS000G011082P03AtanReduced - (q11EdgeS000G011082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS000G011082P03AtanReduced * ((q11EdgeS000G011082P03AtanIndex : Rat) / 4)) = q11EdgeS000G011082P03AtanRatio := by
  have hBridge1 : q11EdgeS000G011082P03AtanReduced = N3.frac (2104084918750000000) (185556217383371419637) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G011082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G011082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G011082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G011082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (185556217383371419637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (185556217383371419637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2104084918750000000 : Int) * 1 - (0 : Int) * 185556217383371419637) * (185556217383371419637 : Int) = (2104084918750000000 : Int) * 185556217383371419637 * 1 := rfl
  have hBridge16 : (q11EdgeS000G011082P03AtanReduced - ((q11EdgeS000G011082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (2104084918750000000) (185556217383371419637) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (185556217383371419637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2104084918750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 185556217383371419637 * 1 := rfl
  have hBridge22 : (q11EdgeS000G011082P03AtanReduced * ((q11EdgeS000G011082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G011082P03AtanReduced * ((q11EdgeS000G011082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (185556217383371419637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (185556217383371419637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (2104084918750000000 : Int) * 1 * (185556217383371419637 : Int) = (2104084918750000000 : Int) * 185556217383371419637 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G011082P03AtanReduced - ((q11EdgeS000G011082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G011082P03AtanReduced * ((q11EdgeS000G011082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (2104084918750000000) (185556217383371419637) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G011082P03AtanRatio = N3.frac (2104084918750000000) (185556217383371419637) := rfl
  have hInt35 : (185556217383371419637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (185556217383371419637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (2104084918750000000 : Int) * 185556217383371419637 = (2104084918750000000 : Int) * 185556217383371419637 := rfl
  have hBridge38 : ((q11EdgeS000G011082P03AtanReduced - ((q11EdgeS000G011082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G011082P03AtanReduced * ((q11EdgeS000G011082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G011082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G011082P03AtanDown_exact : rdn q11EdgeS000G011082P03AtanRatio = q11EdgeS000G011082P03AtanDown := by
  have hBridge1 : q11EdgeS000G011082P03AtanRatio = N3.frac (2104084918750000000) (185556217383371419637) := rfl
  have hInt2 : 0 < (185556217383371419637 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (12467735474 : Int) * 185556217383371419637 ≤ (2104084918750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 101829896874034897062 rfl
  have hInt4 : (2104084918750000000 : Int) * 1099511627776 < ((12467735474 : Int)+1) * 185556217383371419637 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 83726320509336522574 rfl
  have hBridge5 : (rdn q11EdgeS000G011082P03AtanRatio) = N3.frac (12467735474) 1099511627776 := root129_rdn_cert (12467735474 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G011082P03AtanDown = N3.frac (6233867737) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12467735474 : Int) * 549755813888 = (6233867737 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G011082P03AtanRatio) = q11EdgeS000G011082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G011082P03AtanUp_exact : rup q11EdgeS000G011082P03AtanRatio = q11EdgeS000G011082P03AtanUp := by
  have hBridge1 : q11EdgeS000G011082P03AtanRatio = N3.frac (2104084918750000000) (185556217383371419637) := rfl
  have hInt2 : 0 < (185556217383371419637 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((12467735475 : Int)-1) * 185556217383371419637 < (2104084918750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101829896874034897061 rfl
  have hInt4 : (2104084918750000000 : Int) * 1099511627776 ≤ (12467735475 : Int) * 185556217383371419637 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83726320509336522575 rfl
  have hBridge5 : (rup q11EdgeS000G011082P03AtanRatio) = N3.frac (12467735475) 1099511627776 := root129_rup_cert (12467735475 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G011082P03AtanUp = N3.frac (12467735475) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12467735475 : Int) * 1099511627776 = (12467735475 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G011082P03AtanRatio) = q11EdgeS000G011082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G011082P03AtanH0 : Rat := ((8737414419572906261087633160384535755591905359773283484039794775718450931374103747937758096731803512563380111701540492597 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS000G011082P03AtanH1 : Rat := ((9636229351255477501718855788713154043550541295758213735043264870095457264030690186245699827068027 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS000G011082P03AtanH2 : Rat := ((19129883936016953056498380801951814319614235044579206893243490356708468437 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS000G011082P03AtanH3 : Rat := ((9042137107361632763485323099779253676837218947935 : Rat) / (693 * 2 ^ 156))
def q11EdgeS000G011082P03AtanH4 : Rat := ((3324196253977568544931463 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G011082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G011082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G011082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G011082P03AtanP1 : Rat := ((38861106962409501169 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G011082P03AtanP2 : Rat := ((1510185634343832206903313768363412366561 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G011082P03AtanP3 : Rat := ((58687485469329906860120996981284616522359185678617786009809 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G011082P03AtanP4 : Rat := ((2280660650178482874862020746457661262585834300827607139616096771865466630966721 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G011082P03AtanP5 : Rat := ((88628997471544420593238638015456735139088740366505041284165207059552348859335561139522965849596849 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G011082P03AtanP6 : Rat := ((3444220950712808958080057690378222489286728859700979708230991251270400246340991673167886310386561980184919725844216481 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G011082P03AtanH6_exact : hsum (-q11EdgeS000G011082P03AtanDown ^ 2) 6 0 = q11EdgeS000G011082P03AtanH6 := by
  have hBridge1 : q11EdgeS000G011082P03AtanDown = N3.frac (6233867737) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6233867737 : Int) * (6233867737 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (38861106962409501169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G011082P03AtanDown * q11EdgeS000G011082P03AtanDown) = N3.frac (38861106962409501169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P03AtanDown ^ 2) = (q11EdgeS000G011082P03AtanDown * q11EdgeS000G011082P03AtanDown) := pow_two q11EdgeS000G011082P03AtanDown
  have hBridge8 : (q11EdgeS000G011082P03AtanDown ^ 2) = N3.frac (38861106962409501169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082P03AtanDown ^ 2)) = N3.frac (-38861106962409501169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (38861106962409501169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G011082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G011082P03AtanH5_exact : hsum (-q11EdgeS000G011082P03AtanDown ^ 2) 5 1 = q11EdgeS000G011082P03AtanH5 := by
  have hBridge1 : q11EdgeS000G011082P03AtanDown = N3.frac (6233867737) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6233867737 : Int) * (6233867737 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (38861106962409501169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G011082P03AtanDown * q11EdgeS000G011082P03AtanDown) = N3.frac (38861106962409501169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P03AtanDown ^ 2) = (q11EdgeS000G011082P03AtanDown * q11EdgeS000G011082P03AtanDown) := pow_two q11EdgeS000G011082P03AtanDown
  have hBridge8 : (q11EdgeS000G011082P03AtanDown ^ 2) = N3.frac (38861106962409501169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082P03AtanDown ^ 2)) = N3.frac (-38861106962409501169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (38861106962409501169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G011082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-38861106962409501169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G011082P03AtanDown ^ 2)) * q11EdgeS000G011082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G011082P03AtanDown ^ 2)) * q11EdgeS000G011082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G011082P03AtanDown ^ 2)) * q11EdgeS000G011082P03AtanH6)) = q11EdgeS000G011082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G011082P03AtanDown ^ 2) 5 0 q11EdgeS000G011082P03AtanH6 q11EdgeS000G011082P03AtanH5 q11EdgeS000G011082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6b820a25ecaff4df : q11EdgeS000G011082P03AtanH4 = N3.frac (3324196253977568544931463) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G011082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P03AtanH4_exact : hsum (-q11EdgeS000G011082P03AtanDown ^ 2) 4 2 = q11EdgeS000G011082P03AtanH4 := by
  have hBridge1 : q11EdgeS000G011082P03AtanDown = N3.frac (6233867737) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6233867737 : Int) * (6233867737 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (38861106962409501169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G011082P03AtanDown * q11EdgeS000G011082P03AtanDown) = N3.frac (38861106962409501169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P03AtanDown ^ 2) = (q11EdgeS000G011082P03AtanDown * q11EdgeS000G011082P03AtanDown) := pow_two q11EdgeS000G011082P03AtanDown
  have hBridge8 : (q11EdgeS000G011082P03AtanDown ^ 2) = N3.frac (38861106962409501169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082P03AtanDown ^ 2)) = N3.frac (-38861106962409501169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (38861106962409501169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082P03AtanH4 = N3.frac (3324196253977568544931463) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6b820a25ecaff4df
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G011082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-38861106962409501169 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-38861106962409501169 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G011082P03AtanDown ^ 2)) * q11EdgeS000G011082P03AtanH5) = N3.frac (-38861106962409501169) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-38861106962409501169 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324196253977568544931463 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G011082P03AtanDown ^ 2)) * q11EdgeS000G011082P03AtanH5)) = N3.frac (3324196253977568544931463) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324196253977568544931463 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324196253977568544931463 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G011082P03AtanDown ^ 2)) * q11EdgeS000G011082P03AtanH5)) = q11EdgeS000G011082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G011082P03AtanDown ^ 2) 4 1 q11EdgeS000G011082P03AtanH5 q11EdgeS000G011082P03AtanH4 q11EdgeS000G011082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1cacfb39b1d1768a : q11EdgeS000G011082P03AtanH3 = N3.frac (9042137107361632763485323099779253676837218947935) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G011082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P03AtanH3_exact : hsum (-q11EdgeS000G011082P03AtanDown ^ 2) 3 3 = q11EdgeS000G011082P03AtanH3 := by
  have hBridge1 : q11EdgeS000G011082P03AtanDown = N3.frac (6233867737) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6233867737 : Int) * (6233867737 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (38861106962409501169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G011082P03AtanDown * q11EdgeS000G011082P03AtanDown) = N3.frac (38861106962409501169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P03AtanDown ^ 2) = (q11EdgeS000G011082P03AtanDown * q11EdgeS000G011082P03AtanDown) := pow_two q11EdgeS000G011082P03AtanDown
  have hBridge8 : (q11EdgeS000G011082P03AtanDown ^ 2) = N3.frac (38861106962409501169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082P03AtanDown ^ 2)) = N3.frac (-38861106962409501169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (38861106962409501169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082P03AtanH3 = N3.frac (9042137107361632763485323099779253676837218947935) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1cacfb39b1d1768a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G011082P03AtanH4 = N3.frac (3324196253977568544931463) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6b820a25ecaff4df
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-38861106962409501169 : Int) * (3324196253977568544931463 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-129181946189863271425257521821072469123380247 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G011082P03AtanDown ^ 2)) * q11EdgeS000G011082P03AtanH4) = N3.frac (-129181946189863271425257521821072469123380247) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-129181946189863271425257521821072469123380247 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9042137107361632763485323099779253676837218947935 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G011082P03AtanDown ^ 2)) * q11EdgeS000G011082P03AtanH4)) = N3.frac (9042137107361632763485323099779253676837218947935) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9042137107361632763485323099779253676837218947935 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9042137107361632763485323099779253676837218947935 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G011082P03AtanDown ^ 2)) * q11EdgeS000G011082P03AtanH4)) = q11EdgeS000G011082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G011082P03AtanDown ^ 2) 3 2 q11EdgeS000G011082P03AtanH4 q11EdgeS000G011082P03AtanH3 q11EdgeS000G011082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ff1d9897983d008a : q11EdgeS000G011082P03AtanH2 = N3.frac (19129883936016953056498380801951814319614235044579206893243490356708468437) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G011082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P03AtanH2_exact : hsum (-q11EdgeS000G011082P03AtanDown ^ 2) 2 4 = q11EdgeS000G011082P03AtanH2 := by
  have hBridge1 : q11EdgeS000G011082P03AtanDown = N3.frac (6233867737) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6233867737 : Int) * (6233867737 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (38861106962409501169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G011082P03AtanDown * q11EdgeS000G011082P03AtanDown) = N3.frac (38861106962409501169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P03AtanDown ^ 2) = (q11EdgeS000G011082P03AtanDown * q11EdgeS000G011082P03AtanDown) := pow_two q11EdgeS000G011082P03AtanDown
  have hBridge8 : (q11EdgeS000G011082P03AtanDown ^ 2) = N3.frac (38861106962409501169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082P03AtanDown ^ 2)) = N3.frac (-38861106962409501169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (38861106962409501169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082P03AtanH2 = N3.frac (19129883936016953056498380801951814319614235044579206893243490356708468437) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ff1d9897983d008a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G011082P03AtanH3 = N3.frac (9042137107361632763485323099779253676837218947935) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1cacfb39b1d1768a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-38861106962409501169 : Int) * (9042137107361632763485323099779253676837218947935 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-351387457297952454152489656020046916047805255420927533405358332636015 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G011082P03AtanDown ^ 2)) * q11EdgeS000G011082P03AtanH3) = N3.frac (-351387457297952454152489656020046916047805255420927533405358332636015) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-351387457297952454152489656020046916047805255420927533405358332636015 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19129883936016953056498380801951814319614235044579206893243490356708468437 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G011082P03AtanDown ^ 2)) * q11EdgeS000G011082P03AtanH3)) = N3.frac (19129883936016953056498380801951814319614235044579206893243490356708468437) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19129883936016953056498380801951814319614235044579206893243490356708468437 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19129883936016953056498380801951814319614235044579206893243490356708468437 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G011082P03AtanDown ^ 2)) * q11EdgeS000G011082P03AtanH3)) = q11EdgeS000G011082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G011082P03AtanDown ^ 2) 2 3 q11EdgeS000G011082P03AtanH3 q11EdgeS000G011082P03AtanH2 q11EdgeS000G011082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_33a82fd2516b507c : q11EdgeS000G011082P03AtanH1 = N3.frac (9636229351255477501718855788713154043550541295758213735043264870095457264030690186245699827068027) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G011082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P03AtanH1_exact : hsum (-q11EdgeS000G011082P03AtanDown ^ 2) 1 5 = q11EdgeS000G011082P03AtanH1 := by
  have hBridge1 : q11EdgeS000G011082P03AtanDown = N3.frac (6233867737) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6233867737 : Int) * (6233867737 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (38861106962409501169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G011082P03AtanDown * q11EdgeS000G011082P03AtanDown) = N3.frac (38861106962409501169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P03AtanDown ^ 2) = (q11EdgeS000G011082P03AtanDown * q11EdgeS000G011082P03AtanDown) := pow_two q11EdgeS000G011082P03AtanDown
  have hBridge8 : (q11EdgeS000G011082P03AtanDown ^ 2) = N3.frac (38861106962409501169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082P03AtanDown ^ 2)) = N3.frac (-38861106962409501169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (38861106962409501169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082P03AtanH1 = N3.frac (9636229351255477501718855788713154043550541295758213735043264870095457264030690186245699827068027) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_33a82fd2516b507c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G011082P03AtanH2 = N3.frac (19129883936016953056498380801951814319614235044579206893243490356708468437) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ff1d9897983d008a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-38861106962409501169 : Int) * (19129883936016953056498380801951814319614235044579206893243490356708468437 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-743408465816034086808549669004911004629498468090754366239258946198139393684170303211151102853 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G011082P03AtanDown ^ 2)) * q11EdgeS000G011082P03AtanH2) = N3.frac (-743408465816034086808549669004911004629498468090754366239258946198139393684170303211151102853) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-743408465816034086808549669004911004629498468090754366239258946198139393684170303211151102853 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9636229351255477501718855788713154043550541295758213735043264870095457264030690186245699827068027 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G011082P03AtanDown ^ 2)) * q11EdgeS000G011082P03AtanH2)) = N3.frac (9636229351255477501718855788713154043550541295758213735043264870095457264030690186245699827068027) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9636229351255477501718855788713154043550541295758213735043264870095457264030690186245699827068027 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9636229351255477501718855788713154043550541295758213735043264870095457264030690186245699827068027 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G011082P03AtanDown ^ 2)) * q11EdgeS000G011082P03AtanH2)) = q11EdgeS000G011082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G011082P03AtanDown ^ 2) 1 4 q11EdgeS000G011082P03AtanH2 q11EdgeS000G011082P03AtanH1 q11EdgeS000G011082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d73c8d3fca42224b : q11EdgeS000G011082P03AtanH0 = N3.frac (8737414419572906261087633160384535755591905359773283484039794775718450931374103747937758096731803512563380111701540492597) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G011082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P03AtanH0_exact : hsum (-q11EdgeS000G011082P03AtanDown ^ 2) 0 6 = q11EdgeS000G011082P03AtanH0 := by
  have hBridge1 : q11EdgeS000G011082P03AtanDown = N3.frac (6233867737) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6233867737 : Int) * (6233867737 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (38861106962409501169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G011082P03AtanDown * q11EdgeS000G011082P03AtanDown) = N3.frac (38861106962409501169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P03AtanDown ^ 2) = (q11EdgeS000G011082P03AtanDown * q11EdgeS000G011082P03AtanDown) := pow_two q11EdgeS000G011082P03AtanDown
  have hBridge8 : (q11EdgeS000G011082P03AtanDown ^ 2) = N3.frac (38861106962409501169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082P03AtanDown ^ 2)) = N3.frac (-38861106962409501169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (38861106962409501169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082P03AtanH0 = N3.frac (8737414419572906261087633160384535755591905359773283484039794775718450931374103747937758096731803512563380111701540492597) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d73c8d3fca42224b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G011082P03AtanH1 = N3.frac (9636229351255477501718855788713154043550541295758213735043264870095457264030690186245699827068027) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_33a82fd2516b507c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-38861106962409501169 : Int) * (9636229351255477501718855788713154043550541295758213735043264870095457264030690186245699827068027 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-374474539533449027366772223312041822577620845133969044418769607080328673117677249469587951475379941897711428899023563 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G011082P03AtanDown ^ 2)) * q11EdgeS000G011082P03AtanH1) = N3.frac (-374474539533449027366772223312041822577620845133969044418769607080328673117677249469587951475379941897711428899023563) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-374474539533449027366772223312041822577620845133969044418769607080328673117677249469587951475379941897711428899023563 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8737414419572906261087633160384535755591905359773283484039794775718450931374103747937758096731803512563380111701540492597 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G011082P03AtanDown ^ 2)) * q11EdgeS000G011082P03AtanH1)) = N3.frac (8737414419572906261087633160384535755591905359773283484039794775718450931374103747937758096731803512563380111701540492597) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8737414419572906261087633160384535755591905359773283484039794775718450931374103747937758096731803512563380111701540492597 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8737414419572906261087633160384535755591905359773283484039794775718450931374103747937758096731803512563380111701540492597 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G011082P03AtanDown ^ 2)) * q11EdgeS000G011082P03AtanH1)) = q11EdgeS000G011082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G011082P03AtanDown ^ 2) 0 5 q11EdgeS000G011082P03AtanH1 q11EdgeS000G011082P03AtanH0 q11EdgeS000G011082P03AtanH1_exact hBridge33
theorem q11EdgeS000G011082P03AtanP0_exact : (q11EdgeS000G011082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G011082P03AtanP0 := by
  have hBridge1 : q11EdgeS000G011082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G011082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7f69aa34bcc16785 : q11EdgeS000G011082P03AtanP1 = N3.frac (38861106962409501169) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G011082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P03AtanP1_exact : (q11EdgeS000G011082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G011082P03AtanP1 := by
  have hBridge1 : q11EdgeS000G011082P03AtanP1 = N3.frac (38861106962409501169) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7f69aa34bcc16785
  have hBridge2 : q11EdgeS000G011082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G011082P03AtanDown = N3.frac (6233867737) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6233867737 : Int) * (6233867737 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (38861106962409501169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G011082P03AtanDown * q11EdgeS000G011082P03AtanDown) = N3.frac (38861106962409501169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P03AtanDown ^ 2) = (q11EdgeS000G011082P03AtanDown * q11EdgeS000G011082P03AtanDown) := pow_two q11EdgeS000G011082P03AtanDown
  have hBridge10 : (q11EdgeS000G011082P03AtanDown ^ 2) = N3.frac (38861106962409501169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (38861106962409501169 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (38861106962409501169 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082P03AtanP0 * (q11EdgeS000G011082P03AtanDown ^ 2)) = N3.frac (38861106962409501169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (38861106962409501169 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (38861106962409501169 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G011082P03AtanP0 * (q11EdgeS000G011082P03AtanDown ^ 2)) = q11EdgeS000G011082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P03AtanDown ^ 2) 0 q11EdgeS000G011082P03AtanP0 q11EdgeS000G011082P03AtanP1 q11EdgeS000G011082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6ee02b93e2d966fb : q11EdgeS000G011082P03AtanP2 = N3.frac (1510185634343832206903313768363412366561) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G011082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P03AtanP2_exact : (q11EdgeS000G011082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G011082P03AtanP2 := by
  have hBridge1 : q11EdgeS000G011082P03AtanP2 = N3.frac (1510185634343832206903313768363412366561) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6ee02b93e2d966fb
  have hBridge2 : q11EdgeS000G011082P03AtanP1 = N3.frac (38861106962409501169) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7f69aa34bcc16785
  have hBridge3 : q11EdgeS000G011082P03AtanDown = N3.frac (6233867737) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6233867737 : Int) * (6233867737 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (38861106962409501169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G011082P03AtanDown * q11EdgeS000G011082P03AtanDown) = N3.frac (38861106962409501169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P03AtanDown ^ 2) = (q11EdgeS000G011082P03AtanDown * q11EdgeS000G011082P03AtanDown) := pow_two q11EdgeS000G011082P03AtanDown
  have hBridge10 : (q11EdgeS000G011082P03AtanDown ^ 2) = N3.frac (38861106962409501169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (38861106962409501169 : Int) * (38861106962409501169 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1510185634343832206903313768363412366561 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082P03AtanP1 * (q11EdgeS000G011082P03AtanDown ^ 2)) = N3.frac (1510185634343832206903313768363412366561) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1510185634343832206903313768363412366561 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1510185634343832206903313768363412366561 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G011082P03AtanP1 * (q11EdgeS000G011082P03AtanDown ^ 2)) = q11EdgeS000G011082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P03AtanDown ^ 2) 1 q11EdgeS000G011082P03AtanP1 q11EdgeS000G011082P03AtanP2 q11EdgeS000G011082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_95d0d0fda885f5a7 : q11EdgeS000G011082P03AtanP3 = N3.frac (58687485469329906860120996981284616522359185678617786009809) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G011082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P03AtanP3_exact : (q11EdgeS000G011082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G011082P03AtanP3 := by
  have hBridge1 : q11EdgeS000G011082P03AtanP3 = N3.frac (58687485469329906860120996981284616522359185678617786009809) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_95d0d0fda885f5a7
  have hBridge2 : q11EdgeS000G011082P03AtanP2 = N3.frac (1510185634343832206903313768363412366561) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6ee02b93e2d966fb
  have hBridge3 : q11EdgeS000G011082P03AtanDown = N3.frac (6233867737) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6233867737 : Int) * (6233867737 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (38861106962409501169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G011082P03AtanDown * q11EdgeS000G011082P03AtanDown) = N3.frac (38861106962409501169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P03AtanDown ^ 2) = (q11EdgeS000G011082P03AtanDown * q11EdgeS000G011082P03AtanDown) := pow_two q11EdgeS000G011082P03AtanDown
  have hBridge10 : (q11EdgeS000G011082P03AtanDown ^ 2) = N3.frac (38861106962409501169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1510185634343832206903313768363412366561 : Int) * (38861106962409501169 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (58687485469329906860120996981284616522359185678617786009809 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082P03AtanP2 * (q11EdgeS000G011082P03AtanDown ^ 2)) = N3.frac (58687485469329906860120996981284616522359185678617786009809) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (58687485469329906860120996981284616522359185678617786009809 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (58687485469329906860120996981284616522359185678617786009809 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G011082P03AtanP2 * (q11EdgeS000G011082P03AtanDown ^ 2)) = q11EdgeS000G011082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P03AtanDown ^ 2) 2 q11EdgeS000G011082P03AtanP2 q11EdgeS000G011082P03AtanP3 q11EdgeS000G011082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_dcdd45abeca9c167 : q11EdgeS000G011082P03AtanP4 = N3.frac (2280660650178482874862020746457661262585834300827607139616096771865466630966721) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G011082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P03AtanP4_exact : (q11EdgeS000G011082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G011082P03AtanP4 := by
  have hBridge1 : q11EdgeS000G011082P03AtanP4 = N3.frac (2280660650178482874862020746457661262585834300827607139616096771865466630966721) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_dcdd45abeca9c167
  have hBridge2 : q11EdgeS000G011082P03AtanP3 = N3.frac (58687485469329906860120996981284616522359185678617786009809) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_95d0d0fda885f5a7
  have hBridge3 : q11EdgeS000G011082P03AtanDown = N3.frac (6233867737) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6233867737 : Int) * (6233867737 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (38861106962409501169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G011082P03AtanDown * q11EdgeS000G011082P03AtanDown) = N3.frac (38861106962409501169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P03AtanDown ^ 2) = (q11EdgeS000G011082P03AtanDown * q11EdgeS000G011082P03AtanDown) := pow_two q11EdgeS000G011082P03AtanDown
  have hBridge10 : (q11EdgeS000G011082P03AtanDown ^ 2) = N3.frac (38861106962409501169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (58687485469329906860120996981284616522359185678617786009809 : Int) * (38861106962409501169 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (2280660650178482874862020746457661262585834300827607139616096771865466630966721 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082P03AtanP3 * (q11EdgeS000G011082P03AtanDown ^ 2)) = N3.frac (2280660650178482874862020746457661262585834300827607139616096771865466630966721) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2280660650178482874862020746457661262585834300827607139616096771865466630966721 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (2280660650178482874862020746457661262585834300827607139616096771865466630966721 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G011082P03AtanP3 * (q11EdgeS000G011082P03AtanDown ^ 2)) = q11EdgeS000G011082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P03AtanDown ^ 2) 3 q11EdgeS000G011082P03AtanP3 q11EdgeS000G011082P03AtanP4 q11EdgeS000G011082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3d26d73dc33cc3bf : q11EdgeS000G011082P03AtanP5 = N3.frac (88628997471544420593238638015456735139088740366505041284165207059552348859335561139522965849596849) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G011082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P03AtanP5_exact : (q11EdgeS000G011082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G011082P03AtanP5 := by
  have hBridge1 : q11EdgeS000G011082P03AtanP5 = N3.frac (88628997471544420593238638015456735139088740366505041284165207059552348859335561139522965849596849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_3d26d73dc33cc3bf
  have hBridge2 : q11EdgeS000G011082P03AtanP4 = N3.frac (2280660650178482874862020746457661262585834300827607139616096771865466630966721) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_dcdd45abeca9c167
  have hBridge3 : q11EdgeS000G011082P03AtanDown = N3.frac (6233867737) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6233867737 : Int) * (6233867737 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (38861106962409501169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G011082P03AtanDown * q11EdgeS000G011082P03AtanDown) = N3.frac (38861106962409501169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P03AtanDown ^ 2) = (q11EdgeS000G011082P03AtanDown * q11EdgeS000G011082P03AtanDown) := pow_two q11EdgeS000G011082P03AtanDown
  have hBridge10 : (q11EdgeS000G011082P03AtanDown ^ 2) = N3.frac (38861106962409501169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2280660650178482874862020746457661262585834300827607139616096771865466630966721 : Int) * (38861106962409501169 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (88628997471544420593238638015456735139088740366505041284165207059552348859335561139522965849596849 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082P03AtanP4 * (q11EdgeS000G011082P03AtanDown ^ 2)) = N3.frac (88628997471544420593238638015456735139088740366505041284165207059552348859335561139522965849596849) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (88628997471544420593238638015456735139088740366505041284165207059552348859335561139522965849596849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (88628997471544420593238638015456735139088740366505041284165207059552348859335561139522965849596849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G011082P03AtanP4 * (q11EdgeS000G011082P03AtanDown ^ 2)) = q11EdgeS000G011082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P03AtanDown ^ 2) 4 q11EdgeS000G011082P03AtanP4 q11EdgeS000G011082P03AtanP5 q11EdgeS000G011082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3067e7b99f99b343 : q11EdgeS000G011082P03AtanP6 = N3.frac (3444220950712808958080057690378222489286728859700979708230991251270400246340991673167886310386561980184919725844216481) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G011082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P03AtanP6_exact : (q11EdgeS000G011082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G011082P03AtanP6 := by
  have hBridge1 : q11EdgeS000G011082P03AtanP6 = N3.frac (3444220950712808958080057690378222489286728859700979708230991251270400246340991673167886310386561980184919725844216481) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_3067e7b99f99b343
  have hBridge2 : q11EdgeS000G011082P03AtanP5 = N3.frac (88628997471544420593238638015456735139088740366505041284165207059552348859335561139522965849596849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_3d26d73dc33cc3bf
  have hBridge3 : q11EdgeS000G011082P03AtanDown = N3.frac (6233867737) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6233867737 : Int) * (6233867737 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (38861106962409501169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G011082P03AtanDown * q11EdgeS000G011082P03AtanDown) = N3.frac (38861106962409501169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P03AtanDown ^ 2) = (q11EdgeS000G011082P03AtanDown * q11EdgeS000G011082P03AtanDown) := pow_two q11EdgeS000G011082P03AtanDown
  have hBridge10 : (q11EdgeS000G011082P03AtanDown ^ 2) = N3.frac (38861106962409501169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (88628997471544420593238638015456735139088740366505041284165207059552348859335561139522965849596849 : Int) * (38861106962409501169 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (3444220950712808958080057690378222489286728859700979708230991251270400246340991673167886310386561980184919725844216481 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082P03AtanP5 * (q11EdgeS000G011082P03AtanDown ^ 2)) = N3.frac (3444220950712808958080057690378222489286728859700979708230991251270400246340991673167886310386561980184919725844216481) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3444220950712808958080057690378222489286728859700979708230991251270400246340991673167886310386561980184919725844216481 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (3444220950712808958080057690378222489286728859700979708230991251270400246340991673167886310386561980184919725844216481 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G011082P03AtanP5 * (q11EdgeS000G011082P03AtanDown ^ 2)) = q11EdgeS000G011082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P03AtanDown ^ 2) 5 q11EdgeS000G011082P03AtanP5 q11EdgeS000G011082P03AtanP6 q11EdgeS000G011082P03AtanP5_exact hBridge19
def q11EdgeS000G011082P03AtanSeries : QI := ⟨((214004809037177135194880988705846226636353194391942111859413592005077944456192476187008577933295696455573053132387286845757261693474456373840428179763383103 : Rat) / (45045 * 2 ^ 507)), ((214004809054342560420587176324613051611494250015834719515360069346584792897049504641043792904074632841617519371631396818358906667936863677958336475163899073 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G011082P03AtanShifted : QI := ⟨((214004809037177135194880988705846226636353194391942111859413592005077944456192476187008577933295696455573053132387286845757261693474456373840428179763383103 : Rat) / (45045 * 2 ^ 507)), ((214004809054342560420587176324613051611494250015834719515360069346584792897049504641043792904074632841617519371631396818358906667936863677958336475163899073 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G011082P03AtanPositive : QI := ⟨((561381389682294721793075803133832873788035960232105851642246271301162055291354534353217541125331519643045975072967921524557771475229648941862764199399246777165616936819971 : Rat) / (859165191650390625 * 2 ^ 507)), ((561381389682622126298234687387824632510672703753906772092368524863297239667955046641246354238745712189773408908510393138218071291625198927352198074309802364729242223993597 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS000G011082P03AtanValue : QI := ⟨((214330203129 : Rat) / 137438953472), ((857320812517 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_99f1a18cbb13457b : q11EdgeS000G011082P03AtanSeries.lo = N3.frac (214004809037177135194880988705846226636353194391942111859413592005077944456192476187008577933295696455573053132387286845757261693474456373840428179763383103) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G011082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c88a0c66adcfce14 : q11EdgeS000G011082P03AtanSeries.hi = N3.frac (214004809054342560420587176324613051611494250015834719515360069346584792897049504641043792904074632841617519371631396818358906667936863677958336475163899073) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G011082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P03AtanSeries_exact : atser q11EdgeS000G011082P03AtanRatio = q11EdgeS000G011082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G011082P03AtanRatio q11EdgeS000G011082P03AtanDown q11EdgeS000G011082P03AtanUp q11EdgeS000G011082P03AtanH0 q11EdgeS000G011082P03AtanP6 q11EdgeS000G011082P03AtanSeries
    q11EdgeS000G011082P03AtanDown_exact q11EdgeS000G011082P03AtanUp_exact q11EdgeS000G011082P03AtanH0_exact q11EdgeS000G011082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082P03AtanDown = N3.frac (6233867737) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G011082P03AtanUp = N3.frac (12467735475) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G011082P03AtanH0 = N3.frac (8737414419572906261087633160384535755591905359773283484039794775718450931374103747937758096731803512563380111701540492597) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d73c8d3fca42224b
  have hBridge7 : q11EdgeS000G011082P03AtanP6 = N3.frac (3444220950712808958080057690378222489286728859700979708230991251270400246340991673167886310386561980184919725844216481) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_3067e7b99f99b343
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (6233867737 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6233867737 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G011082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (6233867737 : Int) * (8737414419572906261087633160384535755591905359773283484039794775718450931374103747937758096731803512563380111701540492597 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (54467885854974121660319494888212503960507296160648049545710631076452402256710626431559970483326915058792129446003689449999525642989 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G011082P03AtanDown * q11EdgeS000G011082P03AtanH0) = N3.frac (54467885854974121660319494888212503960507296160648049545710631076452402256710626431559970483326915058792129446003689449999525642989) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (6233867737 : Int) * (3444220950712808958080057690378222489286728859700979708230991251270400246340991673167886310386561980184919725844216481 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (21470817863748046916419857099147536503372367180756736870432849704823808358741960291946935054802756726625604372875146208949573497 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G011082P03AtanDown * q11EdgeS000G011082P03AtanP6) = N3.frac (21470817863748046916419857099147536503372367180756736870432849704823808358741960291946935054802756726625604372875146208949573497) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (21470817863748046916419857099147536503372367180756736870432849704823808358741960291946935054802756726625604372875146208949573497 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (21470817863748046916419857099147536503372367180756736870432849704823808358741960291946935054802756726625604372875146208949573497 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G011082P03AtanDown * q11EdgeS000G011082P03AtanP6) / (13 : Rat)) = N3.frac (21470817863748046916419857099147536503372367180756736870432849704823808358741960291946935054802756726625604372875146208949573497) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((54467885854974121660319494888212503960507296160648049545710631076452402256710626431559970483326915058792129446003689449999525642989 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (21470817863748046916419857099147536503372367180756736870432849704823808358741960291946935054802756726625604372875146208949573497 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (214004809037177135194880988705846226636353194391942111859413592005077944456192476187008577933295696455573053132387286845757261693474456373840428179763383103 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G011082P03AtanDown * q11EdgeS000G011082P03AtanH0) - ((q11EdgeS000G011082P03AtanDown * q11EdgeS000G011082P03AtanP6) / (13 : Rat))) = N3.frac (214004809037177135194880988705846226636353194391942111859413592005077944456192476187008577933295696455573053132387286845757261693474456373840428179763383103) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((54467885854974121660319494888212503960507296160648049545710631076452402256710626431559970483326915058792129446003689449999525642989 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (21470817863748046916419857099147536503372367180756736870432849704823808358741960291946935054802756726625604372875146208949573497 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (214004809037177135194881137498614022410318325181551808951841560375582507100378988286657032362287622537357876324647216628861377208912760398603656200307717313 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G011082P03AtanDown * q11EdgeS000G011082P03AtanH0) + ((q11EdgeS000G011082P03AtanDown * q11EdgeS000G011082P03AtanP6) / (13 : Rat))) = N3.frac (214004809037177135194881137498614022410318325181551808951841560375582507100378988286657032362287622537357876324647216628861377208912760398603656200307717313) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((12467735475 : Int) * 549755813888 - (6233867737 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G011082P03AtanUp - q11EdgeS000G011082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((214004809037177135194881137498614022410318325181551808951841560375582507100378988286657032362287622537357876324647216628861377208912760398603656200307717313 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (214004809054342560420587176324613051611494250015834719515360069346584792897049504641043792904074632841617519371631396818358906667936863677958336475163899073 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G011082P03AtanDown * q11EdgeS000G011082P03AtanH0) + ((q11EdgeS000G011082P03AtanDown * q11EdgeS000G011082P03AtanP6) / (13 : Rat))) + (q11EdgeS000G011082P03AtanUp - q11EdgeS000G011082P03AtanDown)) = N3.frac (214004809054342560420587176324613051611494250015834719515360069346584792897049504641043792904074632841617519371631396818358906667936863677958336475163899073) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G011082P03AtanSeries.lo = N3.frac (214004809037177135194880988705846226636353194391942111859413592005077944456192476187008577933295696455573053132387286845757261693474456373840428179763383103) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_99f1a18cbb13457b
  have hBridge52 : q11EdgeS000G011082P03AtanSeries.hi = N3.frac (214004809054342560420587176324613051611494250015834719515360069346584792897049504641043792904074632841617519371631396818358906667936863677958336475163899073) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c88a0c66adcfce14
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (214004809037177135194880988705846226636353194391942111859413592005077944456192476187008577933295696455573053132387286845757261693474456373840428179763383103 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (214004809037177135194880988705846226636353194391942111859413592005077944456192476187008577933295696455573053132387286845757261693474456373840428179763383103 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G011082P03AtanDown * q11EdgeS000G011082P03AtanH0) - ((q11EdgeS000G011082P03AtanDown * q11EdgeS000G011082P03AtanP6) / (13 : Rat))) = q11EdgeS000G011082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (214004809054342560420587176324613051611494250015834719515360069346584792897049504641043792904074632841617519371631396818358906667936863677958336475163899073 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (214004809054342560420587176324613051611494250015834719515360069346584792897049504641043792904074632841617519371631396818358906667936863677958336475163899073 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G011082P03AtanDown * q11EdgeS000G011082P03AtanH0) + ((q11EdgeS000G011082P03AtanDown * q11EdgeS000G011082P03AtanP6) / (13 : Rat))) + (q11EdgeS000G011082P03AtanUp - q11EdgeS000G011082P03AtanDown)) = q11EdgeS000G011082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a1e117182e6b987f : q11EdgeS000G011082P03AtanShifted.lo = N3.frac (214004809037177135194880988705846226636353194391942111859413592005077944456192476187008577933295696455573053132387286845757261693474456373840428179763383103) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G011082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d65dcd9f9f4ab910 : q11EdgeS000G011082P03AtanShifted.hi = N3.frac (214004809054342560420587176324613051611494250015834719515360069346584792897049504641043792904074632841617519371631396818358906667936863677958336475163899073) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G011082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P03AtanShifted_exact : atanS q11EdgeS000G011082P03AtanReduced = q11EdgeS000G011082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G011082P03AtanReduced q11EdgeS000G011082P03AtanRatio q11EdgeS000G011082P03AtanIndex q11EdgeS000G011082P03AtanSeries q11EdgeS000G011082P03AtanShifted
    q11EdgeS000G011082P03AtanIndex_exact q11EdgeS000G011082P03AtanRatio_exact q11EdgeS000G011082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082P03AtanSeries.lo = N3.frac (214004809037177135194880988705846226636353194391942111859413592005077944456192476187008577933295696455573053132387286845757261693474456373840428179763383103) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_99f1a18cbb13457b
  have hBridge5 : q11EdgeS000G011082P03AtanSeries.hi = N3.frac (214004809054342560420587176324613051611494250015834719515360069346584792897049504641043792904074632841617519371631396818358906667936863677958336475163899073) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c88a0c66adcfce14
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (214004809037177135194880988705846226636353194391942111859413592005077944456192476187008577933295696455573053132387286845757261693474456373840428179763383103 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (214004809037177135194880988705846226636353194391942111859413592005077944456192476187008577933295696455573053132387286845757261693474456373840428179763383103 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G011082P03AtanSeries.lo) = N3.frac (214004809037177135194880988705846226636353194391942111859413592005077944456192476187008577933295696455573053132387286845757261693474456373840428179763383103) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (214004809054342560420587176324613051611494250015834719515360069346584792897049504641043792904074632841617519371631396818358906667936863677958336475163899073 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (214004809054342560420587176324613051611494250015834719515360069346584792897049504641043792904074632841617519371631396818358906667936863677958336475163899073 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G011082P03AtanSeries.hi) = N3.frac (214004809054342560420587176324613051611494250015834719515360069346584792897049504641043792904074632841617519371631396818358906667936863677958336475163899073) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G011082P03AtanShifted.lo = N3.frac (214004809037177135194880988705846226636353194391942111859413592005077944456192476187008577933295696455573053132387286845757261693474456373840428179763383103) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a1e117182e6b987f
  have hBridge17 : q11EdgeS000G011082P03AtanShifted.hi = N3.frac (214004809054342560420587176324613051611494250015834719515360069346584792897049504641043792904074632841617519371631396818358906667936863677958336475163899073) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d65dcd9f9f4ab910
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (214004809037177135194880988705846226636353194391942111859413592005077944456192476187008577933295696455573053132387286845757261693474456373840428179763383103 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (214004809037177135194880988705846226636353194391942111859413592005077944456192476187008577933295696455573053132387286845757261693474456373840428179763383103 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G011082P03AtanSeries.lo) = q11EdgeS000G011082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (214004809054342560420587176324613051611494250015834719515360069346584792897049504641043792904074632841617519371631396818358906667936863677958336475163899073 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (214004809054342560420587176324613051611494250015834719515360069346584792897049504641043792904074632841617519371631396818358906667936863677958336475163899073 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G011082P03AtanSeries.hi) = q11EdgeS000G011082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G011082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_0329e4e36b93600f : q11EdgeS000G011082P03AtanPositive.lo = N3.frac (561381389682294721793075803133832873788035960232105851642246271301162055291354534353217541125331519643045975072967921524557771475229648941862764199399246777165616936819971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G011082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e8566e12b623c3cc : q11EdgeS000G011082P03AtanPositive.hi = N3.frac (561381389682622126298234687387824632510672703753906772092368524863297239667955046641246354238745712189773408908510393138218071291625198927352198074309802364729242223993597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G011082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P03AtanPositive_exact : atanP q11EdgeS000G011082P03AtanMagnitude = q11EdgeS000G011082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G011082P03AtanMagnitude q11EdgeS000G011082P03AtanReduced q11EdgeS000G011082P03AtanShifted q11EdgeS000G011082P03AtanPositive
    q11EdgeS000G011082P03AtanReduced_exact q11EdgeS000G011082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082P03AtanMagnitude = N3.frac (185556217383371419637) (2104084918750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2104084918750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2104084918749999999 rfl
  have hInt7 : (1 : Int) * 2104084918750000000 < (185556217383371419637 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 183452132464621419636 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G011082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G011082P03AtanShifted.lo = N3.frac (214004809037177135194880988705846226636353194391942111859413592005077944456192476187008577933295696455573053132387286845757261693474456373840428179763383103) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a1e117182e6b987f
  have hBridge24 : q11EdgeS000G011082P03AtanShifted.hi = N3.frac (214004809054342560420587176324613051611494250015834719515360069346584792897049504641043792904074632841617519371631396818358906667936863677958336475163899073) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d65dcd9f9f4ab910
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (214004809054342560420587176324613051611494250015834719515360069346584792897049504641043792904074632841617519371631396818358906667936863677958336475163899073 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (561381389682294721793075803133832873788035960232105851642246271301162055291354534353217541125331519643045975072967921524557771475229648941862764199399246777165616936819971 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G011082P03AtanShifted.hi) = N3.frac (561381389682294721793075803133832873788035960232105851642246271301162055291354534353217541125331519643045975072967921524557771475229648941862764199399246777165616936819971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (214004809037177135194880988705846226636353194391942111859413592005077944456192476187008577933295696455573053132387286845757261693474456373840428179763383103 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (561381389682622126298234687387824632510672703753906772092368524863297239667955046641246354238745712189773408908510393138218071291625198927352198074309802364729242223993597 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G011082P03AtanShifted.lo) = N3.frac (561381389682622126298234687387824632510672703753906772092368524863297239667955046641246354238745712189773408908510393138218071291625198927352198074309802364729242223993597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G011082P03AtanPositive.lo = N3.frac (561381389682294721793075803133832873788035960232105851642246271301162055291354534353217541125331519643045975072967921524557771475229648941862764199399246777165616936819971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0329e4e36b93600f
  have hBridge46 : q11EdgeS000G011082P03AtanPositive.hi = N3.frac (561381389682622126298234687387824632510672703753906772092368524863297239667955046641246354238745712189773408908510393138218071291625198927352198074309802364729242223993597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e8566e12b623c3cc
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (561381389682294721793075803133832873788035960232105851642246271301162055291354534353217541125331519643045975072967921524557771475229648941862764199399246777165616936819971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (561381389682294721793075803133832873788035960232105851642246271301162055291354534353217541125331519643045975072967921524557771475229648941862764199399246777165616936819971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G011082P03AtanShifted.hi) = q11EdgeS000G011082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (561381389682622126298234687387824632510672703753906772092368524863297239667955046641246354238745712189773408908510393138218071291625198927352198074309802364729242223993597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (561381389682622126298234687387824632510672703753906772092368524863297239667955046641246354238745712189773408908510393138218071291625198927352198074309802364729242223993597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G011082P03AtanShifted.lo) = q11EdgeS000G011082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G011082P03AtanValue_exact : atanI q11EdgeS000G011082P03AtanArgument = q11EdgeS000G011082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G011082P03AtanArgument q11EdgeS000G011082P03AtanMagnitude q11EdgeS000G011082P03AtanPositive q11EdgeS000G011082P03AtanValue
    q11EdgeS000G011082P03AtanMagnitude_exact q11EdgeS000G011082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082P03AtanArgument = N3.frac (185556217383371419637) (2104084918750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2104084918750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2104084918749999999 rfl
  have hInt7 : (0 : Int) * 2104084918750000000 ≤ (185556217383371419637 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 185556217383371419637 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G011082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G011082P03AtanPositive.lo = N3.frac (561381389682294721793075803133832873788035960232105851642246271301162055291354534353217541125331519643045975072967921524557771475229648941862764199399246777165616936819971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0329e4e36b93600f
  have hBridge10 : q11EdgeS000G011082P03AtanPositive.hi = N3.frac (561381389682622126298234687387824632510672703753906772092368524863297239667955046641246354238745712189773408908510393138218071291625198927352198074309802364729242223993597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e8566e12b623c3cc
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1714641625032 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (561381389682294721793075803133832873788035960232105851642246271301162055291354534353217541125331519643045975072967921524557771475229648941862764199399246777165616936819971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 109171814918295324918040391064636437486605632682785759134760671455396254230212369755103744735086819184999459326088925176628000460575103523076977158483025742201263275114496 rfl
  have hInt13 : (561381389682294721793075803133832873788035960232105851642246271301162055291354534353217541125331519643045975072967921524557771475229648941862764199399246777165616936819971 : Int) * 1099511627776 < ((1714641625032 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 250813243511103382442174769808408493694055111858253922120793185175195412906136666682193377600900370167690215201562303823885161944477160954674935744992174257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS000G011082P03AtanPositive.lo) = N3.frac (1714641625032) 1099511627776 := root129_rdn_cert (1714641625032 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1714641625034 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (561381389682622126298234687387824632510672703753906772092368524863297239667955046641246354238745712189773408908510393138218071291625198927352198074309802364729242223993597 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 109171816897337233172279289006963874709097875270751710183877746902717658179913798037139970352067348144951832716347344809379935683783458896945204741621567210190240871350271 rfl
  have hInt17 : (561381389682622126298234687387824632510672703753906772092368524863297239667955046641246354238745712189773408908510393138218071291625198927352198074309802364729242223993597 : Int) * 1099511627776 ≤ (1714641625034 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 250813241532061474187935871866081056471562869270287971071676109727874008956435238400157151983919841207737841811303884191133226721268805580806708161853632789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS000G011082P03AtanPositive.hi) = N3.frac (1714641625034) 1099511627776 := root129_rup_cert (1714641625034 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G011082P03AtanValue.lo = N3.frac (214330203129) (137438953472) := rfl
  have hBridge20 : q11EdgeS000G011082P03AtanValue.hi = N3.frac (857320812517) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1714641625032 : Int) * 137438953472 = (214330203129 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G011082P03AtanPositive.lo) = q11EdgeS000G011082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1714641625034 : Int) * 549755813888 = (857320812517 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G011082P03AtanPositive.hi) = q11EdgeS000G011082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G011082P03 : EV := ⟨⟨((-793103422689 : Rat) / 1099511627776), ((-198275855671 : Rat) / 274877906944)⟩, ⟨((634805457437 : Rat) / 1099511627776), ((1269610914879 : Rat) / 2199023255552)⟩, ⟨((214330203129 : Rat) / 137438953472), ((857320812517 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G011082P03AtU_exact : edge q11EdgeS000G011082P03U q11EdgeS000G011082Y = q11EdgeS000G011082P03 := by
  refine q11Edge082_exact q11EdgeS000G011082P03U q11EdgeS000G011082Y q11EdgeS000G011082P03LogArgument q11EdgeS000G011082P03AtanArgument q11EdgeS000G011082P03LogValue q11EdgeS000G011082P03AtanValue q11EdgeS000G011082P03
    q11EdgeS000G011082P03LogArgument_exact q11EdgeS000G011082P03AtanArgument_exact q11EdgeS000G011082P03LogValue_exact q11EdgeS000G011082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082P03U = N3.frac (556668652150114258911) (312524313531844351250) := rfl
  have hBridge5 : q11EdgeS000G011082Y = N3.frac (5049803805000000) (250019450825475481) := rfl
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
  have hInt17 : 0 < (312524313531844351250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 312524313531844351249 rfl
  have hInt18 : (0 : Int) * 312524313531844351250 ≤ (556668652150114258911 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 556668652150114258911 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G011082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250019450825475481 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250019450825475480 rfl
  have hInt22 : (0 : Int) * 250019450825475481 ≤ (5049803805000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5049803805000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G011082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G011082P03LogValue.lo = N3.frac (634805457437) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G011082P03LogValue.hi = N3.frac (1269610914879) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (634805457437 : Int) * (1099511627776 : Int) = (634805457437 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P03LogValue.lo) = N3.frac (634805457437) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1269610914879 : Int) * (2199023255552 : Int) = (1269610914879 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P03LogValue.hi) = N3.frac (1269610914879) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G011082P03AtanValue.lo = N3.frac (214330203129) (137438953472) := rfl
  have hBridge37 : q11EdgeS000G011082P03AtanValue.hi = N3.frac (857320812517) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((634805457437 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-464706170339 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P03LogValue.lo) - (1 : Rat)) = N3.frac (-464706170339) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (312524313531844351250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (343624116690975166254358200320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (556668652150114258911 : Int) * (-464706170339 : Int) * (343624116690975166254358200320000 : Int) = (-258687357488452535399807914640829 : Int) * 312524313531844351250 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G011082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P03LogValue.lo) - (1 : Rat))) = N3.frac (-258687357488452535399807914640829) (343624116690975166254358200320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250019450825475481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (536912682329648697272434688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5049803805000000 : Int) * (214330203129 : Int) * (536912682329648697272434688 : Int) = (16911335551363236028828125 : Int) * 250019450825475481 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS000G011082Y * q11EdgeS000G011082P03AtanValue.lo) = N3.frac (16911335551363236028828125) (536912682329648697272434688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (343624116690975166254358200320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (536912682329648697272434688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (343624116690975166254358200320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-258687357488452535399807914640829 : Int) * 536912682329648697272434688 + (16911335551363236028828125 : Int) * 343624116690975166254358200320000) * (343624116690975166254358200320000 : Int) = (-247864102735580064341357914640829 : Int) * 343624116690975166254358200320000 * 536912682329648697272434688 := rfl
  have hBridge57 : ((q11EdgeS000G011082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G011082Y * q11EdgeS000G011082P03AtanValue.lo)) = N3.frac (-247864102735580064341357914640829) (343624116690975166254358200320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1269610914879 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-929412340673 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P03LogValue.hi) - (1 : Rat)) = N3.frac (-929412340673) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (312524313531844351250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (687248233381950332508716400640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (556668652150114258911 : Int) * (-929412340673 : Int) * (687248233381950332508716400640000 : Int) = (-517374714974121727538865257987103 : Int) * 312524313531844351250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G011082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P03LogValue.hi) - (1 : Rat))) = N3.frac (-517374714974121727538865257987103) (687248233381950332508716400640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250019450825475481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2147650729318594789089738752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5049803805000000 : Int) * (857320812517 : Int) * (2147650729318594789089738752 : Int) = (67645342205531847299765625 : Int) * 250019450825475481 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G011082Y * q11EdgeS000G011082P03AtanValue.hi) = N3.frac (67645342205531847299765625) (2147650729318594789089738752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (687248233381950332508716400640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2147650729318594789089738752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (687248233381950332508716400640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-517374714974121727538865257987103 : Int) * 2147650729318594789089738752 + (67645342205531847299765625 : Int) * 687248233381950332508716400640000) * (687248233381950332508716400640000 : Int) = (-495728205468351536402940257987103 : Int) * 687248233381950332508716400640000 * 2147650729318594789089738752 := rfl
  have hBridge77 : ((q11EdgeS000G011082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G011082Y * q11EdgeS000G011082P03AtanValue.hi)) = N3.frac (-495728205468351536402940257987103) (687248233381950332508716400640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (343624116690975166254358200320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-793103422689 : Int) * 343624116690975166254358200320000 ≤ (-247864102735580064341357914640829 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61406217891046591847538880413696 rfl
  have hInt80 : (-247864102735580064341357914640829 : Int) * 1099511627776 < ((-793103422689 : Int)+1) * 343624116690975166254358200320000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 282217898799928574406819319906303 rfl
  have hBridge81 : (rdn ((q11EdgeS000G011082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G011082Y * q11EdgeS000G011082P03AtanValue.lo))) = N3.frac (-793103422689) 1099511627776 := root129_rdn_cert (-793103422689 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (687248233381950332508716400640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-793103422684 : Int)-1) * 687248233381950332508716400640000 < (-495728205468351536402940257987103 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 461899371549437051696719773827071 rfl
  have hInt84 : (-495728205468351536402940257987103 : Int) * 1099511627776 ≤ (-793103422684 : Int) * 687248233381950332508716400640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 225348861832513280811996626812928 rfl
  have hBridge85 : (rup ((q11EdgeS000G011082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G011082Y * q11EdgeS000G011082P03AtanValue.hi))) = N3.frac (-793103422684) 1099511627776 := root129_rup_cert (-793103422684 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G011082P03.g.lo = N3.frac (-793103422689) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-793103422689 : Int) * 1099511627776 = (-793103422689 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G011082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G011082Y * q11EdgeS000G011082P03AtanValue.lo))) = q11EdgeS000G011082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G011082P03.g.hi = N3.frac (-198275855671) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-793103422684 : Int) * 274877906944 = (-198275855671 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G011082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G011082Y * q11EdgeS000G011082P03AtanValue.hi))) = q11EdgeS000G011082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G011082P03.l.lo = N3.frac (634805457437) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (634805457437 : Int) * 1099511627776 = (634805457437 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P03LogValue.lo) = q11EdgeS000G011082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G011082P03.l.hi = N3.frac (1269610914879) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1269610914879 : Int) * 2199023255552 = (1269610914879 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P03LogValue.hi) = q11EdgeS000G011082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G011082P03.a.lo = N3.frac (214330203129) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (214330203129 : Int) * 137438953472 = (214330203129 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS000G011082P03AtanValue.lo = q11EdgeS000G011082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G011082P03.a.hi = N3.frac (857320812517) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (857320812517 : Int) * 549755813888 = (857320812517 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G011082P03AtanValue.hi = q11EdgeS000G011082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G011082P03_exact : edge (q11EdgeS000G011082X - pinnedEdge 3) q11EdgeS000G011082Y = q11EdgeS000G011082P03 := by
  rw [q11EdgeS000G011082P03U_exact]
  exact q11EdgeS000G011082P03AtU_exact

end Li2Lean.P0.Q11Data
end
