/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G000.Coordinates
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
def q11EdgeS003G000082P03U : Rat := ((2218425545265760002231 : Rat) / 1260738460699484001250)
def q11EdgeS003G000082P03LogArgument : Rat := ((4991803852080389644341549410575821124977361 : Rat) / 1589461466286904365550404018004710001562500)
def q11EdgeS003G000082P03AtanArgument : Rat := ((2218425545265760002231 : Rat) / 265314817137500000000)
theorem q11EdgeS003G000082P03U_exact : q11EdgeS003G000082X - pinnedEdge 3 = q11EdgeS003G000082P03U := by
  have hBridge1 : q11EdgeS003G000082X = N3.frac (12025548332811750012049) (5042953842797936005000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1260738460699484001250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12025548332811750012049 : Int) * 32 - (20 : Int) * 5042953842797936005000) * (1260738460699484001250 : Int) = (2218425545265760002231 : Int) * 5042953842797936005000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G000082X - pinnedEdge 3) = N3.frac (2218425545265760002231) (1260738460699484001250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G000082P03U = N3.frac (2218425545265760002231) (1260738460699484001250) := rfl
  have hInt9 : (1260738460699484001250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1260738460699484001250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2218425545265760002231 : Int) * 1260738460699484001250 = (2218425545265760002231 : Int) * 1260738460699484001250 := rfl
  have hBridge12 : (q11EdgeS003G000082X - pinnedEdge 3) = q11EdgeS003G000082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G000082P03LogArgument_exact : q11EdgeS003G000082P03U ^ 2 + q11EdgeS003G000082Y ^ 2 = q11EdgeS003G000082P03LogArgument := by
  have hBridge1 : q11EdgeS003G000082P03U = N3.frac (2218425545265760002231) (1260738460699484001250) := rfl
  have hInt2 : (1260738460699484001250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1260738460699484001250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1589461466286904365550404018004710001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2218425545265760002231 : Int) * (2218425545265760002231 : Int) * (1589461466286904365550404018004710001562500 : Int) = (4921411899887684580647643160575821124977361 : Int) * 1260738460699484001250 * 1260738460699484001250 := rfl
  have hBridge6 : (q11EdgeS003G000082P03U * q11EdgeS003G000082P03U) = N3.frac (4921411899887684580647643160575821124977361) (1589461466286904365550404018004710001562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P03U ^ 2) = (q11EdgeS003G000082P03U * q11EdgeS003G000082P03U) := pow_two q11EdgeS003G000082P03U
  have hBridge8 : (q11EdgeS003G000082P03U ^ 2) = N3.frac (4921411899887684580647643160575821124977361) (1589461466286904365550404018004710001562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082Y = N3.frac (212251853710000000) (1008590768559587201) := rfl
  have hInt10 : (1008590768559587201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1008590768559587201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1017255338423618793952258571523014401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (212251853710000000 : Int) * (212251853710000000 : Int) * (1017255338423618793952258571523014401 : Int) = (45050849403331240764100000000000000 : Int) * 1008590768559587201 * 1008590768559587201 := rfl
  have hBridge14 : (q11EdgeS003G000082Y * q11EdgeS003G000082Y) = N3.frac (45050849403331240764100000000000000) (1017255338423618793952258571523014401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G000082Y ^ 2) = (q11EdgeS003G000082Y * q11EdgeS003G000082Y) := pow_two q11EdgeS003G000082Y
  have hBridge16 : (q11EdgeS003G000082Y ^ 2) = N3.frac (45050849403331240764100000000000000) (1017255338423618793952258571523014401) := hBridge15.trans hBridge14
  have hInt17 : (1589461466286904365550404018004710001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1017255338423618793952258571523014401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1589461466286904365550404018004710001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4921411899887684580647643160575821124977361 : Int) * 1017255338423618793952258571523014401 + (45050849403331240764100000000000000 : Int) * 1589461466286904365550404018004710001562500) * (1589461466286904365550404018004710001562500 : Int) = (4991803852080389644341549410575821124977361 : Int) * 1589461466286904365550404018004710001562500 * 1017255338423618793952258571523014401 := rfl
  have hBridge21 : ((q11EdgeS003G000082P03U ^ 2) + (q11EdgeS003G000082Y ^ 2)) = N3.frac (4991803852080389644341549410575821124977361) (1589461466286904365550404018004710001562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G000082P03LogArgument = N3.frac (4991803852080389644341549410575821124977361) (1589461466286904365550404018004710001562500) := rfl
  have hInt23 : (1589461466286904365550404018004710001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1589461466286904365550404018004710001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4991803852080389644341549410575821124977361 : Int) * 1589461466286904365550404018004710001562500 = (4991803852080389644341549410575821124977361 : Int) * 1589461466286904365550404018004710001562500 := rfl
  have hBridge26 : ((q11EdgeS003G000082P03U ^ 2) + (q11EdgeS003G000082Y ^ 2)) = q11EdgeS003G000082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G000082P03AtanArgument_exact : q11EdgeS003G000082P03U / q11EdgeS003G000082Y = q11EdgeS003G000082P03AtanArgument := by
  have hBridge1 : q11EdgeS003G000082P03U = N3.frac (2218425545265760002231) (1260738460699484001250) := rfl
  have hBridge2 : q11EdgeS003G000082Y = N3.frac (212251853710000000) (1008590768559587201) := rfl
  have hInt3 : (1260738460699484001250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1008590768559587201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (265314817137500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (212251853710000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2218425545265760002231 : Int) * 1008590768559587201 * (265314817137500000000 : Int) = (2218425545265760002231 : Int) * 1260738460699484001250 * (212251853710000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G000082P03U / q11EdgeS003G000082Y) = N3.frac (2218425545265760002231) (265314817137500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G000082P03AtanArgument = N3.frac (2218425545265760002231) (265314817137500000000) := rfl
  have hInt10 : (265314817137500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (265314817137500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2218425545265760002231 : Int) * 265314817137500000000 = (2218425545265760002231 : Int) * 265314817137500000000 := rfl
  have hBridge13 : (q11EdgeS003G000082P03U / q11EdgeS003G000082Y) = q11EdgeS003G000082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G000082P03LogK : Int := 2
def q11EdgeS003G000082P03LogDown : Rat := ((863271380803 : Rat) / 1099511627776)
def q11EdgeS003G000082P03LogUp : Rat := ((215817845201 : Rat) / 274877906944)
def q11EdgeS003G000082P03LogY : Rat := ((-236240246973 : Rat) / 1962783008579)
theorem q11EdgeS003G000082P03LogK_exact : logRed q11EdgeS003G000082P03LogArgument = q11EdgeS003G000082P03LogK := by
  have hBridge1 : q11EdgeS003G000082P03LogArgument = N3.frac (4991803852080389644341549410575821124977361) (1589461466286904365550404018004710001562500) := rfl
  have hInt2 : (1589461466286904365550404018004710001562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (426035167549814461217216241137899792458741 : Int) * 4991803852080389644341549410575821124977361 + (-1337990278848951216361202513869467832084577 : Int) * 1589461466286904365550404018004710001562500 = 1 := rfl
  have hBridge4 : q11EdgeS003G000082P03LogArgument.num = (4991803852080389644341549410575821124977361 : Int) ∧ q11EdgeS003G000082P03LogArgument.den = (1589461466286904365550404018004710001562500 : Nat) := N3.canonical hInt2 (426035167549814461217216241137899792458741) (-1337990278848951216361202513869467832084577) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4991803852080389644341549410575821124977361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4991803852080389644341549410575821124977361 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4991803852080389644341549410575821124977361 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1589461466286904365550404018004710001562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1589461466286904365550404018004710001562500 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1589461466286904365550404018004710001562500 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1589461466286904365550404018004710001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3178922932573808731100808036009420003125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4991803852080389644341549410575821124977361 : Int) * 1 * (3178922932573808731100808036009420003125000 : Int) = (4991803852080389644341549410575821124977361 : Int) * 1589461466286904365550404018004710001562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G000082P03LogArgument / pow2z (1 : Int)) = N3.frac (4991803852080389644341549410575821124977361) (3178922932573808731100808036009420003125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3178922932573808731100808036009420003125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3178922932573808731100808036009420003124999 rfl
  have hInt41 : (4 : Int) * 3178922932573808731100808036009420003125000 < (4991803852080389644341549410575821124977361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2259719825945934008621416087689783362432082 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G000082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G000082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G000082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4991803852080389644341549410575821124977361 : Int) - (Nat.log2 1589461466286904365550404018004710001562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G000082P03LogArgument (1) he hBridge42
theorem q11EdgeS003G000082P03LogDown_exact : rdn (q11EdgeS003G000082P03LogArgument / pow2z q11EdgeS003G000082P03LogK) = q11EdgeS003G000082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G000082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G000082P03LogK]
  have hBridge8 : pow2z q11EdgeS003G000082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082P03LogArgument = N3.frac (4991803852080389644341549410575821124977361) (1589461466286904365550404018004710001562500) := rfl
  have hInt10 : (1589461466286904365550404018004710001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6357845865147617462201616072018840006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4991803852080389644341549410575821124977361 : Int) * 1 * (6357845865147617462201616072018840006250000 : Int) = (4991803852080389644341549410575821124977361 : Int) * 1589461466286904365550404018004710001562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082P03LogArgument / pow2z q11EdgeS003G000082P03LogK) = N3.frac (4991803852080389644341549410575821124977361) (6357845865147617462201616072018840006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6357845865147617462201616072018840006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (863271380803 : Int) * 6357845865147617462201616072018840006250000 ≤ (4991803852080389644341549410575821124977361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 788481837886933262373330565891074240029136 rfl
  have hInt18 : (4991803852080389644341549410575821124977361 : Int) * 1099511627776 < ((863271380803 : Int)+1) * 6357845865147617462201616072018840006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5569364027260684199828285506127765766220863 rfl
  have hBridge19 : (rdn (q11EdgeS003G000082P03LogArgument / pow2z q11EdgeS003G000082P03LogK)) = N3.frac (863271380803) 1099511627776 := root129_rdn_cert (863271380803 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G000082P03LogDown = N3.frac (863271380803) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (863271380803 : Int) * 1099511627776 = (863271380803 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G000082P03LogArgument / pow2z q11EdgeS003G000082P03LogK)) = q11EdgeS003G000082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G000082P03LogUp_exact : rup (q11EdgeS003G000082P03LogArgument / pow2z q11EdgeS003G000082P03LogK) = q11EdgeS003G000082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G000082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G000082P03LogK]
  have hBridge8 : pow2z q11EdgeS003G000082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082P03LogArgument = N3.frac (4991803852080389644341549410575821124977361) (1589461466286904365550404018004710001562500) := rfl
  have hInt10 : (1589461466286904365550404018004710001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6357845865147617462201616072018840006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4991803852080389644341549410575821124977361 : Int) * 1 * (6357845865147617462201616072018840006250000 : Int) = (4991803852080389644341549410575821124977361 : Int) * 1589461466286904365550404018004710001562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082P03LogArgument / pow2z q11EdgeS003G000082P03LogK) = N3.frac (4991803852080389644341549410575821124977361) (6357845865147617462201616072018840006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6357845865147617462201616072018840006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((863271380804 : Int)-1) * 6357845865147617462201616072018840006250000 < (4991803852080389644341549410575821124977361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 788481837886933262373330565891074240029135 rfl
  have hInt18 : (4991803852080389644341549410575821124977361 : Int) * 1099511627776 ≤ (863271380804 : Int) * 6357845865147617462201616072018840006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5569364027260684199828285506127765766220864 rfl
  have hBridge19 : (rup (q11EdgeS003G000082P03LogArgument / pow2z q11EdgeS003G000082P03LogK)) = N3.frac (863271380804) 1099511627776 := root129_rup_cert (863271380804 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G000082P03LogUp = N3.frac (215817845201) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (863271380804 : Int) * 274877906944 = (215817845201 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G000082P03LogArgument / pow2z q11EdgeS003G000082P03LogK)) = q11EdgeS003G000082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G000082P03LogY_exact : logCoordinate q11EdgeS003G000082P03LogDown = q11EdgeS003G000082P03LogY := by
  have hBridge1 : q11EdgeS003G000082P03LogDown = N3.frac (863271380803) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((863271380803 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-236240246973 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G000082P03LogDown - (1 : Rat)) = N3.frac (-236240246973) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((863271380803 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1962783008579 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G000082P03LogDown + (1 : Rat)) = N3.frac (1962783008579) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1962783008579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1962783008579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-236240246973 : Int) * 1099511627776 * (1962783008579 : Int) = (-236240246973 : Int) * 1099511627776 * (1962783008579 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G000082P03LogDown - (1 : Rat)) / (q11EdgeS003G000082P03LogDown + (1 : Rat))) = N3.frac (-236240246973) (1962783008579) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G000082P03LogDown = ((q11EdgeS003G000082P03LogDown - (1 : Rat)) / (q11EdgeS003G000082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G000082P03LogDown = N3.frac (-236240246973) (1962783008579) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G000082P03LogY = N3.frac (-236240246973) (1962783008579) := rfl
  have hInt23 : (1962783008579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1962783008579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-236240246973 : Int) * 1962783008579 = (-236240246973 : Int) * 1962783008579 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G000082P03LogDown = q11EdgeS003G000082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G000082P03LogH0 : Rat := ((328317508908906028180020901858252328251744026060561809474821839059936571040475965918515142910608414831301558849923522279717612 : Rat) / 326725948003112047598807181763187295022310701239892959048454344922880464844791562364762135543023917091952047603886446006697385)
def q11EdgeS003G000082P03LogH1 : Rat := ((85553295192300543469860394133766621059559958954078053586726113749410098875054572161805015210648308289 : Rat) / 254425303951584071240965543008165433595222098675928200899893112990683940909075333404378451326014937955)
def q11EdgeS003G000082P03LogH2 : Rat := ((4448831303168641979036136583699742905914423196627456626082450707352254039392 : Rat) / 22013772189909980613159712198197249671098657787366650281861451671493578490585)
def q11EdgeS003G000082P03LogH3 : Rat := ((165122077515150381426117809906488861939607285621095 : Rat) / 1142825399445659663058035773274867183130480630758237)
def q11EdgeS003G000082P03LogH4 : Rat := ((42879973615039514984556212 : Rat) / 381399196737876647972324859)
def q11EdgeS003G000082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G000082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G000082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G000082P03LogP1 : Rat := ((55809454289864035662729 : Rat) / 3852517138766430787599241)
def q11EdgeS003G000082P03LogP2 : Rat := ((3114695188132423213168026450615829542239727441 : Rat) / 14841888304489086533221243808764508871824423776081)
def q11EdgeS003G000082P03LogP3 : Rat := ((173829438728935936315180300698789394111334713167015644047476762246489 : Rat) / 57178629064701248345869382332979869275580929317835455277562212133749554521)
def q11EdgeS003G000082P03LogP4 : Rat := ((9701326114975271233685436349765432397631944447222469467917554792852821144449193289968408481 : Rat) / 220281648442929931810359777496247128653871946905565541904669361896696052735130158791669654827718561)
def q11EdgeS003G000082P03LogP5 : Rat := ((541425716364776650020846810299096840693544797498832947354119704202384498024805676629518878338416698698354219204649 : Rat) / 848638825982109214542356316268018948109897925298423270255725571228260947648809252895486066345516667771304019750354405212201)
def q11EdgeS003G000082P03LogP6 : Rat := ((30216673768816892826690764329971726414073269314843676021306041354788356032986507934055788392978446629689636190832537101241643237992827121 : Rat) / 3269395621718698354196909727267086303045409271290364584898649505316676910456970293849073187275897512144673520181062657039272541615664238565951539441)
theorem q11EdgeS003G000082P03LogH6_exact : hsum (q11EdgeS003G000082P03LogY ^ 2) 6 0 = q11EdgeS003G000082P03LogH6 := by
  have hBridge1 : q11EdgeS003G000082P03LogY = N3.frac (-236240246973) (1962783008579) := rfl
  have hInt2 : (1962783008579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1962783008579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3852517138766430787599241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-236240246973 : Int) * (-236240246973 : Int) * (3852517138766430787599241 : Int) = (55809454289864035662729 : Int) * 1962783008579 * 1962783008579 := rfl
  have hBridge6 : (q11EdgeS003G000082P03LogY * q11EdgeS003G000082P03LogY) = N3.frac (55809454289864035662729) (3852517138766430787599241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P03LogY ^ 2) = (q11EdgeS003G000082P03LogY * q11EdgeS003G000082P03LogY) := pow_two q11EdgeS003G000082P03LogY
  have hBridge8 : (q11EdgeS003G000082P03LogY ^ 2) = N3.frac (55809454289864035662729) (3852517138766430787599241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G000082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G000082P03LogH5_exact : hsum (q11EdgeS003G000082P03LogY ^ 2) 5 1 = q11EdgeS003G000082P03LogH5 := by
  have hBridge1 : q11EdgeS003G000082P03LogY = N3.frac (-236240246973) (1962783008579) := rfl
  have hInt2 : (1962783008579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1962783008579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3852517138766430787599241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-236240246973 : Int) * (-236240246973 : Int) * (3852517138766430787599241 : Int) = (55809454289864035662729 : Int) * 1962783008579 * 1962783008579 := rfl
  have hBridge6 : (q11EdgeS003G000082P03LogY * q11EdgeS003G000082P03LogY) = N3.frac (55809454289864035662729) (3852517138766430787599241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P03LogY ^ 2) = (q11EdgeS003G000082P03LogY * q11EdgeS003G000082P03LogY) := pow_two q11EdgeS003G000082P03LogY
  have hBridge8 : (q11EdgeS003G000082P03LogY ^ 2) = N3.frac (55809454289864035662729) (3852517138766430787599241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G000082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3852517138766430787599241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (55809454289864035662729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3852517138766430787599241 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G000082P03LogY ^ 2) * q11EdgeS003G000082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G000082P03LogY ^ 2) * q11EdgeS003G000082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G000082P03LogY ^ 2) * q11EdgeS003G000082P03LogH6)) = q11EdgeS003G000082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G000082P03LogY ^ 2) 5 0 q11EdgeS003G000082P03LogH6 q11EdgeS003G000082P03LogH5 q11EdgeS003G000082P03LogH6_exact hBridge32
theorem q11EdgeS003G000082P03LogH4_exact : hsum (q11EdgeS003G000082P03LogY ^ 2) 4 2 = q11EdgeS003G000082P03LogH4 := by
  have hBridge1 : q11EdgeS003G000082P03LogY = N3.frac (-236240246973) (1962783008579) := rfl
  have hInt2 : (1962783008579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1962783008579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3852517138766430787599241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-236240246973 : Int) * (-236240246973 : Int) * (3852517138766430787599241 : Int) = (55809454289864035662729 : Int) * 1962783008579 * 1962783008579 := rfl
  have hBridge6 : (q11EdgeS003G000082P03LogY * q11EdgeS003G000082P03LogY) = N3.frac (55809454289864035662729) (3852517138766430787599241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P03LogY ^ 2) = (q11EdgeS003G000082P03LogY * q11EdgeS003G000082P03LogY) := pow_two q11EdgeS003G000082P03LogY
  have hBridge8 : (q11EdgeS003G000082P03LogY ^ 2) = N3.frac (55809454289864035662729) (3852517138766430787599241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082P03LogH4 = N3.frac (42879973615039514984556212) (381399196737876647972324859) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G000082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3852517138766430787599241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42377688526430738663591651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (55809454289864035662729 : Int) * (1 : Int) * (42377688526430738663591651 : Int) = (55809454289864035662729 : Int) * 3852517138766430787599241 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G000082P03LogY ^ 2) * q11EdgeS003G000082P03LogH5) = N3.frac (55809454289864035662729) (42377688526430738663591651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42377688526430738663591651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (381399196737876647972324859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42377688526430738663591651 + (55809454289864035662729 : Int) * 9) * (381399196737876647972324859 : Int) = (42879973615039514984556212 : Int) * 9 * 42377688526430738663591651 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G000082P03LogY ^ 2) * q11EdgeS003G000082P03LogH5)) = N3.frac (42879973615039514984556212) (381399196737876647972324859) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (381399196737876647972324859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (381399196737876647972324859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (42879973615039514984556212 : Int) * 381399196737876647972324859 = (42879973615039514984556212 : Int) * 381399196737876647972324859 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G000082P03LogY ^ 2) * q11EdgeS003G000082P03LogH5)) = q11EdgeS003G000082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G000082P03LogY ^ 2) 4 1 q11EdgeS003G000082P03LogH5 q11EdgeS003G000082P03LogH4 q11EdgeS003G000082P03LogH5_exact hBridge32
theorem q11EdgeS003G000082P03LogH3_exact : hsum (q11EdgeS003G000082P03LogY ^ 2) 3 3 = q11EdgeS003G000082P03LogH3 := by
  have hBridge1 : q11EdgeS003G000082P03LogY = N3.frac (-236240246973) (1962783008579) := rfl
  have hInt2 : (1962783008579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1962783008579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3852517138766430787599241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-236240246973 : Int) * (-236240246973 : Int) * (3852517138766430787599241 : Int) = (55809454289864035662729 : Int) * 1962783008579 * 1962783008579 := rfl
  have hBridge6 : (q11EdgeS003G000082P03LogY * q11EdgeS003G000082P03LogY) = N3.frac (55809454289864035662729) (3852517138766430787599241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P03LogY ^ 2) = (q11EdgeS003G000082P03LogY * q11EdgeS003G000082P03LogY) := pow_two q11EdgeS003G000082P03LogY
  have hBridge8 : (q11EdgeS003G000082P03LogY ^ 2) = N3.frac (55809454289864035662729) (3852517138766430787599241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082P03LogH3 = N3.frac (165122077515150381426117809906488861939607285621095) (1142825399445659663058035773274867183130480630758237) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G000082P03LogH4 = N3.frac (42879973615039514984556212) (381399196737876647972324859) := rfl
  have hInt19 : (3852517138766430787599241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (381399196737876647972324859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (163260771349379951865433681896409597590068661536891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (55809454289864035662729 : Int) * (42879973615039514984556212 : Int) * (163260771349379951865433681896409597590068661536891 : Int) = (265900880824347080097732572868466335648374869172 : Int) * 3852517138766430787599241 * 381399196737876647972324859 := rfl
  have hBridge23 : ((q11EdgeS003G000082P03LogY ^ 2) * q11EdgeS003G000082P03LogH4) = N3.frac (265900880824347080097732572868466335648374869172) (163260771349379951865433681896409597590068661536891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (163260771349379951865433681896409597590068661536891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1142825399445659663058035773274867183130480630758237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 163260771349379951865433681896409597590068661536891 + (265900880824347080097732572868466335648374869172 : Int) * 7) * (1142825399445659663058035773274867183130480630758237 : Int) = (165122077515150381426117809906488861939607285621095 : Int) * 7 * 163260771349379951865433681896409597590068661536891 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G000082P03LogY ^ 2) * q11EdgeS003G000082P03LogH4)) = N3.frac (165122077515150381426117809906488861939607285621095) (1142825399445659663058035773274867183130480630758237) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1142825399445659663058035773274867183130480630758237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1142825399445659663058035773274867183130480630758237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (165122077515150381426117809906488861939607285621095 : Int) * 1142825399445659663058035773274867183130480630758237 = (165122077515150381426117809906488861939607285621095 : Int) * 1142825399445659663058035773274867183130480630758237 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G000082P03LogY ^ 2) * q11EdgeS003G000082P03LogH4)) = q11EdgeS003G000082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G000082P03LogY ^ 2) 3 2 q11EdgeS003G000082P03LogH4 q11EdgeS003G000082P03LogH3 q11EdgeS003G000082P03LogH4_exact hBridge32
theorem q11EdgeS003G000082P03LogH2_exact : hsum (q11EdgeS003G000082P03LogY ^ 2) 2 4 = q11EdgeS003G000082P03LogH2 := by
  have hBridge1 : q11EdgeS003G000082P03LogY = N3.frac (-236240246973) (1962783008579) := rfl
  have hInt2 : (1962783008579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1962783008579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3852517138766430787599241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-236240246973 : Int) * (-236240246973 : Int) * (3852517138766430787599241 : Int) = (55809454289864035662729 : Int) * 1962783008579 * 1962783008579 := rfl
  have hBridge6 : (q11EdgeS003G000082P03LogY * q11EdgeS003G000082P03LogY) = N3.frac (55809454289864035662729) (3852517138766430787599241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P03LogY ^ 2) = (q11EdgeS003G000082P03LogY * q11EdgeS003G000082P03LogY) := pow_two q11EdgeS003G000082P03LogY
  have hBridge8 : (q11EdgeS003G000082P03LogY ^ 2) = N3.frac (55809454289864035662729) (3852517138766430787599241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082P03LogH2 = N3.frac (4448831303168641979036136583699742905914423196627456626082450707352254039392) (22013772189909980613159712198197249671098657787366650281861451671493578490585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G000082P03LogH3 = N3.frac (165122077515150381426117809906488861939607285621095) (1142825399445659663058035773274867183130480630758237) := rfl
  have hInt19 : (3852517138766430787599241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1142825399445659663058035773274867183130480630758237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4402754437981996122631942439639449934219731557473330056372290334298715698117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (55809454289864035662729 : Int) * (165122077515150381426117809906488861939607285621095 : Int) * (4402754437981996122631942439639449934219731557473330056372290334298715698117 : Int) = (9215373037329171280838828812058594338938327830825313942032074610707668255 : Int) * 3852517138766430787599241 * 1142825399445659663058035773274867183130480630758237 := rfl
  have hBridge23 : ((q11EdgeS003G000082P03LogY ^ 2) * q11EdgeS003G000082P03LogH3) = N3.frac (9215373037329171280838828812058594338938327830825313942032074610707668255) (4402754437981996122631942439639449934219731557473330056372290334298715698117) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4402754437981996122631942439639449934219731557473330056372290334298715698117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22013772189909980613159712198197249671098657787366650281861451671493578490585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4402754437981996122631942439639449934219731557473330056372290334298715698117 + (9215373037329171280838828812058594338938327830825313942032074610707668255 : Int) * 5) * (22013772189909980613159712198197249671098657787366650281861451671493578490585 : Int) = (4448831303168641979036136583699742905914423196627456626082450707352254039392 : Int) * 5 * 4402754437981996122631942439639449934219731557473330056372290334298715698117 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G000082P03LogY ^ 2) * q11EdgeS003G000082P03LogH3)) = N3.frac (4448831303168641979036136583699742905914423196627456626082450707352254039392) (22013772189909980613159712198197249671098657787366650281861451671493578490585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22013772189909980613159712198197249671098657787366650281861451671493578490585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22013772189909980613159712198197249671098657787366650281861451671493578490585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4448831303168641979036136583699742905914423196627456626082450707352254039392 : Int) * 22013772189909980613159712198197249671098657787366650281861451671493578490585 = (4448831303168641979036136583699742905914423196627456626082450707352254039392 : Int) * 22013772189909980613159712198197249671098657787366650281861451671493578490585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G000082P03LogY ^ 2) * q11EdgeS003G000082P03LogH3)) = q11EdgeS003G000082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G000082P03LogY ^ 2) 2 3 q11EdgeS003G000082P03LogH3 q11EdgeS003G000082P03LogH2 q11EdgeS003G000082P03LogH3_exact hBridge32
theorem q11EdgeS003G000082P03LogH1_exact : hsum (q11EdgeS003G000082P03LogY ^ 2) 1 5 = q11EdgeS003G000082P03LogH1 := by
  have hBridge1 : q11EdgeS003G000082P03LogY = N3.frac (-236240246973) (1962783008579) := rfl
  have hInt2 : (1962783008579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1962783008579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3852517138766430787599241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-236240246973 : Int) * (-236240246973 : Int) * (3852517138766430787599241 : Int) = (55809454289864035662729 : Int) * 1962783008579 * 1962783008579 := rfl
  have hBridge6 : (q11EdgeS003G000082P03LogY * q11EdgeS003G000082P03LogY) = N3.frac (55809454289864035662729) (3852517138766430787599241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P03LogY ^ 2) = (q11EdgeS003G000082P03LogY * q11EdgeS003G000082P03LogY) := pow_two q11EdgeS003G000082P03LogY
  have hBridge8 : (q11EdgeS003G000082P03LogY ^ 2) = N3.frac (55809454289864035662729) (3852517138766430787599241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082P03LogH1 = N3.frac (85553295192300543469860394133766621059559958954078053586726113749410098875054572161805015210648308289) (254425303951584071240965543008165433595222098675928200899893112990683940909075333404378451326014937955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G000082P03LogH2 = N3.frac (4448831303168641979036136583699742905914423196627456626082450707352254039392) (22013772189909980613159712198197249671098657787366650281861451671493578490585) := rfl
  have hInt19 : (3852517138766430787599241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22013772189909980613159712198197249671098657787366650281861451671493578490585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (84808434650528023746988514336055144531740699558642733633297704330227980303025111134792817108671645985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (55809454289864035662729 : Int) * (4448831303168641979036136583699742905914423196627456626082450707352254039392 : Int) * (84808434650528023746988514336055144531740699558642733633297704330227980303025111134792817108671645985 : Int) = (248286847257506574290626599237158842606419798478439984476136473060706190676487009004066033992220768 : Int) * 3852517138766430787599241 * 22013772189909980613159712198197249671098657787366650281861451671493578490585 := rfl
  have hBridge23 : ((q11EdgeS003G000082P03LogY ^ 2) * q11EdgeS003G000082P03LogH2) = N3.frac (248286847257506574290626599237158842606419798478439984476136473060706190676487009004066033992220768) (84808434650528023746988514336055144531740699558642733633297704330227980303025111134792817108671645985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (84808434650528023746988514336055144531740699558642733633297704330227980303025111134792817108671645985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (254425303951584071240965543008165433595222098675928200899893112990683940909075333404378451326014937955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 84808434650528023746988514336055144531740699558642733633297704330227980303025111134792817108671645985 + (248286847257506574290626599237158842606419798478439984476136473060706190676487009004066033992220768 : Int) * 3) * (254425303951584071240965543008165433595222098675928200899893112990683940909075333404378451326014937955 : Int) = (85553295192300543469860394133766621059559958954078053586726113749410098875054572161805015210648308289 : Int) * 3 * 84808434650528023746988514336055144531740699558642733633297704330227980303025111134792817108671645985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G000082P03LogY ^ 2) * q11EdgeS003G000082P03LogH2)) = N3.frac (85553295192300543469860394133766621059559958954078053586726113749410098875054572161805015210648308289) (254425303951584071240965543008165433595222098675928200899893112990683940909075333404378451326014937955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (254425303951584071240965543008165433595222098675928200899893112990683940909075333404378451326014937955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (254425303951584071240965543008165433595222098675928200899893112990683940909075333404378451326014937955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (85553295192300543469860394133766621059559958954078053586726113749410098875054572161805015210648308289 : Int) * 254425303951584071240965543008165433595222098675928200899893112990683940909075333404378451326014937955 = (85553295192300543469860394133766621059559958954078053586726113749410098875054572161805015210648308289 : Int) * 254425303951584071240965543008165433595222098675928200899893112990683940909075333404378451326014937955 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G000082P03LogY ^ 2) * q11EdgeS003G000082P03LogH2)) = q11EdgeS003G000082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G000082P03LogY ^ 2) 1 4 q11EdgeS003G000082P03LogH2 q11EdgeS003G000082P03LogH1 q11EdgeS003G000082P03LogH2_exact hBridge32
theorem q11EdgeS003G000082P03LogH0_exact : hsum (q11EdgeS003G000082P03LogY ^ 2) 0 6 = q11EdgeS003G000082P03LogH0 := by
  have hBridge1 : q11EdgeS003G000082P03LogY = N3.frac (-236240246973) (1962783008579) := rfl
  have hInt2 : (1962783008579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1962783008579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3852517138766430787599241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-236240246973 : Int) * (-236240246973 : Int) * (3852517138766430787599241 : Int) = (55809454289864035662729 : Int) * 1962783008579 * 1962783008579 := rfl
  have hBridge6 : (q11EdgeS003G000082P03LogY * q11EdgeS003G000082P03LogY) = N3.frac (55809454289864035662729) (3852517138766430787599241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P03LogY ^ 2) = (q11EdgeS003G000082P03LogY * q11EdgeS003G000082P03LogY) := pow_two q11EdgeS003G000082P03LogY
  have hBridge8 : (q11EdgeS003G000082P03LogY ^ 2) = N3.frac (55809454289864035662729) (3852517138766430787599241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082P03LogH0 = N3.frac (328317508908906028180020901858252328251744026060561809474821839059936571040475965918515142910608414831301558849923522279717612) (326725948003112047598807181763187295022310701239892959048454344922880464844791562364762135543023917091952047603886446006697385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G000082P03LogH1 = N3.frac (85553295192300543469860394133766621059559958954078053586726113749410098875054572161805015210648308289) (254425303951584071240965543008165433595222098675928200899893112990683940909075333404378451326014937955) := rfl
  have hInt19 : (3852517138766430787599241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (254425303951584071240965543008165433595222098675928200899893112990683940909075333404378451326014937955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (326725948003112047598807181763187295022310701239892959048454344922880464844791562364762135543023917091952047603886446006697385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (55809454289864035662729 : Int) * (85553295192300543469860394133766621059559958954078053586726113749410098875054572161805015210648308289 : Int) * (326725948003112047598807181763187295022310701239892959048454344922880464844791562364762135543023917091952047603886446006697385 : Int) = (1591560905793980581213720095065033229433324820668850426367494137056106195684403553753007367584497739349511246037076273020227 : Int) * 3852517138766430787599241 * 254425303951584071240965543008165433595222098675928200899893112990683940909075333404378451326014937955 := rfl
  have hBridge23 : ((q11EdgeS003G000082P03LogY ^ 2) * q11EdgeS003G000082P03LogH1) = N3.frac (1591560905793980581213720095065033229433324820668850426367494137056106195684403553753007367584497739349511246037076273020227) (326725948003112047598807181763187295022310701239892959048454344922880464844791562364762135543023917091952047603886446006697385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (326725948003112047598807181763187295022310701239892959048454344922880464844791562364762135543023917091952047603886446006697385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (326725948003112047598807181763187295022310701239892959048454344922880464844791562364762135543023917091952047603886446006697385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 326725948003112047598807181763187295022310701239892959048454344922880464844791562364762135543023917091952047603886446006697385 + (1591560905793980581213720095065033229433324820668850426367494137056106195684403553753007367584497739349511246037076273020227 : Int) * 1) * (326725948003112047598807181763187295022310701239892959048454344922880464844791562364762135543023917091952047603886446006697385 : Int) = (328317508908906028180020901858252328251744026060561809474821839059936571040475965918515142910608414831301558849923522279717612 : Int) * 1 * 326725948003112047598807181763187295022310701239892959048454344922880464844791562364762135543023917091952047603886446006697385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G000082P03LogY ^ 2) * q11EdgeS003G000082P03LogH1)) = N3.frac (328317508908906028180020901858252328251744026060561809474821839059936571040475965918515142910608414831301558849923522279717612) (326725948003112047598807181763187295022310701239892959048454344922880464844791562364762135543023917091952047603886446006697385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (326725948003112047598807181763187295022310701239892959048454344922880464844791562364762135543023917091952047603886446006697385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (326725948003112047598807181763187295022310701239892959048454344922880464844791562364762135543023917091952047603886446006697385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (328317508908906028180020901858252328251744026060561809474821839059936571040475965918515142910608414831301558849923522279717612 : Int) * 326725948003112047598807181763187295022310701239892959048454344922880464844791562364762135543023917091952047603886446006697385 = (328317508908906028180020901858252328251744026060561809474821839059936571040475965918515142910608414831301558849923522279717612 : Int) * 326725948003112047598807181763187295022310701239892959048454344922880464844791562364762135543023917091952047603886446006697385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G000082P03LogY ^ 2) * q11EdgeS003G000082P03LogH1)) = q11EdgeS003G000082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G000082P03LogY ^ 2) 0 5 q11EdgeS003G000082P03LogH1 q11EdgeS003G000082P03LogH0 q11EdgeS003G000082P03LogH1_exact hBridge32
theorem q11EdgeS003G000082P03LogP0_exact : (q11EdgeS003G000082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G000082P03LogP0 := by
  have hBridge1 : q11EdgeS003G000082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G000082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G000082P03LogP1_exact : (q11EdgeS003G000082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G000082P03LogP1 := by
  have hBridge1 : q11EdgeS003G000082P03LogP1 = N3.frac (55809454289864035662729) (3852517138766430787599241) := rfl
  have hBridge2 : q11EdgeS003G000082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G000082P03LogY = N3.frac (-236240246973) (1962783008579) := rfl
  have hInt4 : (1962783008579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1962783008579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3852517138766430787599241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-236240246973 : Int) * (-236240246973 : Int) * (3852517138766430787599241 : Int) = (55809454289864035662729 : Int) * 1962783008579 * 1962783008579 := rfl
  have hBridge8 : (q11EdgeS003G000082P03LogY * q11EdgeS003G000082P03LogY) = N3.frac (55809454289864035662729) (3852517138766430787599241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P03LogY ^ 2) = (q11EdgeS003G000082P03LogY * q11EdgeS003G000082P03LogY) := pow_two q11EdgeS003G000082P03LogY
  have hBridge10 : (q11EdgeS003G000082P03LogY ^ 2) = N3.frac (55809454289864035662729) (3852517138766430787599241) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3852517138766430787599241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3852517138766430787599241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (55809454289864035662729 : Int) * (3852517138766430787599241 : Int) = (55809454289864035662729 : Int) * 1 * 3852517138766430787599241 := rfl
  have hBridge15 : (q11EdgeS003G000082P03LogP0 * (q11EdgeS003G000082P03LogY ^ 2)) = N3.frac (55809454289864035662729) (3852517138766430787599241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3852517138766430787599241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3852517138766430787599241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (55809454289864035662729 : Int) * 3852517138766430787599241 = (55809454289864035662729 : Int) * 3852517138766430787599241 := rfl
  have hBridge19 : (q11EdgeS003G000082P03LogP0 * (q11EdgeS003G000082P03LogY ^ 2)) = q11EdgeS003G000082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P03LogY ^ 2) 0 q11EdgeS003G000082P03LogP0 q11EdgeS003G000082P03LogP1 q11EdgeS003G000082P03LogP0_exact hBridge19
theorem q11EdgeS003G000082P03LogP2_exact : (q11EdgeS003G000082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G000082P03LogP2 := by
  have hBridge1 : q11EdgeS003G000082P03LogP2 = N3.frac (3114695188132423213168026450615829542239727441) (14841888304489086533221243808764508871824423776081) := rfl
  have hBridge2 : q11EdgeS003G000082P03LogP1 = N3.frac (55809454289864035662729) (3852517138766430787599241) := rfl
  have hBridge3 : q11EdgeS003G000082P03LogY = N3.frac (-236240246973) (1962783008579) := rfl
  have hInt4 : (1962783008579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1962783008579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3852517138766430787599241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-236240246973 : Int) * (-236240246973 : Int) * (3852517138766430787599241 : Int) = (55809454289864035662729 : Int) * 1962783008579 * 1962783008579 := rfl
  have hBridge8 : (q11EdgeS003G000082P03LogY * q11EdgeS003G000082P03LogY) = N3.frac (55809454289864035662729) (3852517138766430787599241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P03LogY ^ 2) = (q11EdgeS003G000082P03LogY * q11EdgeS003G000082P03LogY) := pow_two q11EdgeS003G000082P03LogY
  have hBridge10 : (q11EdgeS003G000082P03LogY ^ 2) = N3.frac (55809454289864035662729) (3852517138766430787599241) := hBridge9.trans hBridge8
  have hInt11 : (3852517138766430787599241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3852517138766430787599241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14841888304489086533221243808764508871824423776081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (55809454289864035662729 : Int) * (55809454289864035662729 : Int) * (14841888304489086533221243808764508871824423776081 : Int) = (3114695188132423213168026450615829542239727441 : Int) * 3852517138766430787599241 * 3852517138766430787599241 := rfl
  have hBridge15 : (q11EdgeS003G000082P03LogP1 * (q11EdgeS003G000082P03LogY ^ 2)) = N3.frac (3114695188132423213168026450615829542239727441) (14841888304489086533221243808764508871824423776081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14841888304489086533221243808764508871824423776081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14841888304489086533221243808764508871824423776081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3114695188132423213168026450615829542239727441 : Int) * 14841888304489086533221243808764508871824423776081 = (3114695188132423213168026450615829542239727441 : Int) * 14841888304489086533221243808764508871824423776081 := rfl
  have hBridge19 : (q11EdgeS003G000082P03LogP1 * (q11EdgeS003G000082P03LogY ^ 2)) = q11EdgeS003G000082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P03LogY ^ 2) 1 q11EdgeS003G000082P03LogP1 q11EdgeS003G000082P03LogP2 q11EdgeS003G000082P03LogP1_exact hBridge19
theorem q11EdgeS003G000082P03LogP3_exact : (q11EdgeS003G000082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G000082P03LogP3 := by
  have hBridge1 : q11EdgeS003G000082P03LogP3 = N3.frac (173829438728935936315180300698789394111334713167015644047476762246489) (57178629064701248345869382332979869275580929317835455277562212133749554521) := rfl
  have hBridge2 : q11EdgeS003G000082P03LogP2 = N3.frac (3114695188132423213168026450615829542239727441) (14841888304489086533221243808764508871824423776081) := rfl
  have hBridge3 : q11EdgeS003G000082P03LogY = N3.frac (-236240246973) (1962783008579) := rfl
  have hInt4 : (1962783008579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1962783008579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3852517138766430787599241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-236240246973 : Int) * (-236240246973 : Int) * (3852517138766430787599241 : Int) = (55809454289864035662729 : Int) * 1962783008579 * 1962783008579 := rfl
  have hBridge8 : (q11EdgeS003G000082P03LogY * q11EdgeS003G000082P03LogY) = N3.frac (55809454289864035662729) (3852517138766430787599241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P03LogY ^ 2) = (q11EdgeS003G000082P03LogY * q11EdgeS003G000082P03LogY) := pow_two q11EdgeS003G000082P03LogY
  have hBridge10 : (q11EdgeS003G000082P03LogY ^ 2) = N3.frac (55809454289864035662729) (3852517138766430787599241) := hBridge9.trans hBridge8
  have hInt11 : (14841888304489086533221243808764508871824423776081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3852517138766430787599241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (57178629064701248345869382332979869275580929317835455277562212133749554521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3114695188132423213168026450615829542239727441 : Int) * (55809454289864035662729 : Int) * (57178629064701248345869382332979869275580929317835455277562212133749554521 : Int) = (173829438728935936315180300698789394111334713167015644047476762246489 : Int) * 14841888304489086533221243808764508871824423776081 * 3852517138766430787599241 := rfl
  have hBridge15 : (q11EdgeS003G000082P03LogP2 * (q11EdgeS003G000082P03LogY ^ 2)) = N3.frac (173829438728935936315180300698789394111334713167015644047476762246489) (57178629064701248345869382332979869275580929317835455277562212133749554521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (57178629064701248345869382332979869275580929317835455277562212133749554521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (57178629064701248345869382332979869275580929317835455277562212133749554521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (173829438728935936315180300698789394111334713167015644047476762246489 : Int) * 57178629064701248345869382332979869275580929317835455277562212133749554521 = (173829438728935936315180300698789394111334713167015644047476762246489 : Int) * 57178629064701248345869382332979869275580929317835455277562212133749554521 := rfl
  have hBridge19 : (q11EdgeS003G000082P03LogP2 * (q11EdgeS003G000082P03LogY ^ 2)) = q11EdgeS003G000082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P03LogY ^ 2) 2 q11EdgeS003G000082P03LogP2 q11EdgeS003G000082P03LogP3 q11EdgeS003G000082P03LogP2_exact hBridge19
theorem q11EdgeS003G000082P03LogP4_exact : (q11EdgeS003G000082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G000082P03LogP4 := by
  have hBridge1 : q11EdgeS003G000082P03LogP4 = N3.frac (9701326114975271233685436349765432397631944447222469467917554792852821144449193289968408481) (220281648442929931810359777496247128653871946905565541904669361896696052735130158791669654827718561) := rfl
  have hBridge2 : q11EdgeS003G000082P03LogP3 = N3.frac (173829438728935936315180300698789394111334713167015644047476762246489) (57178629064701248345869382332979869275580929317835455277562212133749554521) := rfl
  have hBridge3 : q11EdgeS003G000082P03LogY = N3.frac (-236240246973) (1962783008579) := rfl
  have hInt4 : (1962783008579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1962783008579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3852517138766430787599241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-236240246973 : Int) * (-236240246973 : Int) * (3852517138766430787599241 : Int) = (55809454289864035662729 : Int) * 1962783008579 * 1962783008579 := rfl
  have hBridge8 : (q11EdgeS003G000082P03LogY * q11EdgeS003G000082P03LogY) = N3.frac (55809454289864035662729) (3852517138766430787599241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P03LogY ^ 2) = (q11EdgeS003G000082P03LogY * q11EdgeS003G000082P03LogY) := pow_two q11EdgeS003G000082P03LogY
  have hBridge10 : (q11EdgeS003G000082P03LogY ^ 2) = N3.frac (55809454289864035662729) (3852517138766430787599241) := hBridge9.trans hBridge8
  have hInt11 : (57178629064701248345869382332979869275580929317835455277562212133749554521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3852517138766430787599241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (220281648442929931810359777496247128653871946905565541904669361896696052735130158791669654827718561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (173829438728935936315180300698789394111334713167015644047476762246489 : Int) * (55809454289864035662729 : Int) * (220281648442929931810359777496247128653871946905565541904669361896696052735130158791669654827718561 : Int) = (9701326114975271233685436349765432397631944447222469467917554792852821144449193289968408481 : Int) * 57178629064701248345869382332979869275580929317835455277562212133749554521 * 3852517138766430787599241 := rfl
  have hBridge15 : (q11EdgeS003G000082P03LogP3 * (q11EdgeS003G000082P03LogY ^ 2)) = N3.frac (9701326114975271233685436349765432397631944447222469467917554792852821144449193289968408481) (220281648442929931810359777496247128653871946905565541904669361896696052735130158791669654827718561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (220281648442929931810359777496247128653871946905565541904669361896696052735130158791669654827718561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (220281648442929931810359777496247128653871946905565541904669361896696052735130158791669654827718561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9701326114975271233685436349765432397631944447222469467917554792852821144449193289968408481 : Int) * 220281648442929931810359777496247128653871946905565541904669361896696052735130158791669654827718561 = (9701326114975271233685436349765432397631944447222469467917554792852821144449193289968408481 : Int) * 220281648442929931810359777496247128653871946905565541904669361896696052735130158791669654827718561 := rfl
  have hBridge19 : (q11EdgeS003G000082P03LogP3 * (q11EdgeS003G000082P03LogY ^ 2)) = q11EdgeS003G000082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P03LogY ^ 2) 3 q11EdgeS003G000082P03LogP3 q11EdgeS003G000082P03LogP4 q11EdgeS003G000082P03LogP3_exact hBridge19
theorem q11EdgeS003G000082P03LogP5_exact : (q11EdgeS003G000082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G000082P03LogP5 := by
  have hBridge1 : q11EdgeS003G000082P03LogP5 = N3.frac (541425716364776650020846810299096840693544797498832947354119704202384498024805676629518878338416698698354219204649) (848638825982109214542356316268018948109897925298423270255725571228260947648809252895486066345516667771304019750354405212201) := rfl
  have hBridge2 : q11EdgeS003G000082P03LogP4 = N3.frac (9701326114975271233685436349765432397631944447222469467917554792852821144449193289968408481) (220281648442929931810359777496247128653871946905565541904669361896696052735130158791669654827718561) := rfl
  have hBridge3 : q11EdgeS003G000082P03LogY = N3.frac (-236240246973) (1962783008579) := rfl
  have hInt4 : (1962783008579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1962783008579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3852517138766430787599241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-236240246973 : Int) * (-236240246973 : Int) * (3852517138766430787599241 : Int) = (55809454289864035662729 : Int) * 1962783008579 * 1962783008579 := rfl
  have hBridge8 : (q11EdgeS003G000082P03LogY * q11EdgeS003G000082P03LogY) = N3.frac (55809454289864035662729) (3852517138766430787599241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P03LogY ^ 2) = (q11EdgeS003G000082P03LogY * q11EdgeS003G000082P03LogY) := pow_two q11EdgeS003G000082P03LogY
  have hBridge10 : (q11EdgeS003G000082P03LogY ^ 2) = N3.frac (55809454289864035662729) (3852517138766430787599241) := hBridge9.trans hBridge8
  have hInt11 : (220281648442929931810359777496247128653871946905565541904669361896696052735130158791669654827718561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3852517138766430787599241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (848638825982109214542356316268018948109897925298423270255725571228260947648809252895486066345516667771304019750354405212201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9701326114975271233685436349765432397631944447222469467917554792852821144449193289968408481 : Int) * (55809454289864035662729 : Int) * (848638825982109214542356316268018948109897925298423270255725571228260947648809252895486066345516667771304019750354405212201 : Int) = (541425716364776650020846810299096840693544797498832947354119704202384498024805676629518878338416698698354219204649 : Int) * 220281648442929931810359777496247128653871946905565541904669361896696052735130158791669654827718561 * 3852517138766430787599241 := rfl
  have hBridge15 : (q11EdgeS003G000082P03LogP4 * (q11EdgeS003G000082P03LogY ^ 2)) = N3.frac (541425716364776650020846810299096840693544797498832947354119704202384498024805676629518878338416698698354219204649) (848638825982109214542356316268018948109897925298423270255725571228260947648809252895486066345516667771304019750354405212201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (848638825982109214542356316268018948109897925298423270255725571228260947648809252895486066345516667771304019750354405212201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (848638825982109214542356316268018948109897925298423270255725571228260947648809252895486066345516667771304019750354405212201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (541425716364776650020846810299096840693544797498832947354119704202384498024805676629518878338416698698354219204649 : Int) * 848638825982109214542356316268018948109897925298423270255725571228260947648809252895486066345516667771304019750354405212201 = (541425716364776650020846810299096840693544797498832947354119704202384498024805676629518878338416698698354219204649 : Int) * 848638825982109214542356316268018948109897925298423270255725571228260947648809252895486066345516667771304019750354405212201 := rfl
  have hBridge19 : (q11EdgeS003G000082P03LogP4 * (q11EdgeS003G000082P03LogY ^ 2)) = q11EdgeS003G000082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P03LogY ^ 2) 4 q11EdgeS003G000082P03LogP4 q11EdgeS003G000082P03LogP5 q11EdgeS003G000082P03LogP4_exact hBridge19
theorem q11EdgeS003G000082P03LogP6_exact : (q11EdgeS003G000082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G000082P03LogP6 := by
  have hBridge1 : q11EdgeS003G000082P03LogP6 = N3.frac (30216673768816892826690764329971726414073269314843676021306041354788356032986507934055788392978446629689636190832537101241643237992827121) (3269395621718698354196909727267086303045409271290364584898649505316676910456970293849073187275897512144673520181062657039272541615664238565951539441) := rfl
  have hBridge2 : q11EdgeS003G000082P03LogP5 = N3.frac (541425716364776650020846810299096840693544797498832947354119704202384498024805676629518878338416698698354219204649) (848638825982109214542356316268018948109897925298423270255725571228260947648809252895486066345516667771304019750354405212201) := rfl
  have hBridge3 : q11EdgeS003G000082P03LogY = N3.frac (-236240246973) (1962783008579) := rfl
  have hInt4 : (1962783008579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1962783008579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3852517138766430787599241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-236240246973 : Int) * (-236240246973 : Int) * (3852517138766430787599241 : Int) = (55809454289864035662729 : Int) * 1962783008579 * 1962783008579 := rfl
  have hBridge8 : (q11EdgeS003G000082P03LogY * q11EdgeS003G000082P03LogY) = N3.frac (55809454289864035662729) (3852517138766430787599241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P03LogY ^ 2) = (q11EdgeS003G000082P03LogY * q11EdgeS003G000082P03LogY) := pow_two q11EdgeS003G000082P03LogY
  have hBridge10 : (q11EdgeS003G000082P03LogY ^ 2) = N3.frac (55809454289864035662729) (3852517138766430787599241) := hBridge9.trans hBridge8
  have hInt11 : (848638825982109214542356316268018948109897925298423270255725571228260947648809252895486066345516667771304019750354405212201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3852517138766430787599241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3269395621718698354196909727267086303045409271290364584898649505316676910456970293849073187275897512144673520181062657039272541615664238565951539441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (541425716364776650020846810299096840693544797498832947354119704202384498024805676629518878338416698698354219204649 : Int) * (55809454289864035662729 : Int) * (3269395621718698354196909727267086303045409271290364584898649505316676910456970293849073187275897512144673520181062657039272541615664238565951539441 : Int) = (30216673768816892826690764329971726414073269314843676021306041354788356032986507934055788392978446629689636190832537101241643237992827121 : Int) * 848638825982109214542356316268018948109897925298423270255725571228260947648809252895486066345516667771304019750354405212201 * 3852517138766430787599241 := rfl
  have hBridge15 : (q11EdgeS003G000082P03LogP5 * (q11EdgeS003G000082P03LogY ^ 2)) = N3.frac (30216673768816892826690764329971726414073269314843676021306041354788356032986507934055788392978446629689636190832537101241643237992827121) (3269395621718698354196909727267086303045409271290364584898649505316676910456970293849073187275897512144673520181062657039272541615664238565951539441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3269395621718698354196909727267086303045409271290364584898649505316676910456970293849073187275897512144673520181062657039272541615664238565951539441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3269395621718698354196909727267086303045409271290364584898649505316676910456970293849073187275897512144673520181062657039272541615664238565951539441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30216673768816892826690764329971726414073269314843676021306041354788356032986507934055788392978446629689636190832537101241643237992827121 : Int) * 3269395621718698354196909727267086303045409271290364584898649505316676910456970293849073187275897512144673520181062657039272541615664238565951539441 = (30216673768816892826690764329971726414073269314843676021306041354788356032986507934055788392978446629689636190832537101241643237992827121 : Int) * 3269395621718698354196909727267086303045409271290364584898649505316676910456970293849073187275897512144673520181062657039272541615664238565951539441 := rfl
  have hBridge19 : (q11EdgeS003G000082P03LogP5 * (q11EdgeS003G000082P03LogY ^ 2)) = q11EdgeS003G000082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P03LogY ^ 2) 5 q11EdgeS003G000082P03LogP5 q11EdgeS003G000082P03LogP6 q11EdgeS003G000082P03LogP5_exact hBridge19
def q11EdgeS003G000082P03LogPositive : QI := ⟨((1258283393183 : Rat) / 1099511627776), ((629141696595 : Rat) / 549755813888)⟩
theorem q11EdgeS003G000082P03LogPositive_exact : logPos q11EdgeS003G000082P03LogArgument q11EdgeS003G000082P03LogK = q11EdgeS003G000082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G000082P03LogArgument q11EdgeS003G000082P03LogK q11EdgeS003G000082P03LogDown q11EdgeS003G000082P03LogUp q11EdgeS003G000082P03LogY q11EdgeS003G000082P03LogH0 q11EdgeS003G000082P03LogP6 q11EdgeS003G000082P03LogPositive
    q11EdgeS003G000082P03LogDown_exact q11EdgeS003G000082P03LogUp_exact q11EdgeS003G000082P03LogY_exact q11EdgeS003G000082P03LogH0_exact q11EdgeS003G000082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082P03LogDown = N3.frac (863271380803) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G000082P03LogUp = N3.frac (215817845201) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G000082P03LogY = N3.frac (-236240246973) (1962783008579) := rfl
  have hBridge7 : q11EdgeS003G000082P03LogH0 = N3.frac (328317508908906028180020901858252328251744026060561809474821839059936571040475965918515142910608414831301558849923522279717612) (326725948003112047598807181763187295022310701239892959048454344922880464844791562364762135543023917091952047603886446006697385) := rfl
  have hBridge8 : q11EdgeS003G000082P03LogP6 = N3.frac (30216673768816892826690764329971726414073269314843676021306041354788356032986507934055788392978446629689636190832537101241643237992827121) (3269395621718698354196909727267086303045409271290364584898649505316676910456970293849073187275897512144673520181062657039272541615664238565951539441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (863271380803 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 863271380802 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G000082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1962783008579 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1962783008578 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-236240246973 : Int) * 1 < (0 : Int) * 1962783008579 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 236240246972 rfl
  have hBridge16 : q11EdgeS003G000082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G000082P03LogY) = N3.frac (236240246973) (1962783008579) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-236240246973) (1962783008579))
  have hInt18 : (1962783008579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (326725948003112047598807181763187295022310701239892959048454344922880464844791562364762135543023917091952047603886446006697385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (641292139202374182040827812992860860832159869108144327777044060167455912522846025056461732214837473885095100583955666546105333713911865915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-236240246973 : Int) * (328317508908906028180020901858252328251744026060561809474821839059936571040475965918515142910608414831301558849923522279717612 : Int) * (641292139202374182040827812992860860832159869108144327777044060167455912522846025056461732214837473885095100583955666546105333713911865915 : Int) = (-77561809390200087856496635559295724664344274034524470125463682684693473692316801768060748154642521981438716393745826745522556647577788476 : Int) * 1962783008579 * 326725948003112047598807181763187295022310701239892959048454344922880464844791562364762135543023917091952047603886446006697385 := rfl
  have hBridge22 : (q11EdgeS003G000082P03LogY * q11EdgeS003G000082P03LogH0) = N3.frac (-77561809390200087856496635559295724664344274034524470125463682684693473692316801768060748154642521981438716393745826745522556647577788476) (641292139202374182040827812992860860832159869108144327777044060167455912522846025056461732214837473885095100583955666546105333713911865915) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (641292139202374182040827812992860860832159869108144327777044060167455912522846025056461732214837473885095100583955666546105333713911865915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (641292139202374182040827812992860860832159869108144327777044060167455912522846025056461732214837473885095100583955666546105333713911865915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-77561809390200087856496635559295724664344274034524470125463682684693473692316801768060748154642521981438716393745826745522556647577788476 : Int) * (641292139202374182040827812992860860832159869108144327777044060167455912522846025056461732214837473885095100583955666546105333713911865915 : Int) = (-155123618780400175712993271118591449328688548069048940250927365369386947384633603536121496309285043962877432787491653491045113295155576952 : Int) * 1 * 641292139202374182040827812992860860832159869108144327777044060167455912522846025056461732214837473885095100583955666546105333713911865915 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G000082P03LogY * q11EdgeS003G000082P03LogH0)) = N3.frac (-155123618780400175712993271118591449328688548069048940250927365369386947384633603536121496309285043962877432787491653491045113295155576952) (641292139202374182040827812992860860832159869108144327777044060167455912522846025056461732214837473885095100583955666546105333713911865915) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1962783008579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3269395621718698354196909727267086303045409271290364584898649505316676910456970293849073187275897512144673520181062657039272541615664238565951539441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6417114174632036950470386245869762005374710939557681809441163745839497162449234739082313568672146820219783482650700834804851011789937435685977563095922559864339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (236240246973 : Int) * (30216673768816892826690764329971726414073269314843676021306041354788356032986507934055788392978446629689636190832537101241643237992827121 : Int) * (6417114174632036950470386245869762005374710939557681809441163745839497162449234739082313568672146820219783482650700834804851011789937435685977563095922559864339 : Int) = (7138394473847873467391898251610659514167856805856212518160537219672152745377387169118163447517455010863779128060797523281511303495780895867532554733 : Int) * 1962783008579 * 3269395621718698354196909727267086303045409271290364584898649505316676910456970293849073187275897512144673520181062657039272541615664238565951539441 := rfl
  have hBridge32 : ((-q11EdgeS003G000082P03LogY) * q11EdgeS003G000082P03LogP6) = N3.frac (7138394473847873467391898251610659514167856805856212518160537219672152745377387169118163447517455010863779128060797523281511303495780895867532554733) (6417114174632036950470386245869762005374710939557681809441163745839497162449234739082313568672146820219783482650700834804851011789937435685977563095922559864339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1962783008579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1962783008579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3852517138766430787599241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-236240246973 : Int) * (-236240246973 : Int) * (3852517138766430787599241 : Int) = (55809454289864035662729 : Int) * 1962783008579 * 1962783008579 := rfl
  have hBridge37 : (q11EdgeS003G000082P03LogY * q11EdgeS003G000082P03LogY) = N3.frac (55809454289864035662729) (3852517138766430787599241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G000082P03LogY ^ 2) = (q11EdgeS003G000082P03LogY * q11EdgeS003G000082P03LogY) := pow_two q11EdgeS003G000082P03LogY
  have hBridge39 : (q11EdgeS003G000082P03LogY ^ 2) = N3.frac (55809454289864035662729) (3852517138766430787599241) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3852517138766430787599241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3852517138766430787599241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3852517138766430787599241 - (55809454289864035662729 : Int) * 1) * (3852517138766430787599241 : Int) = (3796707684476566751936512 : Int) * 1 * 3852517138766430787599241 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G000082P03LogY ^ 2)) = N3.frac (3796707684476566751936512) (3852517138766430787599241) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6417114174632036950470386245869762005374710939557681809441163745839497162449234739082313568672146820219783482650700834804851011789937435685977563095922559864339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3852517138766430787599241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6324152708841740778752516204158658643179685799487640238662906844961895040622621807592265474116991978716426286078717813104758437290887633242841897627382393602048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3796707684476566751936512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (7138394473847873467391898251610659514167856805856212518160537219672152745377387169118163447517455010863779128060797523281511303495780895867532554733 : Int) * 3852517138766430787599241 * (6324152708841740778752516204158658643179685799487640238662906844961895040622621807592265474116991978716426286078717813104758437290887633242841897627382393602048 : Int) = (7138394473847873467391898251610659514167856805856212518160537219672152745377387169118163447517455010863779128060797523281511303495780895867532554733 : Int) * 6417114174632036950470386245869762005374710939557681809441163745839497162449234739082313568672146820219783482650700834804851011789937435685977563095922559864339 * (3796707684476566751936512 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G000082P03LogY) * q11EdgeS003G000082P03LogP6) / ((1 : Rat) - (q11EdgeS003G000082P03LogY ^ 2))) = N3.frac (7138394473847873467391898251610659514167856805856212518160537219672152745377387169118163447517455010863779128060797523281511303495780895867532554733) (6324152708841740778752516204158658643179685799487640238662906844961895040622621807592265474116991978716426286078717813104758437290887633242841897627382393602048) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (6324152708841740778752516204158658643179685799487640238662906844961895040622621807592265474116991978716426286078717813104758437290887633242841897627382393602048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3162076354420870389376258102079329321589842899743820119331453422480947520311310903796132737058495989358213143039358906552379218645443816621420948813691196801024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (7138394473847873467391898251610659514167856805856212518160537219672152745377387169118163447517455010863779128060797523281511303495780895867532554733 : Int) * (3162076354420870389376258102079329321589842899743820119331453422480947520311310903796132737058495989358213143039358906552379218645443816621420948813691196801024 : Int) = (7138394473847873467391898251610659514167856805856212518160537219672152745377387169118163447517455010863779128060797523281511303495780895867532554733 : Int) * 1 * 6324152708841740778752516204158658643179685799487640238662906844961895040622621807592265474116991978716426286078717813104758437290887633242841897627382393602048 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G000082P03LogY) * q11EdgeS003G000082P03LogP6) / ((1 : Rat) - (q11EdgeS003G000082P03LogY ^ 2)))) = N3.frac (7138394473847873467391898251610659514167856805856212518160537219672152745377387169118163447517455010863779128060797523281511303495780895867532554733) (3162076354420870389376258102079329321589842899743820119331453422480947520311310903796132737058495989358213143039358906552379218645443816621420948813691196801024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G000082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G000082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G000082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G000082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((215817845201 : Int) * 1099511627776 - (863271380803 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G000082P03LogUp - q11EdgeS003G000082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (863271380803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (863271380803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (863271380803 : Int) = (1 : Int) * 1099511627776 * (863271380803 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G000082P03LogUp - q11EdgeS003G000082P03LogDown) / q11EdgeS003G000082P03LogDown) = N3.frac (1) (863271380803) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (641292139202374182040827812992860860832159869108144327777044060167455912522846025056461732214837473885095100583955666546105333713911865915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3162076354420870389376258102079329321589842899743820119331453422480947520311310903796132737058495989358213143039358906552379218645443816621420948813691196801024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1217399396452035099909859369300541788812089516401370745942609567655164795319854697961511103767520955902912060070153179022665999178495869399247065293271110768394240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-155123618780400175712993271118591449328688548069048940250927365369386947384633603536121496309285043962877432787491653491045113295155576952 : Int) * 3162076354420870389376258102079329321589842899743820119331453422480947520311310903796132737058495989358213143039358906552379218645443816621420948813691196801024 - (7138394473847873467391898251610659514167856805856212518160537219672152745377387169118163447517455010863779128060797523281511303495780895867532554733 : Int) * 641292139202374182040827812992860860832159869108144327777044060167455912522846025056461732214837473885095100583955666546105333713911865915) * (1217399396452035099909859369300541788812089516401370745942609567655164795319854697961511103767520955902912060070153179022665999178495869399247065293271110768394240 : Int) = (-294479517736427689310073809178391816817922338473619635800572423253714637773522402428930368673485335383458839729355013835220631004909531662254144473817931350807917 : Int) * 641292139202374182040827812992860860832159869108144327777044060167455912522846025056461732214837473885095100583955666546105333713911865915 * 3162076354420870389376258102079329321589842899743820119331453422480947520311310903796132737058495989358213143039358906552379218645443816621420948813691196801024 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G000082P03LogY * q11EdgeS003G000082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G000082P03LogY) * q11EdgeS003G000082P03LogP6) / ((1 : Rat) - (q11EdgeS003G000082P03LogY ^ 2))))) = N3.frac (-294479517736427689310073809178391816817922338473619635800572423253714637773522402428930368673485335383458839729355013835220631004909531662254144473817931350807917) (1217399396452035099909859369300541788812089516401370745942609567655164795319854697961511103767520955902912060070153179022665999178495869399247065293271110768394240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G000082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1217399396452035099909859369300541788812089516401370745942609567655164795319854697961511103767520955902912060070153179022665999178495869399247065293271110768394240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (116100253720477590552316605501226595765313102378975939363728482022778014690385312839652166725875945654193120963111226942316627424096667232441622285201178624000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-294479517736427689310073809178391816817922338473619635800572423253714637773522402428930368673485335383458839729355013835220631004909531662254144473817931350807917 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1217399396452035099909859369300541788812089516401370745942609567655164795319854697961511103767520955902912060070153179022665999178495869399247065293271110768394240) * (116100253720477590552316605501226595765313102378975939363728482022778014690385312839652166725875945654193120963111226942316627424096667232441622285201178624000000000000000000000 : Int) = (132865371779993700378208964816365035692261232713029517348479746004887768384851289207612895605457548644879177942090507007085531323325132227107555884898299715356070719054983776291 : Int) * 1217399396452035099909859369300541788812089516401370745942609567655164795319854697961511103767520955902912060070153179022665999178495869399247065293271110768394240 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G000082P03LogY * q11EdgeS003G000082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G000082P03LogY) * q11EdgeS003G000082P03LogP6) / ((1 : Rat) - (q11EdgeS003G000082P03LogY ^ 2))))) + ((q11EdgeS003G000082P03LogK : Rat) * L2.lo)) = N3.frac (132865371779993700378208964816365035692261232713029517348479746004887768384851289207612895605457548644879177942090507007085531323325132227107555884898299715356070719054983776291) (116100253720477590552316605501226595765313102378975939363728482022778014690385312839652166725875945654193120963111226942316627424096667232441622285201178624000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (641292139202374182040827812992860860832159869108144327777044060167455912522846025056461732214837473885095100583955666546105333713911865915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3162076354420870389376258102079329321589842899743820119331453422480947520311310903796132737058495989358213143039358906552379218645443816621420948813691196801024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1217399396452035099909859369300541788812089516401370745942609567655164795319854697961511103767520955902912060070153179022665999178495869399247065293271110768394240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-155123618780400175712993271118591449328688548069048940250927365369386947384633603536121496309285043962877432787491653491045113295155576952 : Int) * 3162076354420870389376258102079329321589842899743820119331453422480947520311310903796132737058495989358213143039358906552379218645443816621420948813691196801024 + (7138394473847873467391898251610659514167856805856212518160537219672152745377387169118163447517455010863779128060797523281511303495780895867532554733 : Int) * 641292139202374182040827812992860860832159869108144327777044060167455912522846025056461732214837473885095100583955666546105333713911865915) * (1217399396452035099909859369300541788812089516401370745942609567655164795319854697961511103767520955902912060070153179022665999178495869399247065293271110768394240 : Int) = (-294479517730931125565210946608500055164182130647710386060063139614731024114374844814989780553264349528870399370989903906613816911982767958562393183999931283663507 : Int) * 641292139202374182040827812992860860832159869108144327777044060167455912522846025056461732214837473885095100583955666546105333713911865915 * 3162076354420870389376258102079329321589842899743820119331453422480947520311310903796132737058495989358213143039358906552379218645443816621420948813691196801024 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G000082P03LogY * q11EdgeS003G000082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G000082P03LogY) * q11EdgeS003G000082P03LogP6) / ((1 : Rat) - (q11EdgeS003G000082P03LogY ^ 2))))) = N3.frac (-294479517730931125565210946608500055164182130647710386060063139614731024114374844814989780553264349528870399370989903906613816911982767958562393183999931283663507) (1217399396452035099909859369300541788812089516401370745942609567655164795319854697961511103767520955902912060070153179022665999178495869399247065293271110768394240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1217399396452035099909859369300541788812089516401370745942609567655164795319854697961511103767520955902912060070153179022665999178495869399247065293271110768394240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (863271380803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1217399396452035099909859369300541788812089516401370745942609567655164795319854697961511103767520955902912060070153179022665999178495869399247065293271110768394240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-294479517730931125565210946608500055164182130647710386060063139614731024114374844814989780553264349528870399370989903906613816911982767958562393183999931283663507 : Int) * 863271380803 + (1 : Int) * 1217399396452035099909859369300541788812089516401370745942609567655164795319854697961511103767520955902912060070153179022665999178495869399247065293271110768394240) * (1217399396452035099909859369300541788812089516401370745942609567655164795319854697961511103767520955902912060070153179022665999178495869399247065293271110768394240 : Int) = (-294479517729520909237502235370140960895473501512989088660837221880305266101974061747952360761668266485881222233688534296958561825836513272112515329622325080353427 : Int) * 1217399396452035099909859369300541788812089516401370745942609567655164795319854697961511103767520955902912060070153179022665999178495869399247065293271110768394240 * 863271380803 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G000082P03LogY * q11EdgeS003G000082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G000082P03LogY) * q11EdgeS003G000082P03LogP6) / ((1 : Rat) - (q11EdgeS003G000082P03LogY ^ 2))))) + ((q11EdgeS003G000082P03LogUp - q11EdgeS003G000082P03LogDown) / q11EdgeS003G000082P03LogDown)) = N3.frac (-294479517729520909237502235370140960895473501512989088660837221880305266101974061747952360761668266485881222233688534296958561825836513272112515329622325080353427) (1217399396452035099909859369300541788812089516401370745942609567655164795319854697961511103767520955902912060070153179022665999178495869399247065293271110768394240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G000082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1217399396452035099909859369300541788812089516401370745942609567655164795319854697961511103767520955902912060070153179022665999178495869399247065293271110768394240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (116100253720477590552316605501226595765313102378975939363728482022778014690385312839652166725875945654193120963111226942316627424096667232441622285201178624000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-294479517729520909237502235370140960895473501512989088660837221880305266101974061747952360761668266485881222233688534296958561825836513272112515329622325080353427 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1217399396452035099909859369300541788812089516401370745942609567655164795319854697961511103767520955902912060070153179022665999178495869399247065293271110768394240) * (116100253720477590552316605501226595765313102378975939363728482022778014690385312839652166725875945654193120963111226942316627424096667232441622285201178624000000000000000000000 : Int) = (132865371780652382254868965865516926077151651309223940138755260646288307131058865941801770565637523991778271541715285892933375761802965474119404443567637751822000144350483789789 : Int) * 1217399396452035099909859369300541788812089516401370745942609567655164795319854697961511103767520955902912060070153179022665999178495869399247065293271110768394240 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G000082P03LogY * q11EdgeS003G000082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G000082P03LogY) * q11EdgeS003G000082P03LogP6) / ((1 : Rat) - (q11EdgeS003G000082P03LogY ^ 2))))) + ((q11EdgeS003G000082P03LogUp - q11EdgeS003G000082P03LogDown) / q11EdgeS003G000082P03LogDown)) + ((q11EdgeS003G000082P03LogK : Rat) * L2.hi)) = N3.frac (132865371780652382254868965865516926077151651309223940138755260646288307131058865941801770565637523991778271541715285892933375761802965474119404443567637751822000144350483789789) (116100253720477590552316605501226595765313102378975939363728482022778014690385312839652166725875945654193120963111226942316627424096667232441622285201178624000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (116100253720477590552316605501226595765313102378975939363728482022778014690385312839652166725875945654193120963111226942316627424096667232441622285201178624000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1258283393183 : Int) * 116100253720477590552316605501226595765313102378975939363728482022778014690385312839652166725875945654193120963111226942316627424096667232441622285201178624000000000000000000000 ≤ (132865371779993700378208964816365035692261232713029517348479746004887768384851289207612895605457548644879177942090507007085531323325132227107555884898299715356070719054983776291 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 74525402389084293317627929268417792696910720855464574878247248429658810770090521152154074120784928516323614057210745013904268079210616249248011448263859559515992314988845858816 rfl
  have hInt115 : (132865371779993700378208964816365035692261232713029517348479746004887768384851289207612895605457548644879177942090507007085531323325132227107555884898299715356070719054983776291 : Int) * 1099511627776 < ((1258283393183 : Int)+1) * 116100253720477590552316605501226595765313102378975939363728482022778014690385312839652166725875945654193120963111226942316627424096667232441622285201178624000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41574851331393297234688676232808803068402381523511364485481233593119203920294791687498092605091017137869506905900481928412359344886050983193610836937319064484007685011154141183 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G000082P03LogY * q11EdgeS003G000082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G000082P03LogY) * q11EdgeS003G000082P03LogP6) / ((1 : Rat) - (q11EdgeS003G000082P03LogY ^ 2))))) + ((q11EdgeS003G000082P03LogK : Rat) * L2.lo))) = N3.frac (1258283393183) 1099511627776 := root129_rdn_cert (1258283393183 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (116100253720477590552316605501226595765313102378975939363728482022778014690385312839652166725875945654193120963111226942316627424096667232441622285201178624000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1258283393190 : Int)-1) * 116100253720477590552316605501226595765313102378975939363728482022778014690385312839652166725875945654193120963111226942316627424096667232441622285201178624000000000000000000000 < (132865371780652382254868965865516926077151651309223940138755260646288307131058865941801770565637523991778271541715285892933375761802965474119404443567637751822000144350483789789 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102152262459206965666591077619445524192782747690191905578303633539041564420214622611852949354101932333588743881182511771595624650119709555921578752102496586907401964004797579263 rfl
  have hInt119 : (132865371780652382254868965865516926077151651309223940138755260646288307131058865941801770565637523991778271541715285892933375761802965474119404443567637751822000144350483789789 : Int) * 1099511627776 ≤ (1258283393190 : Int) * 116100253720477590552316605501226595765313102378975939363728482022778014690385312839652166725875945654193120963111226942316627424096667232441622285201178624000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13947991261270624885725527881781071572530354688784033785424848483736450270170690227799217371774013320604377081928715170721002773976957676520043533098682037092598035995202420736 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G000082P03LogY * q11EdgeS003G000082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G000082P03LogY) * q11EdgeS003G000082P03LogP6) / ((1 : Rat) - (q11EdgeS003G000082P03LogY ^ 2))))) + ((q11EdgeS003G000082P03LogUp - q11EdgeS003G000082P03LogDown) / q11EdgeS003G000082P03LogDown)) + ((q11EdgeS003G000082P03LogK : Rat) * L2.hi))) = N3.frac (1258283393190) 1099511627776 := root129_rup_cert (1258283393190 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G000082P03LogPositive.lo = N3.frac (1258283393183) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G000082P03LogPositive.hi = N3.frac (629141696595) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1258283393183 : Int) * 1099511627776 = (1258283393183 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G000082P03LogY * q11EdgeS003G000082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G000082P03LogY) * q11EdgeS003G000082P03LogP6) / ((1 : Rat) - (q11EdgeS003G000082P03LogY ^ 2))))) + ((q11EdgeS003G000082P03LogK : Rat) * L2.lo))) = q11EdgeS003G000082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1258283393190 : Int) * 549755813888 = (629141696595 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G000082P03LogY * q11EdgeS003G000082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G000082P03LogY) * q11EdgeS003G000082P03LogP6) / ((1 : Rat) - (q11EdgeS003G000082P03LogY ^ 2))))) + ((q11EdgeS003G000082P03LogUp - q11EdgeS003G000082P03LogDown) / q11EdgeS003G000082P03LogDown)) + ((q11EdgeS003G000082P03LogK : Rat) * L2.hi))) = q11EdgeS003G000082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G000082P03LogValue : QI := ⟨((1258283393183 : Rat) / 1099511627776), ((629141696595 : Rat) / 549755813888)⟩
theorem q11EdgeS003G000082P03LogValue_exact : logI q11EdgeS003G000082P03LogArgument = q11EdgeS003G000082P03LogValue := by
  refine q11LogI082_exact q11EdgeS003G000082P03LogArgument q11EdgeS003G000082P03LogK q11EdgeS003G000082P03LogPositive q11EdgeS003G000082P03LogValue q11EdgeS003G000082P03LogK_exact q11EdgeS003G000082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082P03LogArgument = N3.frac (4991803852080389644341549410575821124977361) (1589461466286904365550404018004710001562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1589461466286904365550404018004710001562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1589461466286904365550404018004710001562499 rfl
  have hInt7 : (0 : Int) * 1589461466286904365550404018004710001562500 < (4991803852080389644341549410575821124977361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4991803852080389644341549410575821124977360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G000082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G000082P03LogPositive.lo = N3.frac (1258283393183) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G000082P03LogPositive.hi = N3.frac (629141696595) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G000082P03LogValue.lo = N3.frac (1258283393183) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G000082P03LogValue.hi = N3.frac (629141696595) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1258283393183 : Int) * 1099511627776 = (1258283393183 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G000082P03LogPositive.lo = q11EdgeS003G000082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (629141696595 : Int) * 549755813888 = (629141696595 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G000082P03LogPositive.hi = q11EdgeS003G000082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G000082P03AtanMagnitude : Rat := ((2218425545265760002231 : Rat) / 265314817137500000000)
def q11EdgeS003G000082P03AtanReduced : Rat := ((265314817137500000000 : Rat) / 2218425545265760002231)
def q11EdgeS003G000082P03AtanRatio : Rat := ((265314817137500000000 : Rat) / 2218425545265760002231)
def q11EdgeS003G000082P03AtanDown : Rat := ((131497190467 : Rat) / 1099511627776)
def q11EdgeS003G000082P03AtanUp : Rat := ((32874297617 : Rat) / 274877906944)
def q11EdgeS003G000082P03AtanIndex : Nat := 0
theorem q11EdgeS003G000082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G000082P03AtanArgument = q11EdgeS003G000082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS003G000082P03AtanArgument = N3.frac (2218425545265760002231) (265314817137500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (265314817137500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 265314817137499999999 rfl
  have hInt5 : (0 : Int) * 265314817137500000000 ≤ (2218425545265760002231 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2218425545265760002231 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G000082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G000082P03AtanMagnitude = N3.frac (2218425545265760002231) (265314817137500000000) := rfl
  have hInt8 : (265314817137500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (265314817137500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2218425545265760002231 : Int) * 265314817137500000000 = (2218425545265760002231 : Int) * 265314817137500000000 := rfl
  have hBridge11 : q11EdgeS003G000082P03AtanArgument = q11EdgeS003G000082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G000082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS003G000082P03AtanMagnitude = q11EdgeS003G000082P03AtanReduced := by
  have hBridge1 : q11EdgeS003G000082P03AtanMagnitude = N3.frac (2218425545265760002231) (265314817137500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (265314817137500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 265314817137499999999 rfl
  have hInt5 : (1 : Int) * 265314817137500000000 < (2218425545265760002231 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1953110728128260002230 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G000082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (265314817137500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2218425545265760002231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2218425545265760002231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 265314817137500000000 * (2218425545265760002231 : Int) = (265314817137500000000 : Int) * 1 * (2218425545265760002231 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G000082P03AtanMagnitude) = N3.frac (265314817137500000000) (2218425545265760002231) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G000082P03AtanReduced = N3.frac (265314817137500000000) (2218425545265760002231) := rfl
  have hInt14 : (2218425545265760002231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2218425545265760002231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (265314817137500000000 : Int) * 2218425545265760002231 = (265314817137500000000 : Int) * 2218425545265760002231 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G000082P03AtanMagnitude) = q11EdgeS003G000082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G000082P03AtanIndex_exact : atIdx q11EdgeS003G000082P03AtanReduced = q11EdgeS003G000082P03AtanIndex := by
  have hBridge1 : q11EdgeS003G000082P03AtanReduced = N3.frac (265314817137500000000) (2218425545265760002231) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2218425545265760002231 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2218425545265760002230 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (265314817137500000000 : Int) * 8 < (1 : Int) * 2218425545265760002231 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 95907008165760002230 rfl
  have hBridge13 : q11EdgeS003G000082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G000082P03AtanIndex]
theorem q11EdgeS003G000082P03AtanRatio_exact : (q11EdgeS003G000082P03AtanReduced - (q11EdgeS003G000082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS003G000082P03AtanReduced * ((q11EdgeS003G000082P03AtanIndex : Rat) / 4)) = q11EdgeS003G000082P03AtanRatio := by
  have hBridge1 : q11EdgeS003G000082P03AtanReduced = N3.frac (265314817137500000000) (2218425545265760002231) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G000082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G000082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G000082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G000082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2218425545265760002231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2218425545265760002231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((265314817137500000000 : Int) * 1 - (0 : Int) * 2218425545265760002231) * (2218425545265760002231 : Int) = (265314817137500000000 : Int) * 2218425545265760002231 * 1 := rfl
  have hBridge16 : (q11EdgeS003G000082P03AtanReduced - ((q11EdgeS003G000082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (265314817137500000000) (2218425545265760002231) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2218425545265760002231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (265314817137500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2218425545265760002231 * 1 := rfl
  have hBridge22 : (q11EdgeS003G000082P03AtanReduced * ((q11EdgeS003G000082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G000082P03AtanReduced * ((q11EdgeS003G000082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2218425545265760002231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2218425545265760002231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (265314817137500000000 : Int) * 1 * (2218425545265760002231 : Int) = (265314817137500000000 : Int) * 2218425545265760002231 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G000082P03AtanReduced - ((q11EdgeS003G000082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G000082P03AtanReduced * ((q11EdgeS003G000082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (265314817137500000000) (2218425545265760002231) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G000082P03AtanRatio = N3.frac (265314817137500000000) (2218425545265760002231) := rfl
  have hInt35 : (2218425545265760002231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2218425545265760002231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (265314817137500000000 : Int) * 2218425545265760002231 = (265314817137500000000 : Int) * 2218425545265760002231 := rfl
  have hBridge38 : ((q11EdgeS003G000082P03AtanReduced - ((q11EdgeS003G000082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G000082P03AtanReduced * ((q11EdgeS003G000082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G000082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G000082P03AtanDown_exact : rdn q11EdgeS003G000082P03AtanRatio = q11EdgeS003G000082P03AtanDown := by
  have hBridge1 : q11EdgeS003G000082P03AtanRatio = N3.frac (265314817137500000000) (2218425545265760002231) := rfl
  have hInt2 : 0 < (2218425545265760002231 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (131497190467 : Int) * 2218425545265760002231 ≤ (265314817137500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1274432664319848068123 rfl
  have hInt4 : (265314817137500000000 : Int) * 1099511627776 < ((131497190467 : Int)+1) * 2218425545265760002231 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 943992880945911934107 rfl
  have hBridge5 : (rdn q11EdgeS003G000082P03AtanRatio) = N3.frac (131497190467) 1099511627776 := root129_rdn_cert (131497190467 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G000082P03AtanDown = N3.frac (131497190467) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (131497190467 : Int) * 1099511627776 = (131497190467 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G000082P03AtanRatio) = q11EdgeS003G000082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G000082P03AtanUp_exact : rup q11EdgeS003G000082P03AtanRatio = q11EdgeS003G000082P03AtanUp := by
  have hBridge1 : q11EdgeS003G000082P03AtanRatio = N3.frac (265314817137500000000) (2218425545265760002231) := rfl
  have hInt2 : 0 < (2218425545265760002231 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((131497190468 : Int)-1) * 2218425545265760002231 < (265314817137500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1274432664319848068122 rfl
  have hInt4 : (265314817137500000000 : Int) * 1099511627776 ≤ (131497190468 : Int) * 2218425545265760002231 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 943992880945911934108 rfl
  have hBridge5 : (rup q11EdgeS003G000082P03AtanRatio) = N3.frac (131497190468) 1099511627776 := root129_rup_cert (131497190468 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G000082P03AtanUp = N3.frac (32874297617) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (131497190468 : Int) * 274877906944 = (32874297617 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G000082P03AtanRatio) = q11EdgeS003G000082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G000082P03AtanH0 : Rat := ((8905198944746680609598950853503351311357600825363126214182155376492325811756765355426151258208537416219234914033318994807693 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G000082P03AtanH1 : Rat := ((2446106796456324152417936092700055584851228381842156345825554659064385123752997168302232653036976923 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G000082P03AtanH2 : Rat := ((1212053123076155575051173607245069664327003795993024797717222328638209938813 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G000082P03AtanH3 : Rat := ((143097878990501478837524844377075614961367581665519 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G000082P03AtanH4 : Rat := ((13142560415854490640665135 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G000082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G000082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G000082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G000082P03AtanP1 : Rat := ((17291511100714475678089 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G000082P03AtanP2 : Rat := ((298996356146131938237222416070380736354691921 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G000082P03AtanP3 : Rat := ((5170098811374019256397093599996306236965125056407244744273165018969 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G000082P03AtanP4 : Rat := ((89398820988664570077647675306086746256387853252304956258137344920430925032274070822670241 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G000082P03AtanP5 : Rat := ((1545840705516279670920605883533191852651564839077990645422819972640908120614953918784908144851894830512116049449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G000082P03AtanP6 : Rat := ((26729921719371046746719325934549059802074198055348545972072053282166027145760799770234853499984282399565509947042190225460334129822961 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G000082P03AtanH6_exact : hsum (-q11EdgeS003G000082P03AtanDown ^ 2) 6 0 = q11EdgeS003G000082P03AtanH6 := by
  have hBridge1 : q11EdgeS003G000082P03AtanDown = N3.frac (131497190467) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (131497190467 : Int) * (131497190467 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17291511100714475678089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G000082P03AtanDown * q11EdgeS003G000082P03AtanDown) = N3.frac (17291511100714475678089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P03AtanDown ^ 2) = (q11EdgeS003G000082P03AtanDown * q11EdgeS003G000082P03AtanDown) := pow_two q11EdgeS003G000082P03AtanDown
  have hBridge8 : (q11EdgeS003G000082P03AtanDown ^ 2) = N3.frac (17291511100714475678089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082P03AtanDown ^ 2)) = N3.frac (-17291511100714475678089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17291511100714475678089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G000082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G000082P03AtanH5_exact : hsum (-q11EdgeS003G000082P03AtanDown ^ 2) 5 1 = q11EdgeS003G000082P03AtanH5 := by
  have hBridge1 : q11EdgeS003G000082P03AtanDown = N3.frac (131497190467) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (131497190467 : Int) * (131497190467 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17291511100714475678089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G000082P03AtanDown * q11EdgeS003G000082P03AtanDown) = N3.frac (17291511100714475678089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P03AtanDown ^ 2) = (q11EdgeS003G000082P03AtanDown * q11EdgeS003G000082P03AtanDown) := pow_two q11EdgeS003G000082P03AtanDown
  have hBridge8 : (q11EdgeS003G000082P03AtanDown ^ 2) = N3.frac (17291511100714475678089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082P03AtanDown ^ 2)) = N3.frac (-17291511100714475678089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17291511100714475678089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G000082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-17291511100714475678089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G000082P03AtanDown ^ 2)) * q11EdgeS003G000082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G000082P03AtanDown ^ 2)) * q11EdgeS003G000082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G000082P03AtanDown ^ 2)) * q11EdgeS003G000082P03AtanH6)) = q11EdgeS003G000082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G000082P03AtanDown ^ 2) 5 0 q11EdgeS003G000082P03AtanH6 q11EdgeS003G000082P03AtanH5 q11EdgeS003G000082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_54ba85c8458cce4c : q11EdgeS003G000082P03AtanH4 = N3.frac (13142560415854490640665135) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G000082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P03AtanH4_exact : hsum (-q11EdgeS003G000082P03AtanDown ^ 2) 4 2 = q11EdgeS003G000082P03AtanH4 := by
  have hBridge1 : q11EdgeS003G000082P03AtanDown = N3.frac (131497190467) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (131497190467 : Int) * (131497190467 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17291511100714475678089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G000082P03AtanDown * q11EdgeS003G000082P03AtanDown) = N3.frac (17291511100714475678089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P03AtanDown ^ 2) = (q11EdgeS003G000082P03AtanDown * q11EdgeS003G000082P03AtanDown) := pow_two q11EdgeS003G000082P03AtanDown
  have hBridge8 : (q11EdgeS003G000082P03AtanDown ^ 2) = N3.frac (17291511100714475678089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082P03AtanDown ^ 2)) = N3.frac (-17291511100714475678089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17291511100714475678089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082P03AtanH4 = N3.frac (13142560415854490640665135) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_54ba85c8458cce4c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G000082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-17291511100714475678089 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-17291511100714475678089 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G000082P03AtanDown ^ 2)) * q11EdgeS003G000082P03AtanH5) = N3.frac (-17291511100714475678089) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-17291511100714475678089 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13142560415854490640665135 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G000082P03AtanDown ^ 2)) * q11EdgeS003G000082P03AtanH5)) = N3.frac (13142560415854490640665135) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13142560415854490640665135 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13142560415854490640665135 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G000082P03AtanDown ^ 2)) * q11EdgeS003G000082P03AtanH5)) = q11EdgeS003G000082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G000082P03AtanDown ^ 2) 4 1 q11EdgeS003G000082P03AtanH5 q11EdgeS003G000082P03AtanH4 q11EdgeS003G000082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_bc094d6c56ba0011 : q11EdgeS003G000082P03AtanH3 = N3.frac (143097878990501478837524844377075614961367581665519) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G000082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P03AtanH3_exact : hsum (-q11EdgeS003G000082P03AtanDown ^ 2) 3 3 = q11EdgeS003G000082P03AtanH3 := by
  have hBridge1 : q11EdgeS003G000082P03AtanDown = N3.frac (131497190467) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (131497190467 : Int) * (131497190467 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17291511100714475678089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G000082P03AtanDown * q11EdgeS003G000082P03AtanDown) = N3.frac (17291511100714475678089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P03AtanDown ^ 2) = (q11EdgeS003G000082P03AtanDown * q11EdgeS003G000082P03AtanDown) := pow_two q11EdgeS003G000082P03AtanDown
  have hBridge8 : (q11EdgeS003G000082P03AtanDown ^ 2) = N3.frac (17291511100714475678089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082P03AtanDown ^ 2)) = N3.frac (-17291511100714475678089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17291511100714475678089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082P03AtanH3 = N3.frac (143097878990501478837524844377075614961367581665519) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bc094d6c56ba0011
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G000082P03AtanH4 = N3.frac (13142560415854490640665135) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_54ba85c8458cce4c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-17291511100714475678089 : Int) * (13142560415854490640665135 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-227254729322558580662850580262343426367105727015 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G000082P03AtanDown ^ 2)) * q11EdgeS003G000082P03AtanH4) = N3.frac (-227254729322558580662850580262343426367105727015) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-227254729322558580662850580262343426367105727015 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143097878990501478837524844377075614961367581665519 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G000082P03AtanDown ^ 2)) * q11EdgeS003G000082P03AtanH4)) = N3.frac (143097878990501478837524844377075614961367581665519) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143097878990501478837524844377075614961367581665519 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143097878990501478837524844377075614961367581665519 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G000082P03AtanDown ^ 2)) * q11EdgeS003G000082P03AtanH4)) = q11EdgeS003G000082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G000082P03AtanDown ^ 2) 3 2 q11EdgeS003G000082P03AtanH4 q11EdgeS003G000082P03AtanH3 q11EdgeS003G000082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_48e0cad96aaea581 : q11EdgeS003G000082P03AtanH2 = N3.frac (1212053123076155575051173607245069664327003795993024797717222328638209938813) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G000082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P03AtanH2_exact : hsum (-q11EdgeS003G000082P03AtanDown ^ 2) 2 4 = q11EdgeS003G000082P03AtanH2 := by
  have hBridge1 : q11EdgeS003G000082P03AtanDown = N3.frac (131497190467) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (131497190467 : Int) * (131497190467 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17291511100714475678089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G000082P03AtanDown * q11EdgeS003G000082P03AtanDown) = N3.frac (17291511100714475678089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P03AtanDown ^ 2) = (q11EdgeS003G000082P03AtanDown * q11EdgeS003G000082P03AtanDown) := pow_two q11EdgeS003G000082P03AtanDown
  have hBridge8 : (q11EdgeS003G000082P03AtanDown ^ 2) = N3.frac (17291511100714475678089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082P03AtanDown ^ 2)) = N3.frac (-17291511100714475678089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17291511100714475678089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082P03AtanH2 = N3.frac (1212053123076155575051173607245069664327003795993024797717222328638209938813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_48e0cad96aaea581
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G000082P03AtanH3 = N3.frac (143097878990501478837524844377075614961367581665519) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bc094d6c56ba0011
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-17291511100714475678089 : Int) * (143097878990501478837524844377075614961367581665519 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2474378563052953070010312153954573428288508908355828052210153771515113191 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G000082P03AtanDown ^ 2)) * q11EdgeS003G000082P03AtanH3) = N3.frac (-2474378563052953070010312153954573428288508908355828052210153771515113191) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2474378563052953070010312153954573428288508908355828052210153771515113191 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1212053123076155575051173607245069664327003795993024797717222328638209938813 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G000082P03AtanDown ^ 2)) * q11EdgeS003G000082P03AtanH3)) = N3.frac (1212053123076155575051173607245069664327003795993024797717222328638209938813) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1212053123076155575051173607245069664327003795993024797717222328638209938813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1212053123076155575051173607245069664327003795993024797717222328638209938813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G000082P03AtanDown ^ 2)) * q11EdgeS003G000082P03AtanH3)) = q11EdgeS003G000082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G000082P03AtanDown ^ 2) 2 3 q11EdgeS003G000082P03AtanH3 q11EdgeS003G000082P03AtanH2 q11EdgeS003G000082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9fe148fb6e2bc300 : q11EdgeS003G000082P03AtanH1 = N3.frac (2446106796456324152417936092700055584851228381842156345825554659064385123752997168302232653036976923) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G000082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P03AtanH1_exact : hsum (-q11EdgeS003G000082P03AtanDown ^ 2) 1 5 = q11EdgeS003G000082P03AtanH1 := by
  have hBridge1 : q11EdgeS003G000082P03AtanDown = N3.frac (131497190467) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (131497190467 : Int) * (131497190467 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17291511100714475678089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G000082P03AtanDown * q11EdgeS003G000082P03AtanDown) = N3.frac (17291511100714475678089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P03AtanDown ^ 2) = (q11EdgeS003G000082P03AtanDown * q11EdgeS003G000082P03AtanDown) := pow_two q11EdgeS003G000082P03AtanDown
  have hBridge8 : (q11EdgeS003G000082P03AtanDown ^ 2) = N3.frac (17291511100714475678089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082P03AtanDown ^ 2)) = N3.frac (-17291511100714475678089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17291511100714475678089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082P03AtanH1 = N3.frac (2446106796456324152417936092700055584851228381842156345825554659064385123752997168302232653036976923) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9fe148fb6e2bc300
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G000082P03AtanH2 = N3.frac (1212053123076155575051173607245069664327003795993024797717222328638209938813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_48e0cad96aaea581
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-17291511100714475678089 : Int) * (1212053123076155575051173607245069664327003795993024797717222328638209938813 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-20958230032326992748313977925777107514895341479777603463278397970278659523642666974288557374768357 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G000082P03AtanDown ^ 2)) * q11EdgeS003G000082P03AtanH2) = N3.frac (-20958230032326992748313977925777107514895341479777603463278397970278659523642666974288557374768357) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-20958230032326992748313977925777107514895341479777603463278397970278659523642666974288557374768357 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2446106796456324152417936092700055584851228381842156345825554659064385123752997168302232653036976923 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G000082P03AtanDown ^ 2)) * q11EdgeS003G000082P03AtanH2)) = N3.frac (2446106796456324152417936092700055584851228381842156345825554659064385123752997168302232653036976923) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2446106796456324152417936092700055584851228381842156345825554659064385123752997168302232653036976923 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2446106796456324152417936092700055584851228381842156345825554659064385123752997168302232653036976923 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G000082P03AtanDown ^ 2)) * q11EdgeS003G000082P03AtanH2)) = q11EdgeS003G000082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G000082P03AtanDown ^ 2) 1 4 q11EdgeS003G000082P03AtanH2 q11EdgeS003G000082P03AtanH1 q11EdgeS003G000082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5c924c37ae11986a : q11EdgeS003G000082P03AtanH0 = N3.frac (8905198944746680609598950853503351311357600825363126214182155376492325811756765355426151258208537416219234914033318994807693) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G000082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P03AtanH0_exact : hsum (-q11EdgeS003G000082P03AtanDown ^ 2) 0 6 = q11EdgeS003G000082P03AtanH0 := by
  have hBridge1 : q11EdgeS003G000082P03AtanDown = N3.frac (131497190467) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (131497190467 : Int) * (131497190467 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17291511100714475678089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G000082P03AtanDown * q11EdgeS003G000082P03AtanDown) = N3.frac (17291511100714475678089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P03AtanDown ^ 2) = (q11EdgeS003G000082P03AtanDown * q11EdgeS003G000082P03AtanDown) := pow_two q11EdgeS003G000082P03AtanDown
  have hBridge8 : (q11EdgeS003G000082P03AtanDown ^ 2) = N3.frac (17291511100714475678089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082P03AtanDown ^ 2)) = N3.frac (-17291511100714475678089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17291511100714475678089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082P03AtanH0 = N3.frac (8905198944746680609598950853503351311357600825363126214182155376492325811756765355426151258208537416219234914033318994807693) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5c924c37ae11986a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G000082P03AtanH1 = N3.frac (2446106796456324152417936092700055584851228381842156345825554659064385123752997168302232653036976923) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9fe148fb6e2bc300
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-17291511100714475678089 : Int) * (2446106796456324152417936092700055584851228381842156345825554659064385123752997168302232653036976923 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-42296882824457653558809077487084833194829746790133257776079293921018198531589383965569890907140169706169576852251069740147 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G000082P03AtanDown ^ 2)) * q11EdgeS003G000082P03AtanH1) = N3.frac (-42296882824457653558809077487084833194829746790133257776079293921018198531589383965569890907140169706169576852251069740147) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-42296882824457653558809077487084833194829746790133257776079293921018198531589383965569890907140169706169576852251069740147 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8905198944746680609598950853503351311357600825363126214182155376492325811756765355426151258208537416219234914033318994807693 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G000082P03AtanDown ^ 2)) * q11EdgeS003G000082P03AtanH1)) = N3.frac (8905198944746680609598950853503351311357600825363126214182155376492325811756765355426151258208537416219234914033318994807693) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8905198944746680609598950853503351311357600825363126214182155376492325811756765355426151258208537416219234914033318994807693 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8905198944746680609598950853503351311357600825363126214182155376492325811756765355426151258208537416219234914033318994807693 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G000082P03AtanDown ^ 2)) * q11EdgeS003G000082P03AtanH1)) = q11EdgeS003G000082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G000082P03AtanDown ^ 2) 0 5 q11EdgeS003G000082P03AtanH1 q11EdgeS003G000082P03AtanH0 q11EdgeS003G000082P03AtanH1_exact hBridge33
theorem q11EdgeS003G000082P03AtanP0_exact : (q11EdgeS003G000082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G000082P03AtanP0 := by
  have hBridge1 : q11EdgeS003G000082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G000082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f3703481da25ed59 : q11EdgeS003G000082P03AtanP1 = N3.frac (17291511100714475678089) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G000082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P03AtanP1_exact : (q11EdgeS003G000082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G000082P03AtanP1 := by
  have hBridge1 : q11EdgeS003G000082P03AtanP1 = N3.frac (17291511100714475678089) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f3703481da25ed59
  have hBridge2 : q11EdgeS003G000082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G000082P03AtanDown = N3.frac (131497190467) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (131497190467 : Int) * (131497190467 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17291511100714475678089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G000082P03AtanDown * q11EdgeS003G000082P03AtanDown) = N3.frac (17291511100714475678089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P03AtanDown ^ 2) = (q11EdgeS003G000082P03AtanDown * q11EdgeS003G000082P03AtanDown) := pow_two q11EdgeS003G000082P03AtanDown
  have hBridge10 : (q11EdgeS003G000082P03AtanDown ^ 2) = N3.frac (17291511100714475678089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (17291511100714475678089 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17291511100714475678089 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082P03AtanP0 * (q11EdgeS003G000082P03AtanDown ^ 2)) = N3.frac (17291511100714475678089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17291511100714475678089 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (17291511100714475678089 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G000082P03AtanP0 * (q11EdgeS003G000082P03AtanDown ^ 2)) = q11EdgeS003G000082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P03AtanDown ^ 2) 0 q11EdgeS003G000082P03AtanP0 q11EdgeS003G000082P03AtanP1 q11EdgeS003G000082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_72bd33679dc545e9 : q11EdgeS003G000082P03AtanP2 = N3.frac (298996356146131938237222416070380736354691921) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G000082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P03AtanP2_exact : (q11EdgeS003G000082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G000082P03AtanP2 := by
  have hBridge1 : q11EdgeS003G000082P03AtanP2 = N3.frac (298996356146131938237222416070380736354691921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_72bd33679dc545e9
  have hBridge2 : q11EdgeS003G000082P03AtanP1 = N3.frac (17291511100714475678089) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f3703481da25ed59
  have hBridge3 : q11EdgeS003G000082P03AtanDown = N3.frac (131497190467) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (131497190467 : Int) * (131497190467 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17291511100714475678089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G000082P03AtanDown * q11EdgeS003G000082P03AtanDown) = N3.frac (17291511100714475678089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P03AtanDown ^ 2) = (q11EdgeS003G000082P03AtanDown * q11EdgeS003G000082P03AtanDown) := pow_two q11EdgeS003G000082P03AtanDown
  have hBridge10 : (q11EdgeS003G000082P03AtanDown ^ 2) = N3.frac (17291511100714475678089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17291511100714475678089 : Int) * (17291511100714475678089 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (298996356146131938237222416070380736354691921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082P03AtanP1 * (q11EdgeS003G000082P03AtanDown ^ 2)) = N3.frac (298996356146131938237222416070380736354691921) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (298996356146131938237222416070380736354691921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (298996356146131938237222416070380736354691921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G000082P03AtanP1 * (q11EdgeS003G000082P03AtanDown ^ 2)) = q11EdgeS003G000082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P03AtanDown ^ 2) 1 q11EdgeS003G000082P03AtanP1 q11EdgeS003G000082P03AtanP2 q11EdgeS003G000082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9f76c4d07354549c : q11EdgeS003G000082P03AtanP3 = N3.frac (5170098811374019256397093599996306236965125056407244744273165018969) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G000082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P03AtanP3_exact : (q11EdgeS003G000082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G000082P03AtanP3 := by
  have hBridge1 : q11EdgeS003G000082P03AtanP3 = N3.frac (5170098811374019256397093599996306236965125056407244744273165018969) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9f76c4d07354549c
  have hBridge2 : q11EdgeS003G000082P03AtanP2 = N3.frac (298996356146131938237222416070380736354691921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_72bd33679dc545e9
  have hBridge3 : q11EdgeS003G000082P03AtanDown = N3.frac (131497190467) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (131497190467 : Int) * (131497190467 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17291511100714475678089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G000082P03AtanDown * q11EdgeS003G000082P03AtanDown) = N3.frac (17291511100714475678089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P03AtanDown ^ 2) = (q11EdgeS003G000082P03AtanDown * q11EdgeS003G000082P03AtanDown) := pow_two q11EdgeS003G000082P03AtanDown
  have hBridge10 : (q11EdgeS003G000082P03AtanDown ^ 2) = N3.frac (17291511100714475678089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (298996356146131938237222416070380736354691921 : Int) * (17291511100714475678089 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (5170098811374019256397093599996306236965125056407244744273165018969 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082P03AtanP2 * (q11EdgeS003G000082P03AtanDown ^ 2)) = N3.frac (5170098811374019256397093599996306236965125056407244744273165018969) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5170098811374019256397093599996306236965125056407244744273165018969 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (5170098811374019256397093599996306236965125056407244744273165018969 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G000082P03AtanP2 * (q11EdgeS003G000082P03AtanDown ^ 2)) = q11EdgeS003G000082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P03AtanDown ^ 2) 2 q11EdgeS003G000082P03AtanP2 q11EdgeS003G000082P03AtanP3 q11EdgeS003G000082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_31b3ed0e225aeba5 : q11EdgeS003G000082P03AtanP4 = N3.frac (89398820988664570077647675306086746256387853252304956258137344920430925032274070822670241) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G000082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P03AtanP4_exact : (q11EdgeS003G000082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G000082P03AtanP4 := by
  have hBridge1 : q11EdgeS003G000082P03AtanP4 = N3.frac (89398820988664570077647675306086746256387853252304956258137344920430925032274070822670241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_31b3ed0e225aeba5
  have hBridge2 : q11EdgeS003G000082P03AtanP3 = N3.frac (5170098811374019256397093599996306236965125056407244744273165018969) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9f76c4d07354549c
  have hBridge3 : q11EdgeS003G000082P03AtanDown = N3.frac (131497190467) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (131497190467 : Int) * (131497190467 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17291511100714475678089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G000082P03AtanDown * q11EdgeS003G000082P03AtanDown) = N3.frac (17291511100714475678089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P03AtanDown ^ 2) = (q11EdgeS003G000082P03AtanDown * q11EdgeS003G000082P03AtanDown) := pow_two q11EdgeS003G000082P03AtanDown
  have hBridge10 : (q11EdgeS003G000082P03AtanDown ^ 2) = N3.frac (17291511100714475678089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5170098811374019256397093599996306236965125056407244744273165018969 : Int) * (17291511100714475678089 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (89398820988664570077647675306086746256387853252304956258137344920430925032274070822670241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082P03AtanP3 * (q11EdgeS003G000082P03AtanDown ^ 2)) = N3.frac (89398820988664570077647675306086746256387853252304956258137344920430925032274070822670241) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (89398820988664570077647675306086746256387853252304956258137344920430925032274070822670241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (89398820988664570077647675306086746256387853252304956258137344920430925032274070822670241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G000082P03AtanP3 * (q11EdgeS003G000082P03AtanDown ^ 2)) = q11EdgeS003G000082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P03AtanDown ^ 2) 3 q11EdgeS003G000082P03AtanP3 q11EdgeS003G000082P03AtanP4 q11EdgeS003G000082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5c093089d30b04ad : q11EdgeS003G000082P03AtanP5 = N3.frac (1545840705516279670920605883533191852651564839077990645422819972640908120614953918784908144851894830512116049449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G000082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P03AtanP5_exact : (q11EdgeS003G000082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G000082P03AtanP5 := by
  have hBridge1 : q11EdgeS003G000082P03AtanP5 = N3.frac (1545840705516279670920605883533191852651564839077990645422819972640908120614953918784908144851894830512116049449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5c093089d30b04ad
  have hBridge2 : q11EdgeS003G000082P03AtanP4 = N3.frac (89398820988664570077647675306086746256387853252304956258137344920430925032274070822670241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_31b3ed0e225aeba5
  have hBridge3 : q11EdgeS003G000082P03AtanDown = N3.frac (131497190467) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (131497190467 : Int) * (131497190467 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17291511100714475678089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G000082P03AtanDown * q11EdgeS003G000082P03AtanDown) = N3.frac (17291511100714475678089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P03AtanDown ^ 2) = (q11EdgeS003G000082P03AtanDown * q11EdgeS003G000082P03AtanDown) := pow_two q11EdgeS003G000082P03AtanDown
  have hBridge10 : (q11EdgeS003G000082P03AtanDown ^ 2) = N3.frac (17291511100714475678089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (89398820988664570077647675306086746256387853252304956258137344920430925032274070822670241 : Int) * (17291511100714475678089 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1545840705516279670920605883533191852651564839077990645422819972640908120614953918784908144851894830512116049449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082P03AtanP4 * (q11EdgeS003G000082P03AtanDown ^ 2)) = N3.frac (1545840705516279670920605883533191852651564839077990645422819972640908120614953918784908144851894830512116049449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1545840705516279670920605883533191852651564839077990645422819972640908120614953918784908144851894830512116049449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1545840705516279670920605883533191852651564839077990645422819972640908120614953918784908144851894830512116049449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G000082P03AtanP4 * (q11EdgeS003G000082P03AtanDown ^ 2)) = q11EdgeS003G000082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P03AtanDown ^ 2) 4 q11EdgeS003G000082P03AtanP4 q11EdgeS003G000082P03AtanP5 q11EdgeS003G000082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_19c7f41d0233c6f0 : q11EdgeS003G000082P03AtanP6 = N3.frac (26729921719371046746719325934549059802074198055348545972072053282166027145760799770234853499984282399565509947042190225460334129822961) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G000082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P03AtanP6_exact : (q11EdgeS003G000082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G000082P03AtanP6 := by
  have hBridge1 : q11EdgeS003G000082P03AtanP6 = N3.frac (26729921719371046746719325934549059802074198055348545972072053282166027145760799770234853499984282399565509947042190225460334129822961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_19c7f41d0233c6f0
  have hBridge2 : q11EdgeS003G000082P03AtanP5 = N3.frac (1545840705516279670920605883533191852651564839077990645422819972640908120614953918784908144851894830512116049449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5c093089d30b04ad
  have hBridge3 : q11EdgeS003G000082P03AtanDown = N3.frac (131497190467) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (131497190467 : Int) * (131497190467 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17291511100714475678089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G000082P03AtanDown * q11EdgeS003G000082P03AtanDown) = N3.frac (17291511100714475678089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P03AtanDown ^ 2) = (q11EdgeS003G000082P03AtanDown * q11EdgeS003G000082P03AtanDown) := pow_two q11EdgeS003G000082P03AtanDown
  have hBridge10 : (q11EdgeS003G000082P03AtanDown ^ 2) = N3.frac (17291511100714475678089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1545840705516279670920605883533191852651564839077990645422819972640908120614953918784908144851894830512116049449 : Int) * (17291511100714475678089 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (26729921719371046746719325934549059802074198055348545972072053282166027145760799770234853499984282399565509947042190225460334129822961 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082P03AtanP5 * (q11EdgeS003G000082P03AtanDown ^ 2)) = N3.frac (26729921719371046746719325934549059802074198055348545972072053282166027145760799770234853499984282399565509947042190225460334129822961) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26729921719371046746719325934549059802074198055348545972072053282166027145760799770234853499984282399565509947042190225460334129822961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (26729921719371046746719325934549059802074198055348545972072053282166027145760799770234853499984282399565509947042190225460334129822961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G000082P03AtanP5 * (q11EdgeS003G000082P03AtanDown ^ 2)) = q11EdgeS003G000082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P03AtanDown ^ 2) 5 q11EdgeS003G000082P03AtanP5 q11EdgeS003G000082P03AtanP6 q11EdgeS003G000082P03AtanP5_exact hBridge19
def q11EdgeS003G000082P03AtanSeries : QI := ⟨((18403613566564927797128659155562349728284168755916887320795062596522387019589730264075335040523417552501558564377730749757149530989766386016729381111631186210773 : Rat) / (45045 * 2 ^ 520)), ((18403613566729905284157618958801398463035152318072698354444824831904121921495987950912177788676667879924357834334544886770196108819631908463874860833968932802603 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G000082P03AtanShifted : QI := ⟨((18403613566564927797128659155562349728284168755916887320795062596522387019589730264075335040523417552501558564377730749757149530989766386016729381111631186210773 : Rat) / (45045 * 2 ^ 520)), ((18403613566729905284157618958801398463035152318072698354444824831904121921495987950912177788676667879924357834334544886770196108819631908463874860833968932802603 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G000082P03AtanPositive : QI := ⟨((4281253523938980770192637187204827920164055196856348798164225913578539660056453499792958032865083750053416796887220443276840381421650095143740035767145395353305538786517093057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4281253523942127466050677459531116277350933074394884191446725541991151104192533129750812775485430179298267928660040004054226614917294448258303994499673239537097147458867655999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS003G000082P03AtanValue : QI := ⟨((199529156669 : Rat) / 137438953472), ((798116626677 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_ba1a45c79dd58773 : q11EdgeS003G000082P03AtanSeries.lo = N3.frac (18403613566564927797128659155562349728284168755916887320795062596522387019589730264075335040523417552501558564377730749757149530989766386016729381111631186210773) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G000082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b105a564f28862a7 : q11EdgeS003G000082P03AtanSeries.hi = N3.frac (18403613566729905284157618958801398463035152318072698354444824831904121921495987950912177788676667879924357834334544886770196108819631908463874860833968932802603) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G000082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P03AtanSeries_exact : atser q11EdgeS003G000082P03AtanRatio = q11EdgeS003G000082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G000082P03AtanRatio q11EdgeS003G000082P03AtanDown q11EdgeS003G000082P03AtanUp q11EdgeS003G000082P03AtanH0 q11EdgeS003G000082P03AtanP6 q11EdgeS003G000082P03AtanSeries
    q11EdgeS003G000082P03AtanDown_exact q11EdgeS003G000082P03AtanUp_exact q11EdgeS003G000082P03AtanH0_exact q11EdgeS003G000082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082P03AtanDown = N3.frac (131497190467) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G000082P03AtanUp = N3.frac (32874297617) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G000082P03AtanH0 = N3.frac (8905198944746680609598950853503351311357600825363126214182155376492325811756765355426151258208537416219234914033318994807693) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5c924c37ae11986a
  have hBridge7 : q11EdgeS003G000082P03AtanP6 = N3.frac (26729921719371046746719325934549059802074198055348545972072053282166027145760799770234853499984282399565509947042190225460334129822961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_19c7f41d0233c6f0
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (131497190467 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 131497190467 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G000082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (131497190467 : Int) * (8905198944746680609598950853503351311357600825363126214182155376492325811756765355426151258208537416219234914033318994807693 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (1171008641783881669186448908866502401612404656080931412224871522175199461632399761818299563953399741826076788519655719044396190457862631 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G000082P03AtanDown * q11EdgeS003G000082P03AtanH0) = N3.frac (1171008641783881669186448908866502401612404656080931412224871522175199461632399761818299563953399741826076788519655719044396190457862631) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (131497190467 : Int) * (26729921719371046746719325934549059802074198055348545972072053282166027145760799770234853499984282399565509947042190225460334129822961 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3514909607500134657498511909805250492549124143350448757761064453092758565902800259008822368009274764201981659550189971362203229822790607606912787 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G000082P03AtanDown * q11EdgeS003G000082P03AtanP6) = N3.frac (3514909607500134657498511909805250492549124143350448757761064453092758565902800259008822368009274764201981659550189971362203229822790607606912787) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3514909607500134657498511909805250492549124143350448757761064453092758565902800259008822368009274764201981659550189971362203229822790607606912787 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (3514909607500134657498511909805250492549124143350448757761064453092758565902800259008822368009274764201981659550189971362203229822790607606912787 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G000082P03AtanDown * q11EdgeS003G000082P03AtanP6) / (13 : Rat)) = N3.frac (3514909607500134657498511909805250492549124143350448757761064453092758565902800259008822368009274764201981659550189971362203229822790607606912787) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((1171008641783881669186448908866502401612404656080931412224871522175199461632399761818299563953399741826076788519655719044396190457862631 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (3514909607500134657498511909805250492549124143350448757761064453092758565902800259008822368009274764201981659550189971362203229822790607606912787 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (18403613566564927797128659155562349728284168755916887320795062596522387019589730264075335040523417552501558564377730749757149530989766386016729381111631186210773 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G000082P03AtanDown * q11EdgeS003G000082P03AtanH0) - ((q11EdgeS003G000082P03AtanDown * q11EdgeS003G000082P03AtanP6) / (13 : Rat))) = N3.frac (18403613566564927797128659155562349728284168755916887320795062596522387019589730264075335040523417552501558564377730749757149530989766386016729381111631186210773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((1171008641783881669186448908866502401612404656080931412224871522175199461632399761818299563953399741826076788519655719044396190457862631 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (3514909607500134657498511909805250492549124143350448757761064453092758565902800259008822368009274764201981659550189971362203229822790607606912787 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (18403613566589286120708635088738814415819119141830252751108481206413671196249663080937041446318348691511862838493650482657832347491306454399401320022347091824683 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G000082P03AtanDown * q11EdgeS003G000082P03AtanH0) + ((q11EdgeS003G000082P03AtanDown * q11EdgeS003G000082P03AtanP6) / (13 : Rat))) = N3.frac (18403613566589286120708635088738814415819119141830252751108481206413671196249663080937041446318348691511862838493650482657832347491306454399401320022347091824683) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((32874297617 : Int) * 1099511627776 - (131497190467 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G000082P03AtanUp - q11EdgeS003G000082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((18403613566589286120708635088738814415819119141830252751108481206413671196249663080937041446318348691511862838493650482657832347491306454399401320022347091824683 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (18403613566729905284157618958801398463035152318072698354444824831904121921495987950912177788676667879924357834334544886770196108819631908463874860833968932802603 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G000082P03AtanDown * q11EdgeS003G000082P03AtanH0) + ((q11EdgeS003G000082P03AtanDown * q11EdgeS003G000082P03AtanP6) / (13 : Rat))) + (q11EdgeS003G000082P03AtanUp - q11EdgeS003G000082P03AtanDown)) = N3.frac (18403613566729905284157618958801398463035152318072698354444824831904121921495987950912177788676667879924357834334544886770196108819631908463874860833968932802603) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G000082P03AtanSeries.lo = N3.frac (18403613566564927797128659155562349728284168755916887320795062596522387019589730264075335040523417552501558564377730749757149530989766386016729381111631186210773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ba1a45c79dd58773
  have hBridge52 : q11EdgeS003G000082P03AtanSeries.hi = N3.frac (18403613566729905284157618958801398463035152318072698354444824831904121921495987950912177788676667879924357834334544886770196108819631908463874860833968932802603) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b105a564f28862a7
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (18403613566564927797128659155562349728284168755916887320795062596522387019589730264075335040523417552501558564377730749757149530989766386016729381111631186210773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (18403613566564927797128659155562349728284168755916887320795062596522387019589730264075335040523417552501558564377730749757149530989766386016729381111631186210773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G000082P03AtanDown * q11EdgeS003G000082P03AtanH0) - ((q11EdgeS003G000082P03AtanDown * q11EdgeS003G000082P03AtanP6) / (13 : Rat))) = q11EdgeS003G000082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (18403613566729905284157618958801398463035152318072698354444824831904121921495987950912177788676667879924357834334544886770196108819631908463874860833968932802603 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (18403613566729905284157618958801398463035152318072698354444824831904121921495987950912177788676667879924357834334544886770196108819631908463874860833968932802603 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G000082P03AtanDown * q11EdgeS003G000082P03AtanH0) + ((q11EdgeS003G000082P03AtanDown * q11EdgeS003G000082P03AtanP6) / (13 : Rat))) + (q11EdgeS003G000082P03AtanUp - q11EdgeS003G000082P03AtanDown)) = q11EdgeS003G000082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_2f7b1dc424b9d5d3 : q11EdgeS003G000082P03AtanShifted.lo = N3.frac (18403613566564927797128659155562349728284168755916887320795062596522387019589730264075335040523417552501558564377730749757149530989766386016729381111631186210773) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G000082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_85d42f721014feb6 : q11EdgeS003G000082P03AtanShifted.hi = N3.frac (18403613566729905284157618958801398463035152318072698354444824831904121921495987950912177788676667879924357834334544886770196108819631908463874860833968932802603) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G000082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P03AtanShifted_exact : atanS q11EdgeS003G000082P03AtanReduced = q11EdgeS003G000082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G000082P03AtanReduced q11EdgeS003G000082P03AtanRatio q11EdgeS003G000082P03AtanIndex q11EdgeS003G000082P03AtanSeries q11EdgeS003G000082P03AtanShifted
    q11EdgeS003G000082P03AtanIndex_exact q11EdgeS003G000082P03AtanRatio_exact q11EdgeS003G000082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082P03AtanSeries.lo = N3.frac (18403613566564927797128659155562349728284168755916887320795062596522387019589730264075335040523417552501558564377730749757149530989766386016729381111631186210773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ba1a45c79dd58773
  have hBridge5 : q11EdgeS003G000082P03AtanSeries.hi = N3.frac (18403613566729905284157618958801398463035152318072698354444824831904121921495987950912177788676667879924357834334544886770196108819631908463874860833968932802603) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b105a564f28862a7
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (18403613566564927797128659155562349728284168755916887320795062596522387019589730264075335040523417552501558564377730749757149530989766386016729381111631186210773 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (18403613566564927797128659155562349728284168755916887320795062596522387019589730264075335040523417552501558564377730749757149530989766386016729381111631186210773 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G000082P03AtanSeries.lo) = N3.frac (18403613566564927797128659155562349728284168755916887320795062596522387019589730264075335040523417552501558564377730749757149530989766386016729381111631186210773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (18403613566729905284157618958801398463035152318072698354444824831904121921495987950912177788676667879924357834334544886770196108819631908463874860833968932802603 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (18403613566729905284157618958801398463035152318072698354444824831904121921495987950912177788676667879924357834334544886770196108819631908463874860833968932802603 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G000082P03AtanSeries.hi) = N3.frac (18403613566729905284157618958801398463035152318072698354444824831904121921495987950912177788676667879924357834334544886770196108819631908463874860833968932802603) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G000082P03AtanShifted.lo = N3.frac (18403613566564927797128659155562349728284168755916887320795062596522387019589730264075335040523417552501558564377730749757149530989766386016729381111631186210773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2f7b1dc424b9d5d3
  have hBridge17 : q11EdgeS003G000082P03AtanShifted.hi = N3.frac (18403613566729905284157618958801398463035152318072698354444824831904121921495987950912177788676667879924357834334544886770196108819631908463874860833968932802603) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_85d42f721014feb6
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (18403613566564927797128659155562349728284168755916887320795062596522387019589730264075335040523417552501558564377730749757149530989766386016729381111631186210773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (18403613566564927797128659155562349728284168755916887320795062596522387019589730264075335040523417552501558564377730749757149530989766386016729381111631186210773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G000082P03AtanSeries.lo) = q11EdgeS003G000082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (18403613566729905284157618958801398463035152318072698354444824831904121921495987950912177788676667879924357834334544886770196108819631908463874860833968932802603 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (18403613566729905284157618958801398463035152318072698354444824831904121921495987950912177788676667879924357834334544886770196108819631908463874860833968932802603 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G000082P03AtanSeries.hi) = q11EdgeS003G000082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G000082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_be5f3eeff5adbce8 : q11EdgeS003G000082P03AtanPositive.lo = N3.frac (4281253523938980770192637187204827920164055196856348798164225913578539660056453499792958032865083750053416796887220443276840381421650095143740035767145395353305538786517093057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G000082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bfb42c40fd50c8ae : q11EdgeS003G000082P03AtanPositive.hi = N3.frac (4281253523942127466050677459531116277350933074394884191446725541991151104192533129750812775485430179298267928660040004054226614917294448258303994499673239537097147458867655999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G000082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P03AtanPositive_exact : atanP q11EdgeS003G000082P03AtanMagnitude = q11EdgeS003G000082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G000082P03AtanMagnitude q11EdgeS003G000082P03AtanReduced q11EdgeS003G000082P03AtanShifted q11EdgeS003G000082P03AtanPositive
    q11EdgeS003G000082P03AtanReduced_exact q11EdgeS003G000082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082P03AtanMagnitude = N3.frac (2218425545265760002231) (265314817137500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (265314817137500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 265314817137499999999 rfl
  have hInt7 : (1 : Int) * 265314817137500000000 < (2218425545265760002231 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1953110728128260002230 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G000082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G000082P03AtanShifted.lo = N3.frac (18403613566564927797128659155562349728284168755916887320795062596522387019589730264075335040523417552501558564377730749757149530989766386016729381111631186210773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2f7b1dc424b9d5d3
  have hBridge24 : q11EdgeS003G000082P03AtanShifted.hi = N3.frac (18403613566729905284157618958801398463035152318072698354444824831904121921495987950912177788676667879924357834334544886770196108819631908463874860833968932802603) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_85d42f721014feb6
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (18403613566729905284157618958801398463035152318072698354444824831904121921495987950912177788676667879924357834334544886770196108819631908463874860833968932802603 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4281253523938980770192637187204827920164055196856348798164225913578539660056453499792958032865083750053416796887220443276840381421650095143740035767145395353305538786517093057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G000082P03AtanShifted.hi) = N3.frac (4281253523938980770192637187204827920164055196856348798164225913578539660056453499792958032865083750053416796887220443276840381421650095143740035767145395353305538786517093057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (18403613566564927797128659155562349728284168755916887320795062596522387019589730264075335040523417552501558564377730749757149530989766386016729381111631186210773 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4281253523942127466050677459531116277350933074394884191446725541991151104192533129750812775485430179298267928660040004054226614917294448258303994499673239537097147458867655999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G000082P03AtanShifted.lo) = N3.frac (4281253523942127466050677459531116277350933074394884191446725541991151104192533129750812775485430179298267928660040004054226614917294448258303994499673239537097147458867655999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G000082P03AtanPositive.lo = N3.frac (4281253523938980770192637187204827920164055196856348798164225913578539660056453499792958032865083750053416796887220443276840381421650095143740035767145395353305538786517093057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_be5f3eeff5adbce8
  have hBridge46 : q11EdgeS003G000082P03AtanPositive.hi = N3.frac (4281253523942127466050677459531116277350933074394884191446725541991151104192533129750812775485430179298267928660040004054226614917294448258303994499673239537097147458867655999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bfb42c40fd50c8ae
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4281253523938980770192637187204827920164055196856348798164225913578539660056453499792958032865083750053416796887220443276840381421650095143740035767145395353305538786517093057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4281253523938980770192637187204827920164055196856348798164225913578539660056453499792958032865083750053416796887220443276840381421650095143740035767145395353305538786517093057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G000082P03AtanShifted.hi) = q11EdgeS003G000082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4281253523942127466050677459531116277350933074394884191446725541991151104192533129750812775485430179298267928660040004054226614917294448258303994499673239537097147458867655999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4281253523942127466050677459531116277350933074394884191446725541991151104192533129750812775485430179298267928660040004054226614917294448258303994499673239537097147458867655999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G000082P03AtanShifted.lo) = q11EdgeS003G000082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G000082P03AtanValue_exact : atanI q11EdgeS003G000082P03AtanArgument = q11EdgeS003G000082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G000082P03AtanArgument q11EdgeS003G000082P03AtanMagnitude q11EdgeS003G000082P03AtanPositive q11EdgeS003G000082P03AtanValue
    q11EdgeS003G000082P03AtanMagnitude_exact q11EdgeS003G000082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082P03AtanArgument = N3.frac (2218425545265760002231) (265314817137500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (265314817137500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 265314817137499999999 rfl
  have hInt7 : (0 : Int) * 265314817137500000000 ≤ (2218425545265760002231 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2218425545265760002231 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G000082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G000082P03AtanPositive.lo = N3.frac (4281253523938980770192637187204827920164055196856348798164225913578539660056453499792958032865083750053416796887220443276840381421650095143740035767145395353305538786517093057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_be5f3eeff5adbce8
  have hBridge10 : q11EdgeS003G000082P03AtanPositive.hi = N3.frac (4281253523942127466050677459531116277350933074394884191446725541991151104192533129750812775485430179298267928660040004054226614917294448258303994499673239537097147458867655999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bfb42c40fd50c8ae
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1596233253352 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4281253523938980770192637187204827920164055196856348798164225913578539660056453499792958032865083750053416796887220443276840381421650095143740035767145395353305538786517093057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1758818797209612974883692006652551699771667038627006964826349969028355458188252206370768263996923840999219045171974223894715205713443768315290969158093256640112748749737951232 rfl
  have hInt13 : (4281253523938980770192637187204827920164055196856348798164225913578539660056453499792958032865083750053416796887220443276840381421650095143740035767145395353305538786517093057 : Int) * 1099511627776 < ((1596233253352 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1190178801444021235811190591219432376460305780653190104019147224489451478992719100123569762179483214178014768558544644077488620708744382286452701347175581759887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS003G000082P03AtanPositive.lo) = N3.frac (1596233253352) 1099511627776 := root129_rdn_cert (1596233253352 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1596233253354 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4281253523942127466050677459531116277350933074394884191446725541991151104192533129750812775485430179298267928660040004054226614917294448258303994499673239537097147458867655999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2269649883545835607028447215681570983258732654376312146046400684577552507123883235335056233855995148150693134918756917372048678268009296177727056417630185145878453218101428223 rfl
  have hInt17 : (4281253523942127466050677459531116277350933074394884191446725541991151104192533129750812775485430179298267928660040004054226614917294448258303994499673239537097147458867655999 : Int) * 1099511627776 ≤ (1596233253354 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 679347715107798603666435382190413092973240164903884922799096508940254430057088071159281792320411907026540678811761950600155148154178854424016614087638653254121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS003G000082P03AtanPositive.hi) = N3.frac (1596233253354) 1099511627776 := root129_rup_cert (1596233253354 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G000082P03AtanValue.lo = N3.frac (199529156669) (137438953472) := rfl
  have hBridge20 : q11EdgeS003G000082P03AtanValue.hi = N3.frac (798116626677) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1596233253352 : Int) * 137438953472 = (199529156669 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G000082P03AtanPositive.lo) = q11EdgeS003G000082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1596233253354 : Int) * 549755813888 = (798116626677 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G000082P03AtanPositive.hi) = q11EdgeS003G000082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G000082P03 : EV := ⟨⟨((-491756503565 : Rat) / 1099511627776), ((-491756503557 : Rat) / 1099511627776)⟩, ⟨((1258283393183 : Rat) / 2199023255552), ((629141696595 : Rat) / 1099511627776)⟩, ⟨((199529156669 : Rat) / 137438953472), ((798116626677 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G000082P03AtU_exact : edge q11EdgeS003G000082P03U q11EdgeS003G000082Y = q11EdgeS003G000082P03 := by
  refine q11Edge082_exact q11EdgeS003G000082P03U q11EdgeS003G000082Y q11EdgeS003G000082P03LogArgument q11EdgeS003G000082P03AtanArgument q11EdgeS003G000082P03LogValue q11EdgeS003G000082P03AtanValue q11EdgeS003G000082P03
    q11EdgeS003G000082P03LogArgument_exact q11EdgeS003G000082P03AtanArgument_exact q11EdgeS003G000082P03LogValue_exact q11EdgeS003G000082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082P03U = N3.frac (2218425545265760002231) (1260738460699484001250) := rfl
  have hBridge5 : q11EdgeS003G000082Y = N3.frac (212251853710000000) (1008590768559587201) := rfl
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
  have hInt17 : 0 < (1260738460699484001250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1260738460699484001249 rfl
  have hInt18 : (0 : Int) * 1260738460699484001250 ≤ (2218425545265760002231 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2218425545265760002231 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G000082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1008590768559587201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1008590768559587200 rfl
  have hInt22 : (0 : Int) * 1008590768559587201 ≤ (212251853710000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 212251853710000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G000082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G000082P03LogValue.lo = N3.frac (1258283393183) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G000082P03LogValue.hi = N3.frac (629141696595) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1258283393183 : Int) * (2199023255552 : Int) = (1258283393183 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P03LogValue.lo) = N3.frac (1258283393183) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (629141696595 : Int) * (1099511627776 : Int) = (629141696595 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P03LogValue.hi) = N3.frac (629141696595) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G000082P03AtanValue.lo = N3.frac (199529156669) (137438953472) := rfl
  have hBridge37 : q11EdgeS003G000082P03AtanValue.hi = N3.frac (798116626677) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1258283393183 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-940739862369 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P03LogValue.lo) - (1 : Rat)) = N3.frac (-940739862369) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1260738460699484001250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2772393194246996515555314237440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2218425545265760002231 : Int) * (-940739862369 : Int) * (2772393194246996515555314237440000 : Int) = (-2086961342129184844026976072945239 : Int) * 1260738460699484001250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G000082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P03LogValue.lo) - (1 : Rat))) = N3.frac (-2086961342129184844026976072945239) (2772393194246996515555314237440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1008590768559587201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1082966091502733013888794624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (212251853710000000 : Int) * (199529156669 : Int) * (1082966091502733013888794624 : Int) = (330862760720220772593671875 : Int) * 1008590768559587201 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS003G000082Y * q11EdgeS003G000082P03AtanValue.lo) = N3.frac (330862760720220772593671875) (1082966091502733013888794624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2772393194246996515555314237440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1082966091502733013888794624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2772393194246996515555314237440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2086961342129184844026976072945239 : Int) * 1082966091502733013888794624 + (330862760720220772593671875 : Int) * 2772393194246996515555314237440000) * (2772393194246996515555314237440000 : Int) = (-1239952674685419666187176072945239 : Int) * 2772393194246996515555314237440000 * 1082966091502733013888794624 := rfl
  have hBridge57 : ((q11EdgeS003G000082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G000082Y * q11EdgeS003G000082P03AtanValue.lo)) = N3.frac (-1239952674685419666187176072945239) (2772393194246996515555314237440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((629141696595 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-470369931181 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P03LogValue.hi) - (1 : Rat)) = N3.frac (-470369931181) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1260738460699484001250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1386196597123498257777657118720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2218425545265760002231 : Int) * (-470369931181 : Int) * (1386196597123498257777657118720000 : Int) = (-1043480671056827932605057876464811 : Int) * 1260738460699484001250 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G000082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P03LogValue.hi) - (1 : Rat))) = N3.frac (-1043480671056827932605057876464811) (1386196597123498257777657118720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1008590768559587201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4331864366010932055555178496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (212251853710000000 : Int) * (798116626677 : Int) * (4331864366010932055555178496 : Int) = (1323451042882541307981796875 : Int) * 1008590768559587201 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G000082Y * q11EdgeS003G000082P03AtanValue.hi) = N3.frac (1323451042882541307981796875) (4331864366010932055555178496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1386196597123498257777657118720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4331864366010932055555178496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1386196597123498257777657118720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1043480671056827932605057876464811 : Int) * 4331864366010932055555178496 + (1323451042882541307981796875 : Int) * 1386196597123498257777657118720000) * (1386196597123498257777657118720000 : Int) = (-619976337334414714050882876464811 : Int) * 1386196597123498257777657118720000 * 4331864366010932055555178496 := rfl
  have hBridge77 : ((q11EdgeS003G000082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G000082Y * q11EdgeS003G000082P03AtanValue.hi)) = N3.frac (-619976337334414714050882876464811) (1386196597123498257777657118720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2772393194246996515555314237440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-491756503565 : Int) * 2772393194246996515555314237440000 ≤ (-1239952674685419666187176072945239 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1734113589074952297619569074241536 rfl
  have hInt80 : (-1239952674685419666187176072945239 : Int) * 1099511627776 < ((-491756503565 : Int)+1) * 2772393194246996515555314237440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1038279605172044217935745163198463 rfl
  have hBridge81 : (rdn ((q11EdgeS003G000082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G000082Y * q11EdgeS003G000082P03AtanValue.lo))) = N3.frac (-491756503565) 1099511627776 := root129_rdn_cert (-491756503565 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1386196597123498257777657118720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-491756503557 : Int)-1) * 1386196597123498257777657118720000 < (-619976337334414714050882876464811 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 284260455913433682986245411569663 rfl
  have hInt84 : (-619976337334414714050882876464811 : Int) * 1099511627776 ≤ (-491756503557 : Int) * 1386196597123498257777657118720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1101936141210064574791411707150336 rfl
  have hBridge85 : (rup ((q11EdgeS003G000082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G000082Y * q11EdgeS003G000082P03AtanValue.hi))) = N3.frac (-491756503557) 1099511627776 := root129_rup_cert (-491756503557 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G000082P03.g.lo = N3.frac (-491756503565) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-491756503565 : Int) * 1099511627776 = (-491756503565 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G000082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G000082Y * q11EdgeS003G000082P03AtanValue.lo))) = q11EdgeS003G000082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G000082P03.g.hi = N3.frac (-491756503557) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-491756503557 : Int) * 1099511627776 = (-491756503557 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G000082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G000082Y * q11EdgeS003G000082P03AtanValue.hi))) = q11EdgeS003G000082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G000082P03.l.lo = N3.frac (1258283393183) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1258283393183 : Int) * 2199023255552 = (1258283393183 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P03LogValue.lo) = q11EdgeS003G000082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G000082P03.l.hi = N3.frac (629141696595) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (629141696595 : Int) * 1099511627776 = (629141696595 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P03LogValue.hi) = q11EdgeS003G000082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G000082P03.a.lo = N3.frac (199529156669) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (199529156669 : Int) * 137438953472 = (199529156669 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS003G000082P03AtanValue.lo = q11EdgeS003G000082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G000082P03.a.hi = N3.frac (798116626677) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (798116626677 : Int) * 549755813888 = (798116626677 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G000082P03AtanValue.hi = q11EdgeS003G000082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G000082P03_exact : edge (q11EdgeS003G000082X - pinnedEdge 3) q11EdgeS003G000082Y = q11EdgeS003G000082P03 := by
  rw [q11EdgeS003G000082P03U_exact]
  exact q11EdgeS003G000082P03AtU_exact

end Li2Lean.P0.Q11Data
end
