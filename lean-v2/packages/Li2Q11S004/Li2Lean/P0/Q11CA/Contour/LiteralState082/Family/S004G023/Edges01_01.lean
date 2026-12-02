/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G023.Coordinates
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
def q11EdgeS004G023082P01U : Rat := ((303569537422583126063 : Rat) / 182595606583048122500)
def q11EdgeS004G023082P01LogArgument : Rat := ((113741807095049012524843146595177349879969 : Rat) / 33341155543431286850044583150775006250000)
def q11EdgeS004G023082P01AtanArgument : Rat := ((303569537422583126063 : Rat) / 146926318418750000000)
theorem q11EdgeS004G023082P01U_exact : q11EdgeS004G023082X - pinnedEdge 1 = q11EdgeS004G023082P01U := by
  have hBridge1 : q11EdgeS004G023082X = N3.frac (744085779782452344001) (365191213166096245000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (182595606583048122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((744085779782452344001 : Int) * 32 - (12 : Int) * 365191213166096245000) * (182595606583048122500 : Int) = (303569537422583126063 : Int) * 365191213166096245000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G023082X - pinnedEdge 1) = N3.frac (303569537422583126063) (182595606583048122500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G023082P01U = N3.frac (303569537422583126063) (182595606583048122500) := rfl
  have hInt9 : (182595606583048122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (182595606583048122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (303569537422583126063 : Int) * 182595606583048122500 = (303569537422583126063 : Int) * 182595606583048122500 := rfl
  have hBridge12 : (q11EdgeS004G023082X - pinnedEdge 1) = q11EdgeS004G023082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G023082P01LogArgument_exact : q11EdgeS004G023082P01U ^ 2 + q11EdgeS004G023082Y ^ 2 = q11EdgeS004G023082P01LogArgument := by
  have hBridge1 : q11EdgeS004G023082P01U = N3.frac (303569537422583126063) (182595606583048122500) := rfl
  have hInt2 : (182595606583048122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (182595606583048122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (33341155543431286850044583150775006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (303569537422583126063 : Int) * (303569537422583126063 : Int) * (33341155543431286850044583150775006250000 : Int) = (92154464050961097024491584095177349879969 : Int) * 182595606583048122500 * 182595606583048122500 := rfl
  have hBridge6 : (q11EdgeS004G023082P01U * q11EdgeS004G023082P01U) = N3.frac (92154464050961097024491584095177349879969) (33341155543431286850044583150775006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P01U ^ 2) = (q11EdgeS004G023082P01U * q11EdgeS004G023082P01U) := pow_two q11EdgeS004G023082P01U
  have hBridge8 : (q11EdgeS004G023082P01U ^ 2) = N3.frac (92154464050961097024491584095177349879969) (33341155543431286850044583150775006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082Y = N3.frac (58770527367500000) (73038242633219249) := rfl
  have hInt10 : (73038242633219249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (73038242633219249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5334584886949005896007133304124001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (58770527367500000 : Int) * (58770527367500000 : Int) * (5334584886949005896007133304124001 : Int) = (3453974887054066480056250000000000 : Int) * 73038242633219249 * 73038242633219249 := rfl
  have hBridge14 : (q11EdgeS004G023082Y * q11EdgeS004G023082Y) = N3.frac (3453974887054066480056250000000000) (5334584886949005896007133304124001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G023082Y ^ 2) = (q11EdgeS004G023082Y * q11EdgeS004G023082Y) := pow_two q11EdgeS004G023082Y
  have hBridge16 : (q11EdgeS004G023082Y ^ 2) = N3.frac (3453974887054066480056250000000000) (5334584886949005896007133304124001) := hBridge15.trans hBridge14
  have hInt17 : (33341155543431286850044583150775006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5334584886949005896007133304124001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (33341155543431286850044583150775006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((92154464050961097024491584095177349879969 : Int) * 5334584886949005896007133304124001 + (3453974887054066480056250000000000 : Int) * 33341155543431286850044583150775006250000) * (33341155543431286850044583150775006250000 : Int) = (113741807095049012524843146595177349879969 : Int) * 33341155543431286850044583150775006250000 * 5334584886949005896007133304124001 := rfl
  have hBridge21 : ((q11EdgeS004G023082P01U ^ 2) + (q11EdgeS004G023082Y ^ 2)) = N3.frac (113741807095049012524843146595177349879969) (33341155543431286850044583150775006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G023082P01LogArgument = N3.frac (113741807095049012524843146595177349879969) (33341155543431286850044583150775006250000) := rfl
  have hInt23 : (33341155543431286850044583150775006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (33341155543431286850044583150775006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (113741807095049012524843146595177349879969 : Int) * 33341155543431286850044583150775006250000 = (113741807095049012524843146595177349879969 : Int) * 33341155543431286850044583150775006250000 := rfl
  have hBridge26 : ((q11EdgeS004G023082P01U ^ 2) + (q11EdgeS004G023082Y ^ 2)) = q11EdgeS004G023082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G023082P01AtanArgument_exact : q11EdgeS004G023082P01U / q11EdgeS004G023082Y = q11EdgeS004G023082P01AtanArgument := by
  have hBridge1 : q11EdgeS004G023082P01U = N3.frac (303569537422583126063) (182595606583048122500) := rfl
  have hBridge2 : q11EdgeS004G023082Y = N3.frac (58770527367500000) (73038242633219249) := rfl
  have hInt3 : (182595606583048122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (73038242633219249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (146926318418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (58770527367500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (303569537422583126063 : Int) * 73038242633219249 * (146926318418750000000 : Int) = (303569537422583126063 : Int) * 182595606583048122500 * (58770527367500000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G023082P01U / q11EdgeS004G023082Y) = N3.frac (303569537422583126063) (146926318418750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G023082P01AtanArgument = N3.frac (303569537422583126063) (146926318418750000000) := rfl
  have hInt10 : (146926318418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (146926318418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (303569537422583126063 : Int) * 146926318418750000000 = (303569537422583126063 : Int) * 146926318418750000000 := rfl
  have hBridge13 : (q11EdgeS004G023082P01U / q11EdgeS004G023082Y) = q11EdgeS004G023082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G023082P01LogK : Int := 2
def q11EdgeS004G023082P01LogDown : Rat := ((234433310399 : Rat) / 274877906944)
def q11EdgeS004G023082P01LogUp : Rat := ((937733241597 : Rat) / 1099511627776)
def q11EdgeS004G023082P01LogY : Rat := ((-40444596545 : Rat) / 509311217343)
theorem q11EdgeS004G023082P01LogK_exact : logRed q11EdgeS004G023082P01LogArgument = q11EdgeS004G023082P01LogK := by
  have hBridge1 : q11EdgeS004G023082P01LogArgument = N3.frac (113741807095049012524843146595177349879969) (33341155543431286850044583150775006250000) := rfl
  have hInt2 : (33341155543431286850044583150775006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-8566864562606287449316401579304747313871 : Int) * 113741807095049012524843146595177349879969 + (29225461463687915105465216642761192251523 : Int) * 33341155543431286850044583150775006250000 = 1 := rfl
  have hBridge4 : q11EdgeS004G023082P01LogArgument.num = (113741807095049012524843146595177349879969 : Int) ∧ q11EdgeS004G023082P01LogArgument.den = (33341155543431286850044583150775006250000 : Nat) := N3.canonical hInt2 (-8566864562606287449316401579304747313871) (29225461463687915105465216642761192251523) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 113741807095049012524843146595177349879969 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (113741807095049012524843146595177349879969 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 113741807095049012524843146595177349879969 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 33341155543431286850044583150775006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (33341155543431286850044583150775006250000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 33341155543431286850044583150775006250000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (33341155543431286850044583150775006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (133364622173725147400178332603100025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (113741807095049012524843146595177349879969 : Int) * 1 * (133364622173725147400178332603100025000000 : Int) = (113741807095049012524843146595177349879969 : Int) * 33341155543431286850044583150775006250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G023082P01LogArgument / pow2z (2 : Int)) = N3.frac (113741807095049012524843146595177349879969) (133364622173725147400178332603100025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (133364622173725147400178332603100025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 133364622173725147400178332603100024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (113741807095049012524843146595177349879969 : Int) * 3 ≤ (4 : Int) * 133364622173725147400178332603100025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 192233067409753552026183890626868050360093 rfl
  have hBridge42 : (q11EdgeS004G023082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (133364622173725147400178332603100025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 133364622173725147400178332603100024999999 rfl
  have hInt45 : (2 : Int) * 133364622173725147400178332603100025000000 ≤ (113741807095049012524843146595177349879969 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 74496176937696742774172774579331999639907 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G023082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 134 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G023082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G023082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 113741807095049012524843146595177349879969 : Int) - (Nat.log2 33341155543431286850044583150775006250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G023082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G023082P01LogDown_exact : rdn (q11EdgeS004G023082P01LogArgument / pow2z q11EdgeS004G023082P01LogK) = q11EdgeS004G023082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G023082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G023082P01LogK]
  have hBridge8 : pow2z q11EdgeS004G023082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082P01LogArgument = N3.frac (113741807095049012524843146595177349879969) (33341155543431286850044583150775006250000) := rfl
  have hInt10 : (33341155543431286850044583150775006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (133364622173725147400178332603100025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (113741807095049012524843146595177349879969 : Int) * 1 * (133364622173725147400178332603100025000000 : Int) = (113741807095049012524843146595177349879969 : Int) * 33341155543431286850044583150775006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082P01LogArgument / pow2z q11EdgeS004G023082P01LogK) = N3.frac (113741807095049012524843146595177349879969) (133364622173725147400178332603100025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (133364622173725147400178332603100025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (937733241596 : Int) * 133364622173725147400178332603100025000000 ≤ (113741807095049012524843146595177349879969 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 68063381379560091554000756051953506418944 rfl
  have hInt18 : (113741807095049012524843146595177349879969 : Int) * 1099511627776 < ((937733241596 : Int)+1) * 133364622173725147400178332603100025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65301240794165055846177576551146518581055 rfl
  have hBridge19 : (rdn (q11EdgeS004G023082P01LogArgument / pow2z q11EdgeS004G023082P01LogK)) = N3.frac (937733241596) 1099511627776 := root129_rdn_cert (937733241596 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G023082P01LogDown = N3.frac (234433310399) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (937733241596 : Int) * 274877906944 = (234433310399 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G023082P01LogArgument / pow2z q11EdgeS004G023082P01LogK)) = q11EdgeS004G023082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G023082P01LogUp_exact : rup (q11EdgeS004G023082P01LogArgument / pow2z q11EdgeS004G023082P01LogK) = q11EdgeS004G023082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G023082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G023082P01LogK]
  have hBridge8 : pow2z q11EdgeS004G023082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082P01LogArgument = N3.frac (113741807095049012524843146595177349879969) (33341155543431286850044583150775006250000) := rfl
  have hInt10 : (33341155543431286850044583150775006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (133364622173725147400178332603100025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (113741807095049012524843146595177349879969 : Int) * 1 * (133364622173725147400178332603100025000000 : Int) = (113741807095049012524843146595177349879969 : Int) * 33341155543431286850044583150775006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082P01LogArgument / pow2z q11EdgeS004G023082P01LogK) = N3.frac (113741807095049012524843146595177349879969) (133364622173725147400178332603100025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (133364622173725147400178332603100025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((937733241597 : Int)-1) * 133364622173725147400178332603100025000000 < (113741807095049012524843146595177349879969 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68063381379560091554000756051953506418943 rfl
  have hInt18 : (113741807095049012524843146595177349879969 : Int) * 1099511627776 ≤ (937733241597 : Int) * 133364622173725147400178332603100025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 65301240794165055846177576551146518581056 rfl
  have hBridge19 : (rup (q11EdgeS004G023082P01LogArgument / pow2z q11EdgeS004G023082P01LogK)) = N3.frac (937733241597) 1099511627776 := root129_rup_cert (937733241597 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G023082P01LogUp = N3.frac (937733241597) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (937733241597 : Int) * 1099511627776 = (937733241597 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G023082P01LogArgument / pow2z q11EdgeS004G023082P01LogK)) = q11EdgeS004G023082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G023082P01LogY_exact : logCoordinate q11EdgeS004G023082P01LogDown = q11EdgeS004G023082P01LogY := by
  have hBridge1 : q11EdgeS004G023082P01LogDown = N3.frac (234433310399) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((234433310399 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-40444596545 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS004G023082P01LogDown - (1 : Rat)) = N3.frac (-40444596545) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((234433310399 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (509311217343 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS004G023082P01LogDown + (1 : Rat)) = N3.frac (509311217343) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (509311217343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (509311217343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-40444596545 : Int) * 274877906944 * (509311217343 : Int) = (-40444596545 : Int) * 274877906944 * (509311217343 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G023082P01LogDown - (1 : Rat)) / (q11EdgeS004G023082P01LogDown + (1 : Rat))) = N3.frac (-40444596545) (509311217343) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G023082P01LogDown = ((q11EdgeS004G023082P01LogDown - (1 : Rat)) / (q11EdgeS004G023082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G023082P01LogDown = N3.frac (-40444596545) (509311217343) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G023082P01LogY = N3.frac (-40444596545) (509311217343) := rfl
  have hInt23 : (509311217343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (509311217343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-40444596545 : Int) * 509311217343 = (-40444596545 : Int) * 509311217343 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G023082P01LogDown = q11EdgeS004G023082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G023082P01LogH0 : Rat := ((3356408154927082594402196131608036343904355121127126234835905449106073758735884862123054904988313651233058751431237524 : Rat) / 3349341072441395704413388610129243359693732090530898273711955581417865223972320078193604798988557323950402051800012599)
def q11EdgeS004G023082P01LogH1 : Rat := ((4320352130103200109121108903585974595900278727046110758038971043223635815840485941344412086237 : Rat) / 12911981417009110197989647155410491135515169842915623100426499963842558059106955919626086874551)
def q11EdgeS004G023082P01LogH2 : Rat := ((50002049611217713770276032732712826196637904688895979438497231143707424 : Rat) / 248883676680416248969919529549518097821975996136069684150425242738078995)
def q11EdgeS004G023082P01LogH3 : Rat := ((27548482998220617153892468842481084211808643093 : Rat) / 191893350888388337307993795880130547915272391351)
def q11EdgeS004G023082P01LogH4 : Rat := ((35408629206576356261844 : Rat) / 317041897469499380419571)
def q11EdgeS004G023082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G023082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G023082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G023082P01LogP1 : Rat := ((1635765389687825937025 : Rat) / 259397916111408583979649)
def q11EdgeS004G023082P01LogP2 : Rat := ((2675728410100565044357081775094319265850625 : Rat) / 67287278882941365030075746607318503814446163201)
def q11EdgeS004G023082P01LogP3 : Rat := ((4376863925446937709804398750858840126243142475806341224306890625 : Rat) / 17454179923042178499189161812563606860242472456295796031328523516696449)
def q11EdgeS004G023082P01LogP4 : Rat := ((7159522524619297592488421108772742803469144293857641607847172243629350875304812890625 : Rat) / 4527577899470726952541824327221860528037786828035348359889811675633104773972568958829926566401)
def q11EdgeS004G023082P01LogP5 : Rat := ((11711299152462652692431447630938131795118056631914665029880279448524476747831397604204454437111439462890625 : Rat) / 1174444272154775117131967434720643775477022940835509784288607801276394299314969378067887397047935685021569550631173249)
def q11EdgeS004G023082P01LogP6 : Rat := ((19156937821878776702729736714343441183101793089207944480750531929560749018688079481180123141681638762250329050487431855712890625 : Rat) / 304648396785928668156461258801885842164698346067231765741341434309234604088082308423203105345444117760124274856783359393010440004874409209601)
theorem q11EdgeS004G023082P01LogH6_exact : hsum (q11EdgeS004G023082P01LogY ^ 2) 6 0 = q11EdgeS004G023082P01LogH6 := by
  have hBridge1 : q11EdgeS004G023082P01LogY = N3.frac (-40444596545) (509311217343) := rfl
  have hInt2 : (509311217343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (509311217343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (259397916111408583979649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-40444596545 : Int) * (-40444596545 : Int) * (259397916111408583979649 : Int) = (1635765389687825937025 : Int) * 509311217343 * 509311217343 := rfl
  have hBridge6 : (q11EdgeS004G023082P01LogY * q11EdgeS004G023082P01LogY) = N3.frac (1635765389687825937025) (259397916111408583979649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P01LogY ^ 2) = (q11EdgeS004G023082P01LogY * q11EdgeS004G023082P01LogY) := pow_two q11EdgeS004G023082P01LogY
  have hBridge8 : (q11EdgeS004G023082P01LogY ^ 2) = N3.frac (1635765389687825937025) (259397916111408583979649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G023082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G023082P01LogH5_exact : hsum (q11EdgeS004G023082P01LogY ^ 2) 5 1 = q11EdgeS004G023082P01LogH5 := by
  have hBridge1 : q11EdgeS004G023082P01LogY = N3.frac (-40444596545) (509311217343) := rfl
  have hInt2 : (509311217343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (509311217343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (259397916111408583979649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-40444596545 : Int) * (-40444596545 : Int) * (259397916111408583979649 : Int) = (1635765389687825937025 : Int) * 509311217343 * 509311217343 := rfl
  have hBridge6 : (q11EdgeS004G023082P01LogY * q11EdgeS004G023082P01LogY) = N3.frac (1635765389687825937025) (259397916111408583979649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P01LogY ^ 2) = (q11EdgeS004G023082P01LogY * q11EdgeS004G023082P01LogY) := pow_two q11EdgeS004G023082P01LogY
  have hBridge8 : (q11EdgeS004G023082P01LogY ^ 2) = N3.frac (1635765389687825937025) (259397916111408583979649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G023082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (259397916111408583979649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1635765389687825937025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 259397916111408583979649 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G023082P01LogY ^ 2) * q11EdgeS004G023082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G023082P01LogY ^ 2) * q11EdgeS004G023082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G023082P01LogY ^ 2) * q11EdgeS004G023082P01LogH6)) = q11EdgeS004G023082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G023082P01LogY ^ 2) 5 0 q11EdgeS004G023082P01LogH6 q11EdgeS004G023082P01LogH5 q11EdgeS004G023082P01LogH6_exact hBridge32
theorem q11EdgeS004G023082P01LogH4_exact : hsum (q11EdgeS004G023082P01LogY ^ 2) 4 2 = q11EdgeS004G023082P01LogH4 := by
  have hBridge1 : q11EdgeS004G023082P01LogY = N3.frac (-40444596545) (509311217343) := rfl
  have hInt2 : (509311217343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (509311217343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (259397916111408583979649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-40444596545 : Int) * (-40444596545 : Int) * (259397916111408583979649 : Int) = (1635765389687825937025 : Int) * 509311217343 * 509311217343 := rfl
  have hBridge6 : (q11EdgeS004G023082P01LogY * q11EdgeS004G023082P01LogY) = N3.frac (1635765389687825937025) (259397916111408583979649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P01LogY ^ 2) = (q11EdgeS004G023082P01LogY * q11EdgeS004G023082P01LogY) := pow_two q11EdgeS004G023082P01LogY
  have hBridge8 : (q11EdgeS004G023082P01LogY ^ 2) = N3.frac (1635765389687825937025) (259397916111408583979649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082P01LogH4 = N3.frac (35408629206576356261844) (317041897469499380419571) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G023082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (259397916111408583979649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2853377077225494423776139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1635765389687825937025 : Int) * (1 : Int) * (2853377077225494423776139 : Int) = (1635765389687825937025 : Int) * 259397916111408583979649 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G023082P01LogY ^ 2) * q11EdgeS004G023082P01LogH5) = N3.frac (1635765389687825937025) (2853377077225494423776139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2853377077225494423776139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (317041897469499380419571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2853377077225494423776139 + (1635765389687825937025 : Int) * 9) * (317041897469499380419571 : Int) = (35408629206576356261844 : Int) * 9 * 2853377077225494423776139 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G023082P01LogY ^ 2) * q11EdgeS004G023082P01LogH5)) = N3.frac (35408629206576356261844) (317041897469499380419571) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (317041897469499380419571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (317041897469499380419571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (35408629206576356261844 : Int) * 317041897469499380419571 = (35408629206576356261844 : Int) * 317041897469499380419571 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G023082P01LogY ^ 2) * q11EdgeS004G023082P01LogH5)) = q11EdgeS004G023082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G023082P01LogY ^ 2) 4 1 q11EdgeS004G023082P01LogH5 q11EdgeS004G023082P01LogH4 q11EdgeS004G023082P01LogH5_exact hBridge32
theorem q11EdgeS004G023082P01LogH3_exact : hsum (q11EdgeS004G023082P01LogY ^ 2) 3 3 = q11EdgeS004G023082P01LogH3 := by
  have hBridge1 : q11EdgeS004G023082P01LogY = N3.frac (-40444596545) (509311217343) := rfl
  have hInt2 : (509311217343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (509311217343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (259397916111408583979649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-40444596545 : Int) * (-40444596545 : Int) * (259397916111408583979649 : Int) = (1635765389687825937025 : Int) * 509311217343 * 509311217343 := rfl
  have hBridge6 : (q11EdgeS004G023082P01LogY * q11EdgeS004G023082P01LogY) = N3.frac (1635765389687825937025) (259397916111408583979649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P01LogY ^ 2) = (q11EdgeS004G023082P01LogY * q11EdgeS004G023082P01LogY) := pow_two q11EdgeS004G023082P01LogY
  have hBridge8 : (q11EdgeS004G023082P01LogY ^ 2) = N3.frac (1635765389687825937025) (259397916111408583979649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082P01LogH3 = N3.frac (27548482998220617153892468842481084211808643093) (191893350888388337307993795880130547915272391351) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G023082P01LogH4 = N3.frac (35408629206576356261844) (317041897469499380419571) := rfl
  have hInt19 : (259397916111408583979649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (317041897469499380419571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (27413335841198333901141970840018649702181770193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1635765389687825937025 : Int) * (35408629206576356261844 : Int) * (27413335841198333901141970840018649702181770193 : Int) = (19306736717469036107214000351776358518124700 : Int) * 259397916111408583979649 * 317041897469499380419571 := rfl
  have hBridge23 : ((q11EdgeS004G023082P01LogY ^ 2) * q11EdgeS004G023082P01LogH4) = N3.frac (19306736717469036107214000351776358518124700) (27413335841198333901141970840018649702181770193) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (27413335841198333901141970840018649702181770193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (191893350888388337307993795880130547915272391351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 27413335841198333901141970840018649702181770193 + (19306736717469036107214000351776358518124700 : Int) * 7) * (191893350888388337307993795880130547915272391351 : Int) = (27548482998220617153892468842481084211808643093 : Int) * 7 * 27413335841198333901141970840018649702181770193 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G023082P01LogY ^ 2) * q11EdgeS004G023082P01LogH4)) = N3.frac (27548482998220617153892468842481084211808643093) (191893350888388337307993795880130547915272391351) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (191893350888388337307993795880130547915272391351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (191893350888388337307993795880130547915272391351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (27548482998220617153892468842481084211808643093 : Int) * 191893350888388337307993795880130547915272391351 = (27548482998220617153892468842481084211808643093 : Int) * 191893350888388337307993795880130547915272391351 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G023082P01LogY ^ 2) * q11EdgeS004G023082P01LogH4)) = q11EdgeS004G023082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G023082P01LogY ^ 2) 3 2 q11EdgeS004G023082P01LogH4 q11EdgeS004G023082P01LogH3 q11EdgeS004G023082P01LogH4_exact hBridge32
theorem q11EdgeS004G023082P01LogH2_exact : hsum (q11EdgeS004G023082P01LogY ^ 2) 2 4 = q11EdgeS004G023082P01LogH2 := by
  have hBridge1 : q11EdgeS004G023082P01LogY = N3.frac (-40444596545) (509311217343) := rfl
  have hInt2 : (509311217343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (509311217343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (259397916111408583979649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-40444596545 : Int) * (-40444596545 : Int) * (259397916111408583979649 : Int) = (1635765389687825937025 : Int) * 509311217343 * 509311217343 := rfl
  have hBridge6 : (q11EdgeS004G023082P01LogY * q11EdgeS004G023082P01LogY) = N3.frac (1635765389687825937025) (259397916111408583979649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P01LogY ^ 2) = (q11EdgeS004G023082P01LogY * q11EdgeS004G023082P01LogY) := pow_two q11EdgeS004G023082P01LogY
  have hBridge8 : (q11EdgeS004G023082P01LogY ^ 2) = N3.frac (1635765389687825937025) (259397916111408583979649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082P01LogH2 = N3.frac (50002049611217713770276032732712826196637904688895979438497231143707424) (248883676680416248969919529549518097821975996136069684150425242738078995) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G023082P01LogH3 = N3.frac (27548482998220617153892468842481084211808643093) (191893350888388337307993795880130547915272391351) := rfl
  have hInt19 : (259397916111408583979649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (191893350888388337307993795880130547915272391351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49776735336083249793983905909903619564395199227213936830085048547615799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1635765389687825937025 : Int) * (27548482998220617153892468842481084211808643093 : Int) * (49776735336083249793983905909903619564395199227213936830085048547615799 : Int) = (45062855026892795258425364561841326448541092336408521682436519218325 : Int) * 259397916111408583979649 * 191893350888388337307993795880130547915272391351 := rfl
  have hBridge23 : ((q11EdgeS004G023082P01LogY ^ 2) * q11EdgeS004G023082P01LogH3) = N3.frac (45062855026892795258425364561841326448541092336408521682436519218325) (49776735336083249793983905909903619564395199227213936830085048547615799) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49776735336083249793983905909903619564395199227213936830085048547615799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (248883676680416248969919529549518097821975996136069684150425242738078995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 49776735336083249793983905909903619564395199227213936830085048547615799 + (45062855026892795258425364561841326448541092336408521682436519218325 : Int) * 5) * (248883676680416248969919529549518097821975996136069684150425242738078995 : Int) = (50002049611217713770276032732712826196637904688895979438497231143707424 : Int) * 5 * 49776735336083249793983905909903619564395199227213936830085048547615799 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G023082P01LogY ^ 2) * q11EdgeS004G023082P01LogH3)) = N3.frac (50002049611217713770276032732712826196637904688895979438497231143707424) (248883676680416248969919529549518097821975996136069684150425242738078995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (248883676680416248969919529549518097821975996136069684150425242738078995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (248883676680416248969919529549518097821975996136069684150425242738078995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50002049611217713770276032732712826196637904688895979438497231143707424 : Int) * 248883676680416248969919529549518097821975996136069684150425242738078995 = (50002049611217713770276032732712826196637904688895979438497231143707424 : Int) * 248883676680416248969919529549518097821975996136069684150425242738078995 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G023082P01LogY ^ 2) * q11EdgeS004G023082P01LogH3)) = q11EdgeS004G023082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G023082P01LogY ^ 2) 2 3 q11EdgeS004G023082P01LogH3 q11EdgeS004G023082P01LogH2 q11EdgeS004G023082P01LogH3_exact hBridge32
theorem q11EdgeS004G023082P01LogH1_exact : hsum (q11EdgeS004G023082P01LogY ^ 2) 1 5 = q11EdgeS004G023082P01LogH1 := by
  have hBridge1 : q11EdgeS004G023082P01LogY = N3.frac (-40444596545) (509311217343) := rfl
  have hInt2 : (509311217343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (509311217343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (259397916111408583979649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-40444596545 : Int) * (-40444596545 : Int) * (259397916111408583979649 : Int) = (1635765389687825937025 : Int) * 509311217343 * 509311217343 := rfl
  have hBridge6 : (q11EdgeS004G023082P01LogY * q11EdgeS004G023082P01LogY) = N3.frac (1635765389687825937025) (259397916111408583979649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P01LogY ^ 2) = (q11EdgeS004G023082P01LogY * q11EdgeS004G023082P01LogY) := pow_two q11EdgeS004G023082P01LogY
  have hBridge8 : (q11EdgeS004G023082P01LogY ^ 2) = N3.frac (1635765389687825937025) (259397916111408583979649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082P01LogH1 = N3.frac (4320352130103200109121108903585974595900278727046110758038971043223635815840485941344412086237) (12911981417009110197989647155410491135515169842915623100426499963842558059106955919626086874551) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G023082P01LogH2 = N3.frac (50002049611217713770276032732712826196637904688895979438497231143707424) (248883676680416248969919529549518097821975996136069684150425242738078995) := rfl
  have hInt19 : (259397916111408583979649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (248883676680416248969919529549518097821975996136069684150425242738078995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12911981417009110197989647155410491135515169842915623100426499963842558059106955919626086874551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1635765389687825937025 : Int) * (50002049611217713770276032732712826196637904688895979438497231143707424 : Int) * (12911981417009110197989647155410491135515169842915623100426499963842558059106955919626086874551 : Int) = (16358324433496709791226518449144217395222112740903057896804388609449796138167301469049794720 : Int) * 259397916111408583979649 * 248883676680416248969919529549518097821975996136069684150425242738078995 := rfl
  have hBridge23 : ((q11EdgeS004G023082P01LogY ^ 2) * q11EdgeS004G023082P01LogH2) = N3.frac (16358324433496709791226518449144217395222112740903057896804388609449796138167301469049794720) (12911981417009110197989647155410491135515169842915623100426499963842558059106955919626086874551) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12911981417009110197989647155410491135515169842915623100426499963842558059106955919626086874551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12911981417009110197989647155410491135515169842915623100426499963842558059106955919626086874551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12911981417009110197989647155410491135515169842915623100426499963842558059106955919626086874551 + (16358324433496709791226518449144217395222112740903057896804388609449796138167301469049794720 : Int) * 3) * (12911981417009110197989647155410491135515169842915623100426499963842558059106955919626086874551 : Int) = (4320352130103200109121108903585974595900278727046110758038971043223635815840485941344412086237 : Int) * 3 * 12911981417009110197989647155410491135515169842915623100426499963842558059106955919626086874551 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G023082P01LogY ^ 2) * q11EdgeS004G023082P01LogH2)) = N3.frac (4320352130103200109121108903585974595900278727046110758038971043223635815840485941344412086237) (12911981417009110197989647155410491135515169842915623100426499963842558059106955919626086874551) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12911981417009110197989647155410491135515169842915623100426499963842558059106955919626086874551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12911981417009110197989647155410491135515169842915623100426499963842558059106955919626086874551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4320352130103200109121108903585974595900278727046110758038971043223635815840485941344412086237 : Int) * 12911981417009110197989647155410491135515169842915623100426499963842558059106955919626086874551 = (4320352130103200109121108903585974595900278727046110758038971043223635815840485941344412086237 : Int) * 12911981417009110197989647155410491135515169842915623100426499963842558059106955919626086874551 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G023082P01LogY ^ 2) * q11EdgeS004G023082P01LogH2)) = q11EdgeS004G023082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G023082P01LogY ^ 2) 1 4 q11EdgeS004G023082P01LogH2 q11EdgeS004G023082P01LogH1 q11EdgeS004G023082P01LogH2_exact hBridge32
theorem q11EdgeS004G023082P01LogH0_exact : hsum (q11EdgeS004G023082P01LogY ^ 2) 0 6 = q11EdgeS004G023082P01LogH0 := by
  have hBridge1 : q11EdgeS004G023082P01LogY = N3.frac (-40444596545) (509311217343) := rfl
  have hInt2 : (509311217343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (509311217343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (259397916111408583979649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-40444596545 : Int) * (-40444596545 : Int) * (259397916111408583979649 : Int) = (1635765389687825937025 : Int) * 509311217343 * 509311217343 := rfl
  have hBridge6 : (q11EdgeS004G023082P01LogY * q11EdgeS004G023082P01LogY) = N3.frac (1635765389687825937025) (259397916111408583979649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P01LogY ^ 2) = (q11EdgeS004G023082P01LogY * q11EdgeS004G023082P01LogY) := pow_two q11EdgeS004G023082P01LogY
  have hBridge8 : (q11EdgeS004G023082P01LogY ^ 2) = N3.frac (1635765389687825937025) (259397916111408583979649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082P01LogH0 = N3.frac (3356408154927082594402196131608036343904355121127126234835905449106073758735884862123054904988313651233058751431237524) (3349341072441395704413388610129243359693732090530898273711955581417865223972320078193604798988557323950402051800012599) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G023082P01LogH1 = N3.frac (4320352130103200109121108903585974595900278727046110758038971043223635815840485941344412086237) (12911981417009110197989647155410491135515169842915623100426499963842558059106955919626086874551) := rfl
  have hInt19 : (259397916111408583979649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12911981417009110197989647155410491135515169842915623100426499963842558059106955919626086874551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3349341072441395704413388610129243359693732090530898273711955581417865223972320078193604798988557323950402051800012599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1635765389687825937025 : Int) * (4320352130103200109121108903585974595900278727046110758038971043223635815840485941344412086237 : Int) * (3349341072441395704413388610129243359693732090530898273711955581417865223972320078193604798988557323950402051800012599 : Int) = (7067082485686889988807521478792984210623030596227961123949867688208534763564783929450105999756327282656699631224925 : Int) * 259397916111408583979649 * 12911981417009110197989647155410491135515169842915623100426499963842558059106955919626086874551 := rfl
  have hBridge23 : ((q11EdgeS004G023082P01LogY ^ 2) * q11EdgeS004G023082P01LogH1) = N3.frac (7067082485686889988807521478792984210623030596227961123949867688208534763564783929450105999756327282656699631224925) (3349341072441395704413388610129243359693732090530898273711955581417865223972320078193604798988557323950402051800012599) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3349341072441395704413388610129243359693732090530898273711955581417865223972320078193604798988557323950402051800012599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3349341072441395704413388610129243359693732090530898273711955581417865223972320078193604798988557323950402051800012599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3349341072441395704413388610129243359693732090530898273711955581417865223972320078193604798988557323950402051800012599 + (7067082485686889988807521478792984210623030596227961123949867688208534763564783929450105999756327282656699631224925 : Int) * 1) * (3349341072441395704413388610129243359693732090530898273711955581417865223972320078193604798988557323950402051800012599 : Int) = (3356408154927082594402196131608036343904355121127126234835905449106073758735884862123054904988313651233058751431237524 : Int) * 1 * 3349341072441395704413388610129243359693732090530898273711955581417865223972320078193604798988557323950402051800012599 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G023082P01LogY ^ 2) * q11EdgeS004G023082P01LogH1)) = N3.frac (3356408154927082594402196131608036343904355121127126234835905449106073758735884862123054904988313651233058751431237524) (3349341072441395704413388610129243359693732090530898273711955581417865223972320078193604798988557323950402051800012599) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3349341072441395704413388610129243359693732090530898273711955581417865223972320078193604798988557323950402051800012599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3349341072441395704413388610129243359693732090530898273711955581417865223972320078193604798988557323950402051800012599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3356408154927082594402196131608036343904355121127126234835905449106073758735884862123054904988313651233058751431237524 : Int) * 3349341072441395704413388610129243359693732090530898273711955581417865223972320078193604798988557323950402051800012599 = (3356408154927082594402196131608036343904355121127126234835905449106073758735884862123054904988313651233058751431237524 : Int) * 3349341072441395704413388610129243359693732090530898273711955581417865223972320078193604798988557323950402051800012599 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G023082P01LogY ^ 2) * q11EdgeS004G023082P01LogH1)) = q11EdgeS004G023082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G023082P01LogY ^ 2) 0 5 q11EdgeS004G023082P01LogH1 q11EdgeS004G023082P01LogH0 q11EdgeS004G023082P01LogH1_exact hBridge32
theorem q11EdgeS004G023082P01LogP0_exact : (q11EdgeS004G023082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G023082P01LogP0 := by
  have hBridge1 : q11EdgeS004G023082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G023082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G023082P01LogP1_exact : (q11EdgeS004G023082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G023082P01LogP1 := by
  have hBridge1 : q11EdgeS004G023082P01LogP1 = N3.frac (1635765389687825937025) (259397916111408583979649) := rfl
  have hBridge2 : q11EdgeS004G023082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G023082P01LogY = N3.frac (-40444596545) (509311217343) := rfl
  have hInt4 : (509311217343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (509311217343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (259397916111408583979649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-40444596545 : Int) * (-40444596545 : Int) * (259397916111408583979649 : Int) = (1635765389687825937025 : Int) * 509311217343 * 509311217343 := rfl
  have hBridge8 : (q11EdgeS004G023082P01LogY * q11EdgeS004G023082P01LogY) = N3.frac (1635765389687825937025) (259397916111408583979649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P01LogY ^ 2) = (q11EdgeS004G023082P01LogY * q11EdgeS004G023082P01LogY) := pow_two q11EdgeS004G023082P01LogY
  have hBridge10 : (q11EdgeS004G023082P01LogY ^ 2) = N3.frac (1635765389687825937025) (259397916111408583979649) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (259397916111408583979649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (259397916111408583979649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1635765389687825937025 : Int) * (259397916111408583979649 : Int) = (1635765389687825937025 : Int) * 1 * 259397916111408583979649 := rfl
  have hBridge15 : (q11EdgeS004G023082P01LogP0 * (q11EdgeS004G023082P01LogY ^ 2)) = N3.frac (1635765389687825937025) (259397916111408583979649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (259397916111408583979649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (259397916111408583979649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1635765389687825937025 : Int) * 259397916111408583979649 = (1635765389687825937025 : Int) * 259397916111408583979649 := rfl
  have hBridge19 : (q11EdgeS004G023082P01LogP0 * (q11EdgeS004G023082P01LogY ^ 2)) = q11EdgeS004G023082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P01LogY ^ 2) 0 q11EdgeS004G023082P01LogP0 q11EdgeS004G023082P01LogP1 q11EdgeS004G023082P01LogP0_exact hBridge19
theorem q11EdgeS004G023082P01LogP2_exact : (q11EdgeS004G023082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G023082P01LogP2 := by
  have hBridge1 : q11EdgeS004G023082P01LogP2 = N3.frac (2675728410100565044357081775094319265850625) (67287278882941365030075746607318503814446163201) := rfl
  have hBridge2 : q11EdgeS004G023082P01LogP1 = N3.frac (1635765389687825937025) (259397916111408583979649) := rfl
  have hBridge3 : q11EdgeS004G023082P01LogY = N3.frac (-40444596545) (509311217343) := rfl
  have hInt4 : (509311217343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (509311217343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (259397916111408583979649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-40444596545 : Int) * (-40444596545 : Int) * (259397916111408583979649 : Int) = (1635765389687825937025 : Int) * 509311217343 * 509311217343 := rfl
  have hBridge8 : (q11EdgeS004G023082P01LogY * q11EdgeS004G023082P01LogY) = N3.frac (1635765389687825937025) (259397916111408583979649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P01LogY ^ 2) = (q11EdgeS004G023082P01LogY * q11EdgeS004G023082P01LogY) := pow_two q11EdgeS004G023082P01LogY
  have hBridge10 : (q11EdgeS004G023082P01LogY ^ 2) = N3.frac (1635765389687825937025) (259397916111408583979649) := hBridge9.trans hBridge8
  have hInt11 : (259397916111408583979649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (259397916111408583979649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (67287278882941365030075746607318503814446163201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1635765389687825937025 : Int) * (1635765389687825937025 : Int) * (67287278882941365030075746607318503814446163201 : Int) = (2675728410100565044357081775094319265850625 : Int) * 259397916111408583979649 * 259397916111408583979649 := rfl
  have hBridge15 : (q11EdgeS004G023082P01LogP1 * (q11EdgeS004G023082P01LogY ^ 2)) = N3.frac (2675728410100565044357081775094319265850625) (67287278882941365030075746607318503814446163201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (67287278882941365030075746607318503814446163201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (67287278882941365030075746607318503814446163201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2675728410100565044357081775094319265850625 : Int) * 67287278882941365030075746607318503814446163201 = (2675728410100565044357081775094319265850625 : Int) * 67287278882941365030075746607318503814446163201 := rfl
  have hBridge19 : (q11EdgeS004G023082P01LogP1 * (q11EdgeS004G023082P01LogY ^ 2)) = q11EdgeS004G023082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P01LogY ^ 2) 1 q11EdgeS004G023082P01LogP1 q11EdgeS004G023082P01LogP2 q11EdgeS004G023082P01LogP1_exact hBridge19
theorem q11EdgeS004G023082P01LogP3_exact : (q11EdgeS004G023082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G023082P01LogP3 := by
  have hBridge1 : q11EdgeS004G023082P01LogP3 = N3.frac (4376863925446937709804398750858840126243142475806341224306890625) (17454179923042178499189161812563606860242472456295796031328523516696449) := rfl
  have hBridge2 : q11EdgeS004G023082P01LogP2 = N3.frac (2675728410100565044357081775094319265850625) (67287278882941365030075746607318503814446163201) := rfl
  have hBridge3 : q11EdgeS004G023082P01LogY = N3.frac (-40444596545) (509311217343) := rfl
  have hInt4 : (509311217343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (509311217343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (259397916111408583979649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-40444596545 : Int) * (-40444596545 : Int) * (259397916111408583979649 : Int) = (1635765389687825937025 : Int) * 509311217343 * 509311217343 := rfl
  have hBridge8 : (q11EdgeS004G023082P01LogY * q11EdgeS004G023082P01LogY) = N3.frac (1635765389687825937025) (259397916111408583979649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P01LogY ^ 2) = (q11EdgeS004G023082P01LogY * q11EdgeS004G023082P01LogY) := pow_two q11EdgeS004G023082P01LogY
  have hBridge10 : (q11EdgeS004G023082P01LogY ^ 2) = N3.frac (1635765389687825937025) (259397916111408583979649) := hBridge9.trans hBridge8
  have hInt11 : (67287278882941365030075746607318503814446163201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (259397916111408583979649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17454179923042178499189161812563606860242472456295796031328523516696449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2675728410100565044357081775094319265850625 : Int) * (1635765389687825937025 : Int) * (17454179923042178499189161812563606860242472456295796031328523516696449 : Int) = (4376863925446937709804398750858840126243142475806341224306890625 : Int) * 67287278882941365030075746607318503814446163201 * 259397916111408583979649 := rfl
  have hBridge15 : (q11EdgeS004G023082P01LogP2 * (q11EdgeS004G023082P01LogY ^ 2)) = N3.frac (4376863925446937709804398750858840126243142475806341224306890625) (17454179923042178499189161812563606860242472456295796031328523516696449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17454179923042178499189161812563606860242472456295796031328523516696449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17454179923042178499189161812563606860242472456295796031328523516696449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4376863925446937709804398750858840126243142475806341224306890625 : Int) * 17454179923042178499189161812563606860242472456295796031328523516696449 = (4376863925446937709804398750858840126243142475806341224306890625 : Int) * 17454179923042178499189161812563606860242472456295796031328523516696449 := rfl
  have hBridge19 : (q11EdgeS004G023082P01LogP2 * (q11EdgeS004G023082P01LogY ^ 2)) = q11EdgeS004G023082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P01LogY ^ 2) 2 q11EdgeS004G023082P01LogP2 q11EdgeS004G023082P01LogP3 q11EdgeS004G023082P01LogP2_exact hBridge19
theorem q11EdgeS004G023082P01LogP4_exact : (q11EdgeS004G023082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G023082P01LogP4 := by
  have hBridge1 : q11EdgeS004G023082P01LogP4 = N3.frac (7159522524619297592488421108772742803469144293857641607847172243629350875304812890625) (4527577899470726952541824327221860528037786828035348359889811675633104773972568958829926566401) := rfl
  have hBridge2 : q11EdgeS004G023082P01LogP3 = N3.frac (4376863925446937709804398750858840126243142475806341224306890625) (17454179923042178499189161812563606860242472456295796031328523516696449) := rfl
  have hBridge3 : q11EdgeS004G023082P01LogY = N3.frac (-40444596545) (509311217343) := rfl
  have hInt4 : (509311217343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (509311217343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (259397916111408583979649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-40444596545 : Int) * (-40444596545 : Int) * (259397916111408583979649 : Int) = (1635765389687825937025 : Int) * 509311217343 * 509311217343 := rfl
  have hBridge8 : (q11EdgeS004G023082P01LogY * q11EdgeS004G023082P01LogY) = N3.frac (1635765389687825937025) (259397916111408583979649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P01LogY ^ 2) = (q11EdgeS004G023082P01LogY * q11EdgeS004G023082P01LogY) := pow_two q11EdgeS004G023082P01LogY
  have hBridge10 : (q11EdgeS004G023082P01LogY ^ 2) = N3.frac (1635765389687825937025) (259397916111408583979649) := hBridge9.trans hBridge8
  have hInt11 : (17454179923042178499189161812563606860242472456295796031328523516696449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (259397916111408583979649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4527577899470726952541824327221860528037786828035348359889811675633104773972568958829926566401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4376863925446937709804398750858840126243142475806341224306890625 : Int) * (1635765389687825937025 : Int) * (4527577899470726952541824327221860528037786828035348359889811675633104773972568958829926566401 : Int) = (7159522524619297592488421108772742803469144293857641607847172243629350875304812890625 : Int) * 17454179923042178499189161812563606860242472456295796031328523516696449 * 259397916111408583979649 := rfl
  have hBridge15 : (q11EdgeS004G023082P01LogP3 * (q11EdgeS004G023082P01LogY ^ 2)) = N3.frac (7159522524619297592488421108772742803469144293857641607847172243629350875304812890625) (4527577899470726952541824327221860528037786828035348359889811675633104773972568958829926566401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4527577899470726952541824327221860528037786828035348359889811675633104773972568958829926566401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4527577899470726952541824327221860528037786828035348359889811675633104773972568958829926566401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7159522524619297592488421108772742803469144293857641607847172243629350875304812890625 : Int) * 4527577899470726952541824327221860528037786828035348359889811675633104773972568958829926566401 = (7159522524619297592488421108772742803469144293857641607847172243629350875304812890625 : Int) * 4527577899470726952541824327221860528037786828035348359889811675633104773972568958829926566401 := rfl
  have hBridge19 : (q11EdgeS004G023082P01LogP3 * (q11EdgeS004G023082P01LogY ^ 2)) = q11EdgeS004G023082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P01LogY ^ 2) 3 q11EdgeS004G023082P01LogP3 q11EdgeS004G023082P01LogP4 q11EdgeS004G023082P01LogP3_exact hBridge19
theorem q11EdgeS004G023082P01LogP5_exact : (q11EdgeS004G023082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G023082P01LogP5 := by
  have hBridge1 : q11EdgeS004G023082P01LogP5 = N3.frac (11711299152462652692431447630938131795118056631914665029880279448524476747831397604204454437111439462890625) (1174444272154775117131967434720643775477022940835509784288607801276394299314969378067887397047935685021569550631173249) := rfl
  have hBridge2 : q11EdgeS004G023082P01LogP4 = N3.frac (7159522524619297592488421108772742803469144293857641607847172243629350875304812890625) (4527577899470726952541824327221860528037786828035348359889811675633104773972568958829926566401) := rfl
  have hBridge3 : q11EdgeS004G023082P01LogY = N3.frac (-40444596545) (509311217343) := rfl
  have hInt4 : (509311217343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (509311217343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (259397916111408583979649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-40444596545 : Int) * (-40444596545 : Int) * (259397916111408583979649 : Int) = (1635765389687825937025 : Int) * 509311217343 * 509311217343 := rfl
  have hBridge8 : (q11EdgeS004G023082P01LogY * q11EdgeS004G023082P01LogY) = N3.frac (1635765389687825937025) (259397916111408583979649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P01LogY ^ 2) = (q11EdgeS004G023082P01LogY * q11EdgeS004G023082P01LogY) := pow_two q11EdgeS004G023082P01LogY
  have hBridge10 : (q11EdgeS004G023082P01LogY ^ 2) = N3.frac (1635765389687825937025) (259397916111408583979649) := hBridge9.trans hBridge8
  have hInt11 : (4527577899470726952541824327221860528037786828035348359889811675633104773972568958829926566401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (259397916111408583979649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1174444272154775117131967434720643775477022940835509784288607801276394299314969378067887397047935685021569550631173249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7159522524619297592488421108772742803469144293857641607847172243629350875304812890625 : Int) * (1635765389687825937025 : Int) * (1174444272154775117131967434720643775477022940835509784288607801276394299314969378067887397047935685021569550631173249 : Int) = (11711299152462652692431447630938131795118056631914665029880279448524476747831397604204454437111439462890625 : Int) * 4527577899470726952541824327221860528037786828035348359889811675633104773972568958829926566401 * 259397916111408583979649 := rfl
  have hBridge15 : (q11EdgeS004G023082P01LogP4 * (q11EdgeS004G023082P01LogY ^ 2)) = N3.frac (11711299152462652692431447630938131795118056631914665029880279448524476747831397604204454437111439462890625) (1174444272154775117131967434720643775477022940835509784288607801276394299314969378067887397047935685021569550631173249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1174444272154775117131967434720643775477022940835509784288607801276394299314969378067887397047935685021569550631173249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1174444272154775117131967434720643775477022940835509784288607801276394299314969378067887397047935685021569550631173249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11711299152462652692431447630938131795118056631914665029880279448524476747831397604204454437111439462890625 : Int) * 1174444272154775117131967434720643775477022940835509784288607801276394299314969378067887397047935685021569550631173249 = (11711299152462652692431447630938131795118056631914665029880279448524476747831397604204454437111439462890625 : Int) * 1174444272154775117131967434720643775477022940835509784288607801276394299314969378067887397047935685021569550631173249 := rfl
  have hBridge19 : (q11EdgeS004G023082P01LogP4 * (q11EdgeS004G023082P01LogY ^ 2)) = q11EdgeS004G023082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P01LogY ^ 2) 4 q11EdgeS004G023082P01LogP4 q11EdgeS004G023082P01LogP5 q11EdgeS004G023082P01LogP4_exact hBridge19
theorem q11EdgeS004G023082P01LogP6_exact : (q11EdgeS004G023082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G023082P01LogP6 := by
  have hBridge1 : q11EdgeS004G023082P01LogP6 = N3.frac (19156937821878776702729736714343441183101793089207944480750531929560749018688079481180123141681638762250329050487431855712890625) (304648396785928668156461258801885842164698346067231765741341434309234604088082308423203105345444117760124274856783359393010440004874409209601) := rfl
  have hBridge2 : q11EdgeS004G023082P01LogP5 = N3.frac (11711299152462652692431447630938131795118056631914665029880279448524476747831397604204454437111439462890625) (1174444272154775117131967434720643775477022940835509784288607801276394299314969378067887397047935685021569550631173249) := rfl
  have hBridge3 : q11EdgeS004G023082P01LogY = N3.frac (-40444596545) (509311217343) := rfl
  have hInt4 : (509311217343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (509311217343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (259397916111408583979649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-40444596545 : Int) * (-40444596545 : Int) * (259397916111408583979649 : Int) = (1635765389687825937025 : Int) * 509311217343 * 509311217343 := rfl
  have hBridge8 : (q11EdgeS004G023082P01LogY * q11EdgeS004G023082P01LogY) = N3.frac (1635765389687825937025) (259397916111408583979649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P01LogY ^ 2) = (q11EdgeS004G023082P01LogY * q11EdgeS004G023082P01LogY) := pow_two q11EdgeS004G023082P01LogY
  have hBridge10 : (q11EdgeS004G023082P01LogY ^ 2) = N3.frac (1635765389687825937025) (259397916111408583979649) := hBridge9.trans hBridge8
  have hInt11 : (1174444272154775117131967434720643775477022940835509784288607801276394299314969378067887397047935685021569550631173249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (259397916111408583979649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (304648396785928668156461258801885842164698346067231765741341434309234604088082308423203105345444117760124274856783359393010440004874409209601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11711299152462652692431447630938131795118056631914665029880279448524476747831397604204454437111439462890625 : Int) * (1635765389687825937025 : Int) * (304648396785928668156461258801885842164698346067231765741341434309234604088082308423203105345444117760124274856783359393010440004874409209601 : Int) = (19156937821878776702729736714343441183101793089207944480750531929560749018688079481180123141681638762250329050487431855712890625 : Int) * 1174444272154775117131967434720643775477022940835509784288607801276394299314969378067887397047935685021569550631173249 * 259397916111408583979649 := rfl
  have hBridge15 : (q11EdgeS004G023082P01LogP5 * (q11EdgeS004G023082P01LogY ^ 2)) = N3.frac (19156937821878776702729736714343441183101793089207944480750531929560749018688079481180123141681638762250329050487431855712890625) (304648396785928668156461258801885842164698346067231765741341434309234604088082308423203105345444117760124274856783359393010440004874409209601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (304648396785928668156461258801885842164698346067231765741341434309234604088082308423203105345444117760124274856783359393010440004874409209601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (304648396785928668156461258801885842164698346067231765741341434309234604088082308423203105345444117760124274856783359393010440004874409209601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19156937821878776702729736714343441183101793089207944480750531929560749018688079481180123141681638762250329050487431855712890625 : Int) * 304648396785928668156461258801885842164698346067231765741341434309234604088082308423203105345444117760124274856783359393010440004874409209601 = (19156937821878776702729736714343441183101793089207944480750531929560749018688079481180123141681638762250329050487431855712890625 : Int) * 304648396785928668156461258801885842164698346067231765741341434309234604088082308423203105345444117760124274856783359393010440004874409209601 := rfl
  have hBridge19 : (q11EdgeS004G023082P01LogP5 * (q11EdgeS004G023082P01LogY ^ 2)) = q11EdgeS004G023082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P01LogY ^ 2) 5 q11EdgeS004G023082P01LogP5 q11EdgeS004G023082P01LogP6 q11EdgeS004G023082P01LogP5_exact hBridge19
def q11EdgeS004G023082P01LogPositive : QI := ⟨((674626521305 : Rat) / 549755813888), ((337313260653 : Rat) / 274877906944)⟩
theorem q11EdgeS004G023082P01LogPositive_exact : logPos q11EdgeS004G023082P01LogArgument q11EdgeS004G023082P01LogK = q11EdgeS004G023082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G023082P01LogArgument q11EdgeS004G023082P01LogK q11EdgeS004G023082P01LogDown q11EdgeS004G023082P01LogUp q11EdgeS004G023082P01LogY q11EdgeS004G023082P01LogH0 q11EdgeS004G023082P01LogP6 q11EdgeS004G023082P01LogPositive
    q11EdgeS004G023082P01LogDown_exact q11EdgeS004G023082P01LogUp_exact q11EdgeS004G023082P01LogY_exact q11EdgeS004G023082P01LogH0_exact q11EdgeS004G023082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082P01LogDown = N3.frac (234433310399) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G023082P01LogUp = N3.frac (937733241597) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G023082P01LogY = N3.frac (-40444596545) (509311217343) := rfl
  have hBridge7 : q11EdgeS004G023082P01LogH0 = N3.frac (3356408154927082594402196131608036343904355121127126234835905449106073758735884862123054904988313651233058751431237524) (3349341072441395704413388610129243359693732090530898273711955581417865223972320078193604798988557323950402051800012599) := rfl
  have hBridge8 : q11EdgeS004G023082P01LogP6 = N3.frac (19156937821878776702729736714343441183101793089207944480750531929560749018688079481180123141681638762250329050487431855712890625) (304648396785928668156461258801885842164698346067231765741341434309234604088082308423203105345444117760124274856783359393010440004874409209601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (234433310399 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 234433310398 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G023082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (509311217343 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 509311217342 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-40444596545 : Int) * 1 < (0 : Int) * 509311217343 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40444596544 rfl
  have hBridge16 : q11EdgeS004G023082P01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G023082P01LogY) = N3.frac (40444596545) (509311217343) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-40444596545) (509311217343))
  have hInt18 : (509311217343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3349341072441395704413388610129243359693732090530898273711955581417865223972320078193604798988557323950402051800012599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1705856978902036395240753950732655756089113910675196082939533312505076287189647685160825808610308945788517678756549361179427304457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-40444596545 : Int) * (3356408154927082594402196131608036343904355121127126234835905449106073758735884862123054904988313651233058751431237524 : Int) * (1705856978902036395240753950732655756089113910675196082939533312505076287189647685160825808610308945788517678756549361179427304457 : Int) = (-135748573666373709424488698004846752008908512942391226223223120168862184081084532462139907775135653564036902967917842968244754580 : Int) * 509311217343 * 3349341072441395704413388610129243359693732090530898273711955581417865223972320078193604798988557323950402051800012599 := rfl
  have hBridge22 : (q11EdgeS004G023082P01LogY * q11EdgeS004G023082P01LogH0) = N3.frac (-135748573666373709424488698004846752008908512942391226223223120168862184081084532462139907775135653564036902967917842968244754580) (1705856978902036395240753950732655756089113910675196082939533312505076287189647685160825808610308945788517678756549361179427304457) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1705856978902036395240753950732655756089113910675196082939533312505076287189647685160825808610308945788517678756549361179427304457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1705856978902036395240753950732655756089113910675196082939533312505076287189647685160825808610308945788517678756549361179427304457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-135748573666373709424488698004846752008908512942391226223223120168862184081084532462139907775135653564036902967917842968244754580 : Int) * (1705856978902036395240753950732655756089113910675196082939533312505076287189647685160825808610308945788517678756549361179427304457 : Int) = (-271497147332747418848977396009693504017817025884782452446446240337724368162169064924279815550271307128073805935835685936489509160 : Int) * 1 * 1705856978902036395240753950732655756089113910675196082939533312505076287189647685160825808610308945788517678756549361179427304457 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G023082P01LogY * q11EdgeS004G023082P01LogH0)) = N3.frac (-271497147332747418848977396009693504017817025884782452446446240337724368162169064924279815550271307128073805935835685936489509160) (1705856978902036395240753950732655756089113910675196082939533312505076287189647685160825808610308945788517678756549361179427304457) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (509311217343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (304648396785928668156461258801885842164698346067231765741341434309234604088082308423203105345444117760124274856783359393010440004874409209601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (155160845828634618551529963311406651937019272935880507131842008769841942514681844901403156410826014155387540890273459753679220764390652208369815753310143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40444596545 : Int) * (19156937821878776702729736714343441183101793089207944480750531929560749018688079481180123141681638762250329050487431855712890625 : Int) * (155160845828634618551529963311406651937019272935880507131842008769841942514681844901403156410826014155387540890273459753679220764390652208369815753310143 : Int) = (774794621243538197640049601585694393217489493159084508132714782685224853128844039817223000938731752573647734740457116997488514683837890625 : Int) * 509311217343 * 304648396785928668156461258801885842164698346067231765741341434309234604088082308423203105345444117760124274856783359393010440004874409209601 := rfl
  have hBridge32 : ((-q11EdgeS004G023082P01LogY) * q11EdgeS004G023082P01LogP6) = N3.frac (774794621243538197640049601585694393217489493159084508132714782685224853128844039817223000938731752573647734740457116997488514683837890625) (155160845828634618551529963311406651937019272935880507131842008769841942514681844901403156410826014155387540890273459753679220764390652208369815753310143) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (509311217343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (509311217343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (259397916111408583979649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-40444596545 : Int) * (-40444596545 : Int) * (259397916111408583979649 : Int) = (1635765389687825937025 : Int) * 509311217343 * 509311217343 := rfl
  have hBridge37 : (q11EdgeS004G023082P01LogY * q11EdgeS004G023082P01LogY) = N3.frac (1635765389687825937025) (259397916111408583979649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G023082P01LogY ^ 2) = (q11EdgeS004G023082P01LogY * q11EdgeS004G023082P01LogY) := pow_two q11EdgeS004G023082P01LogY
  have hBridge39 : (q11EdgeS004G023082P01LogY ^ 2) = N3.frac (1635765389687825937025) (259397916111408583979649) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (259397916111408583979649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (259397916111408583979649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 259397916111408583979649 - (1635765389687825937025 : Int) * 1) * (259397916111408583979649 : Int) = (257762150721720758042624 : Int) * 1 * 259397916111408583979649 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G023082P01LogY ^ 2)) = N3.frac (257762150721720758042624) (259397916111408583979649) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (155160845828634618551529963311406651937019272935880507131842008769841942514681844901403156410826014155387540890273459753679220764390652208369815753310143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (259397916111408583979649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (154182400260351171150734883846458774190379095397342697963616414569170395664669568118747635244055659394774562486398389627016565434177753102427242226515968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (257762150721720758042624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (774794621243538197640049601585694393217489493159084508132714782685224853128844039817223000938731752573647734740457116997488514683837890625 : Int) * 259397916111408583979649 * (154182400260351171150734883846458774190379095397342697963616414569170395664669568118747635244055659394774562486398389627016565434177753102427242226515968 : Int) = (774794621243538197640049601585694393217489493159084508132714782685224853128844039817223000938731752573647734740457116997488514683837890625 : Int) * 155160845828634618551529963311406651937019272935880507131842008769841942514681844901403156410826014155387540890273459753679220764390652208369815753310143 * (257762150721720758042624 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G023082P01LogY) * q11EdgeS004G023082P01LogP6) / ((1 : Rat) - (q11EdgeS004G023082P01LogY ^ 2))) = N3.frac (774794621243538197640049601585694393217489493159084508132714782685224853128844039817223000938731752573647734740457116997488514683837890625) (154182400260351171150734883846458774190379095397342697963616414569170395664669568118747635244055659394774562486398389627016565434177753102427242226515968) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (154182400260351171150734883846458774190379095397342697963616414569170395664669568118747635244055659394774562486398389627016565434177753102427242226515968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (77091200130175585575367441923229387095189547698671348981808207284585197832334784059373817622027829697387281243199194813508282717088876551213621113257984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (774794621243538197640049601585694393217489493159084508132714782685224853128844039817223000938731752573647734740457116997488514683837890625 : Int) * (77091200130175585575367441923229387095189547698671348981808207284585197832334784059373817622027829697387281243199194813508282717088876551213621113257984 : Int) = (774794621243538197640049601585694393217489493159084508132714782685224853128844039817223000938731752573647734740457116997488514683837890625 : Int) * 1 * 154182400260351171150734883846458774190379095397342697963616414569170395664669568118747635244055659394774562486398389627016565434177753102427242226515968 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G023082P01LogY) * q11EdgeS004G023082P01LogP6) / ((1 : Rat) - (q11EdgeS004G023082P01LogY ^ 2)))) = N3.frac (774794621243538197640049601585694393217489493159084508132714782685224853128844039817223000938731752573647734740457116997488514683837890625) (77091200130175585575367441923229387095189547698671348981808207284585197832334784059373817622027829697387281243199194813508282717088876551213621113257984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G023082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G023082P01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G023082P01LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G023082P01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((937733241597 : Int) * 274877906944 - (234433310399 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS004G023082P01LogUp - q11EdgeS004G023082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (937733241596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (234433310399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (937733241596 : Int) = (1 : Int) * 1099511627776 * (234433310399 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G023082P01LogUp - q11EdgeS004G023082P01LogDown) / q11EdgeS004G023082P01LogDown) = N3.frac (1) (937733241596) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1705856978902036395240753950732655756089113910675196082939533312505076287189647685160825808610308945788517678756549361179427304457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (77091200130175585575367441923229387095189547698671348981808207284585197832334784059373817622027829697387281243199194813508282717088876551213621113257984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (5936022410023520089303293028088662806329595172797693871599231960913060233089778372571783956896142886698820655726338000640137769215843494443448825720864768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-271497147332747418848977396009693504017817025884782452446446240337724368162169064924279815550271307128073805935835685936489509160 : Int) * 77091200130175585575367441923229387095189547698671348981808207284585197832334784059373817622027829697387281243199194813508282717088876551213621113257984 - (774794621243538197640049601585694393217489493159084508132714782685224853128844039817223000938731752573647734740457116997488514683837890625 : Int) * 1705856978902036395240753950732655756089113910675196082939533312505076287189647685160825808610308945788517678756549361179427304457) * (5936022410023520089303293028088662806329595172797693871599231960913060233089778372571783956896142886698820655726338000640137769215843494443448825720864768 : Int) = (-944752796252621364615491364337698009393328468131868331345405586493676649028286170330275266224855283123803501176325470682991911244133592894991629116461965 : Int) * 1705856978902036395240753950732655756089113910675196082939533312505076287189647685160825808610308945788517678756549361179427304457 * 77091200130175585575367441923229387095189547698671348981808207284585197832334784059373817622027829697387281243199194813508282717088876551213621113257984 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G023082P01LogY * q11EdgeS004G023082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G023082P01LogY) * q11EdgeS004G023082P01LogP6) / ((1 : Rat) - (q11EdgeS004G023082P01LogY ^ 2))))) = N3.frac (-944752796252621364615491364337698009393328468131868331345405586493676649028286170330275266224855283123803501176325470682991911244133592894991629116461965) (5936022410023520089303293028088662806329595172797693871599231960913060233089778372571783956896142886698820655726338000640137769215843494443448825720864768) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G023082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (5936022410023520089303293028088662806329595172797693871599231960913060233089778372571783956896142886698820655726338000640137769215843494443448825720864768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2830516057025680584575315965694743540921018206023070274161926250893144718689812837873355844924994891499910667288941383667057880981370684835171139584000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-944752796252621364615491364337698009393328468131868331345405586493676649028286170330275266224855283123803501176325470682991911244133592894991629116461965 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 5936022410023520089303293028088662806329595172797693871599231960913060233089778372571783956896142886698820655726338000640137769215843494443448825720864768) * (2830516057025680584575315965694743540921018206023070274161926250893144718689812837873355844924994891499910667288941383667057880981370684835171139584000000000000000000000 : Int) = (3473435210344451814988180202118793769885736444187550322576657492735477647967528002416417939137494685190518012886728293694237612310555477428817778987199183967045946684431 : Int) * 5936022410023520089303293028088662806329595172797693871599231960913060233089778372571783956896142886698820655726338000640137769215843494443448825720864768 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G023082P01LogY * q11EdgeS004G023082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G023082P01LogY) * q11EdgeS004G023082P01LogP6) / ((1 : Rat) - (q11EdgeS004G023082P01LogY ^ 2))))) + ((q11EdgeS004G023082P01LogK : Rat) * L2.lo)) = N3.frac (3473435210344451814988180202118793769885736444187550322576657492735477647967528002416417939137494685190518012886728293694237612310555477428817778987199183967045946684431) (2830516057025680584575315965694743540921018206023070274161926250893144718689812837873355844924994891499910667288941383667057880981370684835171139584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1705856978902036395240753950732655756089113910675196082939533312505076287189647685160825808610308945788517678756549361179427304457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (77091200130175585575367441923229387095189547698671348981808207284585197832334784059373817622027829697387281243199194813508282717088876551213621113257984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (5936022410023520089303293028088662806329595172797693871599231960913060233089778372571783956896142886698820655726338000640137769215843494443448825720864768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-271497147332747418848977396009693504017817025884782452446446240337724368162169064924279815550271307128073805935835685936489509160 : Int) * 77091200130175585575367441923229387095189547698671348981808207284585197832334784059373817622027829697387281243199194813508282717088876551213621113257984 + (774794621243538197640049601585694393217489493159084508132714782685224853128844039817223000938731752573647734740457116997488514683837890625 : Int) * 1705856978902036395240753950732655756089113910675196082939533312505076287189647685160825808610308945788517678756549361179427304457) * (5936022410023520089303293028088662806329595172797693871599231960913060233089778372571783956896142886698820655726338000640137769215843494443448825720864768 : Int) = (-944752796252502046243819859455261441754684271195312837963459087479424210951752645702893424242723430781658936486429128931841880848115979663730318081305715 : Int) * 1705856978902036395240753950732655756089113910675196082939533312505076287189647685160825808610308945788517678756549361179427304457 * 77091200130175585575367441923229387095189547698671348981808207284585197832334784059373817622027829697387281243199194813508282717088876551213621113257984 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G023082P01LogY * q11EdgeS004G023082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G023082P01LogY) * q11EdgeS004G023082P01LogP6) / ((1 : Rat) - (q11EdgeS004G023082P01LogY ^ 2))))) = N3.frac (-944752796252502046243819859455261441754684271195312837963459087479424210951752645702893424242723430781658936486429128931841880848115979663730318081305715) (5936022410023520089303293028088662806329595172797693871599231960913060233089778372571783956896142886698820655726338000640137769215843494443448825720864768) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (5936022410023520089303293028088662806329595172797693871599231960913060233089778372571783956896142886698820655726338000640137769215843494443448825720864768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (937733241596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (5936022410023520089303293028088662806329595172797693871599231960913060233089778372571783956896142886698820655726338000640137769215843494443448825720864768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-944752796252502046243819859455261441754684271195312837963459087479424210951752645702893424242723430781658936486429128931841880848115979663730318081305715 : Int) * 937733241596 + (1 : Int) * 5936022410023520089303293028088662806329595172797693871599231960913060233089778372571783956896142886698820655726338000640137769215843494443448825720864768) * (5936022410023520089303293028088662806329595172797693871599231960913060233089778372571783956896142886698820655726338000640137769215843494443448825720864768 : Int) = (-944752796246171863899083365879429737973914738516465470862174189038638925309729606881723974801019367216698332725575245738575168425522892590526774048238707 : Int) * 5936022410023520089303293028088662806329595172797693871599231960913060233089778372571783956896142886698820655726338000640137769215843494443448825720864768 * 937733241596 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G023082P01LogY * q11EdgeS004G023082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G023082P01LogY) * q11EdgeS004G023082P01LogP6) / ((1 : Rat) - (q11EdgeS004G023082P01LogY ^ 2))))) + ((q11EdgeS004G023082P01LogUp - q11EdgeS004G023082P01LogDown) / q11EdgeS004G023082P01LogDown)) = N3.frac (-944752796246171863899083365879429737973914738516465470862174189038638925309729606881723974801019367216698332725575245738575168425522892590526774048238707) (5936022410023520089303293028088662806329595172797693871599231960913060233089778372571783956896142886698820655726338000640137769215843494443448825720864768) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G023082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (5936022410023520089303293028088662806329595172797693871599231960913060233089778372571783956896142886698820655726338000640137769215843494443448825720864768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2830516057025680584575315965694743540921018206023070274161926250893144718689812837873355844924994891499910667288941383667057880981370684835171139584000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-944752796246171863899083365879429737973914738516465470862174189038638925309729606881723974801019367216698332725575245738575168425522892590526774048238707 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 5936022410023520089303293028088662806329595172797693871599231960913060233089778372571783956896142886698820655726338000640137769215843494443448825720864768) * (2830516057025680584575315965694743540921018206023070274161926250893144718689812837873355844924994891499910667288941383667057880981370684835171139584000000000000000000000 : Int) = (3473435210347527176587282243019174529886928687606997356504522801402008787084652096125589907545132983536202415526376021049152460700211246922752949450119823476669902244849 : Int) * 5936022410023520089303293028088662806329595172797693871599231960913060233089778372571783956896142886698820655726338000640137769215843494443448825720864768 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G023082P01LogY * q11EdgeS004G023082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G023082P01LogY) * q11EdgeS004G023082P01LogP6) / ((1 : Rat) - (q11EdgeS004G023082P01LogY ^ 2))))) + ((q11EdgeS004G023082P01LogUp - q11EdgeS004G023082P01LogDown) / q11EdgeS004G023082P01LogDown)) + ((q11EdgeS004G023082P01LogK : Rat) * L2.hi)) = N3.frac (3473435210347527176587282243019174529886928687606997356504522801402008787084652096125589907545132983536202415526376021049152460700211246922752949450119823476669902244849) (2830516057025680584575315965694743540921018206023070274161926250893144718689812837873355844924994891499910667288941383667057880981370684835171139584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2830516057025680584575315965694743540921018206023070274161926250893144718689812837873355844924994891499910667288941383667057880981370684835171139584000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1349253042610 : Int) * 2830516057025680584575315965694743540921018206023070274161926250893144718689812837873355844924994891499910667288941383667057880981370684835171139584000000000000000000000 ≤ (3473435210344451814988180202118793769885736444187550322576657492735477647967528002416417939137494685190518012886728293694237612310555477428817778987199183967045946684431 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1941373103803106815908516977384791097348233743348700542806182018358107615673334031917394193413846646936008988064988401808820172398216921731373756505569981181639006355456 rfl
  have hInt115 : (3473435210344451814988180202118793769885736444187550322576657492735477647967528002416417939137494685190518012886728293694237612310555477428817778987199183967045946684431 : Int) * 1099511627776 < ((1349253042610 : Int)+1) * 2830516057025680584575315965694743540921018206023070274161926250893144718689812837873355844924994891499910667288941383667057880981370684835171139584000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 889142953222573768666798988309952443572784462674369731355744232535037103016478805955961651511148244563901679223952981858237708583153763103797383078430018818360993644543 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G023082P01LogY * q11EdgeS004G023082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G023082P01LogY) * q11EdgeS004G023082P01LogP6) / ((1 : Rat) - (q11EdgeS004G023082P01LogY ^ 2))))) + ((q11EdgeS004G023082P01LogK : Rat) * L2.lo))) = N3.frac (1349253042610) 1099511627776 := root129_rdn_cert (1349253042610 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2830516057025680584575315965694743540921018206023070274161926250893144718689812837873355844924994891499910667288941383667057880981370684835171139584000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1349253042612 : Int)-1) * 2830516057025680584575315965694743540921018206023070274161926250893144718689812837873355844924994891499910667288941383667057880981370684835171139584000000000000000000000 < (3473435210347527176587282243019174529886928687606997356504522801402008787084652096125589907545132983536202415526376021049152460700211246922752949450119823476669902244849 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2492252884605913561634579098792922819248648145167914765462588509525582686943953719036470474391037246529362179997514844924429728003349272398110415255103777060720501325823 rfl
  have hInt119 : (3473435210347527176587282243019174529886928687606997356504522801402008787084652096125589907545132983536202415526376021049152460700211246922752949450119823476669902244849 : Int) * 1099511627776 ≤ (1349253042612 : Int) * 2830516057025680584575315965694743540921018206023070274161926250893144718689812837873355844924994891499910667288941383667057880981370684835171139584000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 338263172419767022940736866901820721672370060855155508699337741367562031745859118836885370533957644970548487291426538742628152978021412437060724328896222939279498674176 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G023082P01LogY * q11EdgeS004G023082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G023082P01LogY) * q11EdgeS004G023082P01LogP6) / ((1 : Rat) - (q11EdgeS004G023082P01LogY ^ 2))))) + ((q11EdgeS004G023082P01LogUp - q11EdgeS004G023082P01LogDown) / q11EdgeS004G023082P01LogDown)) + ((q11EdgeS004G023082P01LogK : Rat) * L2.hi))) = N3.frac (1349253042612) 1099511627776 := root129_rup_cert (1349253042612 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G023082P01LogPositive.lo = N3.frac (674626521305) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G023082P01LogPositive.hi = N3.frac (337313260653) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1349253042610 : Int) * 549755813888 = (674626521305 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G023082P01LogY * q11EdgeS004G023082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G023082P01LogY) * q11EdgeS004G023082P01LogP6) / ((1 : Rat) - (q11EdgeS004G023082P01LogY ^ 2))))) + ((q11EdgeS004G023082P01LogK : Rat) * L2.lo))) = q11EdgeS004G023082P01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1349253042612 : Int) * 274877906944 = (337313260653 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G023082P01LogY * q11EdgeS004G023082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G023082P01LogY) * q11EdgeS004G023082P01LogP6) / ((1 : Rat) - (q11EdgeS004G023082P01LogY ^ 2))))) + ((q11EdgeS004G023082P01LogUp - q11EdgeS004G023082P01LogDown) / q11EdgeS004G023082P01LogDown)) + ((q11EdgeS004G023082P01LogK : Rat) * L2.hi))) = q11EdgeS004G023082P01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G023082P01LogValue : QI := ⟨((674626521305 : Rat) / 549755813888), ((337313260653 : Rat) / 274877906944)⟩
theorem q11EdgeS004G023082P01LogValue_exact : logI q11EdgeS004G023082P01LogArgument = q11EdgeS004G023082P01LogValue := by
  refine q11LogI082_exact q11EdgeS004G023082P01LogArgument q11EdgeS004G023082P01LogK q11EdgeS004G023082P01LogPositive q11EdgeS004G023082P01LogValue q11EdgeS004G023082P01LogK_exact q11EdgeS004G023082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082P01LogArgument = N3.frac (113741807095049012524843146595177349879969) (33341155543431286850044583150775006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (33341155543431286850044583150775006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33341155543431286850044583150775006249999 rfl
  have hInt7 : (0 : Int) * 33341155543431286850044583150775006250000 < (113741807095049012524843146595177349879969 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 113741807095049012524843146595177349879968 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G023082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G023082P01LogPositive.lo = N3.frac (674626521305) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G023082P01LogPositive.hi = N3.frac (337313260653) (274877906944) := rfl
  have hBridge11 : q11EdgeS004G023082P01LogValue.lo = N3.frac (674626521305) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G023082P01LogValue.hi = N3.frac (337313260653) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (674626521305 : Int) * 549755813888 = (674626521305 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G023082P01LogPositive.lo = q11EdgeS004G023082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (337313260653 : Int) * 274877906944 = (337313260653 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS004G023082P01LogPositive.hi = q11EdgeS004G023082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G023082P01AtanMagnitude : Rat := ((303569537422583126063 : Rat) / 146926318418750000000)
def q11EdgeS004G023082P01AtanReduced : Rat := ((146926318418750000000 : Rat) / 303569537422583126063)
def q11EdgeS004G023082P01AtanRatio : Rat := ((-9716900585083126063 : Rat) / 754065393263916252126)
def q11EdgeS004G023082P01AtanDown : Rat := ((-1771040893 : Rat) / 137438953472)
def q11EdgeS004G023082P01AtanUp : Rat := ((-14168327143 : Rat) / 1099511627776)
def q11EdgeS004G023082P01AtanIndex : Nat := 2
theorem q11EdgeS004G023082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G023082P01AtanArgument = q11EdgeS004G023082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS004G023082P01AtanArgument = N3.frac (303569537422583126063) (146926318418750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (146926318418750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 146926318418749999999 rfl
  have hInt5 : (0 : Int) * 146926318418750000000 ≤ (303569537422583126063 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 303569537422583126063 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G023082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G023082P01AtanMagnitude = N3.frac (303569537422583126063) (146926318418750000000) := rfl
  have hInt8 : (146926318418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (146926318418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (303569537422583126063 : Int) * 146926318418750000000 = (303569537422583126063 : Int) * 146926318418750000000 := rfl
  have hBridge11 : q11EdgeS004G023082P01AtanArgument = q11EdgeS004G023082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G023082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS004G023082P01AtanMagnitude = q11EdgeS004G023082P01AtanReduced := by
  have hBridge1 : q11EdgeS004G023082P01AtanMagnitude = N3.frac (303569537422583126063) (146926318418750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (146926318418750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 146926318418749999999 rfl
  have hInt5 : (1 : Int) * 146926318418750000000 < (303569537422583126063 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156643219003833126062 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G023082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (146926318418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (303569537422583126063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (303569537422583126063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 146926318418750000000 * (303569537422583126063 : Int) = (146926318418750000000 : Int) * 1 * (303569537422583126063 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G023082P01AtanMagnitude) = N3.frac (146926318418750000000) (303569537422583126063) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G023082P01AtanReduced = N3.frac (146926318418750000000) (303569537422583126063) := rfl
  have hInt14 : (303569537422583126063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (303569537422583126063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (146926318418750000000 : Int) * 303569537422583126063 = (146926318418750000000 : Int) * 303569537422583126063 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G023082P01AtanMagnitude) = q11EdgeS004G023082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G023082P01AtanIndex_exact : atIdx q11EdgeS004G023082P01AtanReduced = q11EdgeS004G023082P01AtanIndex := by
  have hBridge1 : q11EdgeS004G023082P01AtanReduced = N3.frac (146926318418750000000) (303569537422583126063) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (303569537422583126063 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 303569537422583126062 rfl
  have hInt12 : (1 : Int) * 303569537422583126063 ≤ (146926318418750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 871841009927416873937 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G023082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (303569537422583126063 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 303569537422583126062 rfl
  have hInt24 : (3 : Int) * 303569537422583126063 ≤ (146926318418750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 264701935082250621811 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G023082P01AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (303569537422583126063 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 303569537422583126062 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (146926318418750000000 : Int) * 8 < (5 : Int) * 303569537422583126063 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 342437139762915630314 rfl
  have hBridge37 : q11EdgeS004G023082P01AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G023082P01AtanIndex]
theorem q11EdgeS004G023082P01AtanRatio_exact : (q11EdgeS004G023082P01AtanReduced - (q11EdgeS004G023082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS004G023082P01AtanReduced * ((q11EdgeS004G023082P01AtanIndex : Rat) / 4)) = q11EdgeS004G023082P01AtanRatio := by
  have hBridge1 : q11EdgeS004G023082P01AtanReduced = N3.frac (146926318418750000000) (303569537422583126063) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G023082P01AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G023082P01AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G023082P01AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G023082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (303569537422583126063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (607139074845166252126 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((146926318418750000000 : Int) * 2 - (1 : Int) * 303569537422583126063) * (607139074845166252126 : Int) = (-9716900585083126063 : Int) * 303569537422583126063 * 2 := rfl
  have hBridge16 : (q11EdgeS004G023082P01AtanReduced - ((q11EdgeS004G023082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-9716900585083126063) (607139074845166252126) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (303569537422583126063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (303569537422583126063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (146926318418750000000 : Int) * (1 : Int) * (303569537422583126063 : Int) = (73463159209375000000 : Int) * 303569537422583126063 * 2 := rfl
  have hBridge22 : (q11EdgeS004G023082P01AtanReduced * ((q11EdgeS004G023082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (73463159209375000000) (303569537422583126063) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (303569537422583126063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (303569537422583126063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 303569537422583126063 + (73463159209375000000 : Int) * 1) * (303569537422583126063 : Int) = (377032696631958126063 : Int) * 1 * 303569537422583126063 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G023082P01AtanReduced * ((q11EdgeS004G023082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (377032696631958126063) (303569537422583126063) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (607139074845166252126 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (303569537422583126063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (754065393263916252126 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (377032696631958126063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-9716900585083126063 : Int) * 303569537422583126063 * (754065393263916252126 : Int) = (-9716900585083126063 : Int) * 607139074845166252126 * (377032696631958126063 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G023082P01AtanReduced - ((q11EdgeS004G023082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G023082P01AtanReduced * ((q11EdgeS004G023082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-9716900585083126063) (754065393263916252126) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G023082P01AtanRatio = N3.frac (-9716900585083126063) (754065393263916252126) := rfl
  have hInt35 : (754065393263916252126 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (754065393263916252126 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-9716900585083126063 : Int) * 754065393263916252126 = (-9716900585083126063 : Int) * 754065393263916252126 := rfl
  have hBridge38 : ((q11EdgeS004G023082P01AtanReduced - ((q11EdgeS004G023082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G023082P01AtanReduced * ((q11EdgeS004G023082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G023082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G023082P01AtanDown_exact : rdn q11EdgeS004G023082P01AtanRatio = q11EdgeS004G023082P01AtanDown := by
  have hBridge1 : q11EdgeS004G023082P01AtanRatio = N3.frac (-9716900585083126063) (754065393263916252126) := rfl
  have hInt2 : 0 < (754065393263916252126 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-14168327144 : Int) * 754065393263916252126 ≤ (-9716900585083126063 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 489864668939813182256 rfl
  have hInt4 : (-9716900585083126063 : Int) * 1099511627776 < ((-14168327144 : Int)+1) * 754065393263916252126 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 264200724324103069869 rfl
  have hBridge5 : (rdn q11EdgeS004G023082P01AtanRatio) = N3.frac (-14168327144) 1099511627776 := root129_rdn_cert (-14168327144 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G023082P01AtanDown = N3.frac (-1771040893) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-14168327144 : Int) * 137438953472 = (-1771040893 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G023082P01AtanRatio) = q11EdgeS004G023082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G023082P01AtanUp_exact : rup q11EdgeS004G023082P01AtanRatio = q11EdgeS004G023082P01AtanUp := by
  have hBridge1 : q11EdgeS004G023082P01AtanRatio = N3.frac (-9716900585083126063) (754065393263916252126) := rfl
  have hInt2 : 0 < (754065393263916252126 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-14168327143 : Int)-1) * 754065393263916252126 < (-9716900585083126063 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 489864668939813182255 rfl
  have hInt4 : (-9716900585083126063 : Int) * 1099511627776 ≤ (-14168327143 : Int) * 754065393263916252126 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 264200724324103069870 rfl
  have hBridge5 : (rup q11EdgeS004G023082P01AtanRatio) = N3.frac (-14168327143) 1099511627776 := root129_rup_cert (-14168327143 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G023082P01AtanUp = N3.frac (-14168327143) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-14168327143 : Int) * 1099511627776 = (-14168327143 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G023082P01AtanRatio) = q11EdgeS004G023082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G023082P01AtanH0 : Rat := ((8332543666089664409224418762809929358619662986212471184713211056097503171311123229275992144964502711147816703124237 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS004G023082P01AtanH1 : Rat := ((147033885880144511754930040014774156497059729719087251126793719727998712318465294855144531227 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS004G023082P01AtanH2 : Rat := ((4670256841864091026861887404178091053965098573081156905020086496780797 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS004G023082P01AtanH3 : Rat := ((35319818885055291021344673519390732986363054575 : Rat) / (693 * 2 ^ 148))
def q11EdgeS004G023082P01AtanH4 : Rat := ((207755895973662285265583 : Rat) / (99 * 2 ^ 74))
def q11EdgeS004G023082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G023082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G023082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G023082P01AtanP1 : Rat := ((3136585844678237449 : Rat) / (1 * 2 ^ 74))
def q11EdgeS004G023082P01AtanP2 : Rat := ((9838170761035892299268149949226027601 : Rat) / (1 * 2 ^ 148))
def q11EdgeS004G023082P01AtanP3 : Rat := ((30858267146592502401584462881306051518162420728505829849 : Rat) / (1 * 2 ^ 222))
def q11EdgeS004G023082P01AtanP4 : Rat := ((96789603923301548259411237315225033086055163919744610578412573174413815201 : Rat) / (1 * 2 ^ 296))
def q11EdgeS004G023082P01AtanP5 : Rat := ((303588901577840832068412560486672872290764096254997149485745954420681473856828872736283662249 : Rat) / (1 * 2 ^ 370))
def q11EdgeS004G023082P01AtanP6 : Rat := ((952232651290470180101830917644409410390069723656868100242122360585662729720738800625320686052893283980139362801 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS004G023082P01AtanH6_exact : hsum (-q11EdgeS004G023082P01AtanDown ^ 2) 6 0 = q11EdgeS004G023082P01AtanH6 := by
  have hBridge1 : q11EdgeS004G023082P01AtanDown = N3.frac (-1771040893) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1771040893 : Int) * (-1771040893 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (3136585844678237449 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G023082P01AtanDown * q11EdgeS004G023082P01AtanDown) = N3.frac (3136585844678237449) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P01AtanDown ^ 2) = (q11EdgeS004G023082P01AtanDown * q11EdgeS004G023082P01AtanDown) := pow_two q11EdgeS004G023082P01AtanDown
  have hBridge8 : (q11EdgeS004G023082P01AtanDown ^ 2) = N3.frac (3136585844678237449) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082P01AtanDown ^ 2)) = N3.frac (-3136585844678237449) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3136585844678237449) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G023082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G023082P01AtanH5_exact : hsum (-q11EdgeS004G023082P01AtanDown ^ 2) 5 1 = q11EdgeS004G023082P01AtanH5 := by
  have hBridge1 : q11EdgeS004G023082P01AtanDown = N3.frac (-1771040893) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1771040893 : Int) * (-1771040893 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (3136585844678237449 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G023082P01AtanDown * q11EdgeS004G023082P01AtanDown) = N3.frac (3136585844678237449) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P01AtanDown ^ 2) = (q11EdgeS004G023082P01AtanDown * q11EdgeS004G023082P01AtanDown) := pow_two q11EdgeS004G023082P01AtanDown
  have hBridge8 : (q11EdgeS004G023082P01AtanDown ^ 2) = N3.frac (3136585844678237449) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082P01AtanDown ^ 2)) = N3.frac (-3136585844678237449) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3136585844678237449) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G023082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3136585844678237449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G023082P01AtanDown ^ 2)) * q11EdgeS004G023082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G023082P01AtanDown ^ 2)) * q11EdgeS004G023082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G023082P01AtanDown ^ 2)) * q11EdgeS004G023082P01AtanH6)) = q11EdgeS004G023082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G023082P01AtanDown ^ 2) 5 0 q11EdgeS004G023082P01AtanH6 q11EdgeS004G023082P01AtanH5 q11EdgeS004G023082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a09a97d7bf75c3a7 : q11EdgeS004G023082P01AtanH4 = N3.frac (207755895973662285265583) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS004G023082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P01AtanH4_exact : hsum (-q11EdgeS004G023082P01AtanDown ^ 2) 4 2 = q11EdgeS004G023082P01AtanH4 := by
  have hBridge1 : q11EdgeS004G023082P01AtanDown = N3.frac (-1771040893) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1771040893 : Int) * (-1771040893 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (3136585844678237449 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G023082P01AtanDown * q11EdgeS004G023082P01AtanDown) = N3.frac (3136585844678237449) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P01AtanDown ^ 2) = (q11EdgeS004G023082P01AtanDown * q11EdgeS004G023082P01AtanDown) := pow_two q11EdgeS004G023082P01AtanDown
  have hBridge8 : (q11EdgeS004G023082P01AtanDown ^ 2) = N3.frac (3136585844678237449) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082P01AtanDown ^ 2)) = N3.frac (-3136585844678237449) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3136585844678237449) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082P01AtanH4 = N3.frac (207755895973662285265583) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_a09a97d7bf75c3a7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G023082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3136585844678237449 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-3136585844678237449 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G023082P01AtanDown ^ 2)) * q11EdgeS004G023082P01AtanH5) = N3.frac (-3136585844678237449) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-3136585844678237449 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207755895973662285265583 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G023082P01AtanDown ^ 2)) * q11EdgeS004G023082P01AtanH5)) = N3.frac (207755895973662285265583) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207755895973662285265583 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207755895973662285265583 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G023082P01AtanDown ^ 2)) * q11EdgeS004G023082P01AtanH5)) = q11EdgeS004G023082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G023082P01AtanDown ^ 2) 4 1 q11EdgeS004G023082P01AtanH5 q11EdgeS004G023082P01AtanH4 q11EdgeS004G023082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_572204b1cb07fb11 : q11EdgeS004G023082P01AtanH3 = N3.frac (35319818885055291021344673519390732986363054575) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS004G023082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P01AtanH3_exact : hsum (-q11EdgeS004G023082P01AtanDown ^ 2) 3 3 = q11EdgeS004G023082P01AtanH3 := by
  have hBridge1 : q11EdgeS004G023082P01AtanDown = N3.frac (-1771040893) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1771040893 : Int) * (-1771040893 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (3136585844678237449 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G023082P01AtanDown * q11EdgeS004G023082P01AtanDown) = N3.frac (3136585844678237449) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P01AtanDown ^ 2) = (q11EdgeS004G023082P01AtanDown * q11EdgeS004G023082P01AtanDown) := pow_two q11EdgeS004G023082P01AtanDown
  have hBridge8 : (q11EdgeS004G023082P01AtanDown ^ 2) = N3.frac (3136585844678237449) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082P01AtanDown ^ 2)) = N3.frac (-3136585844678237449) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3136585844678237449) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082P01AtanH3 = N3.frac (35319818885055291021344673519390732986363054575) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_572204b1cb07fb11
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G023082P01AtanH4 = N3.frac (207755895973662285265583) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_a09a97d7bf75c3a7
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3136585844678237449 : Int) * (207755895973662285265583 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-651644202459433549700603497753091301417767 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G023082P01AtanDown ^ 2)) * q11EdgeS004G023082P01AtanH4) = N3.frac (-651644202459433549700603497753091301417767) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-651644202459433549700603497753091301417767 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35319818885055291021344673519390732986363054575 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G023082P01AtanDown ^ 2)) * q11EdgeS004G023082P01AtanH4)) = N3.frac (35319818885055291021344673519390732986363054575) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35319818885055291021344673519390732986363054575 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35319818885055291021344673519390732986363054575 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G023082P01AtanDown ^ 2)) * q11EdgeS004G023082P01AtanH4)) = q11EdgeS004G023082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G023082P01AtanDown ^ 2) 3 2 q11EdgeS004G023082P01AtanH4 q11EdgeS004G023082P01AtanH3 q11EdgeS004G023082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c7edd0b6d896dfbb : q11EdgeS004G023082P01AtanH2 = N3.frac (4670256841864091026861887404178091053965098573081156905020086496780797) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS004G023082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P01AtanH2_exact : hsum (-q11EdgeS004G023082P01AtanDown ^ 2) 2 4 = q11EdgeS004G023082P01AtanH2 := by
  have hBridge1 : q11EdgeS004G023082P01AtanDown = N3.frac (-1771040893) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1771040893 : Int) * (-1771040893 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (3136585844678237449 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G023082P01AtanDown * q11EdgeS004G023082P01AtanDown) = N3.frac (3136585844678237449) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P01AtanDown ^ 2) = (q11EdgeS004G023082P01AtanDown * q11EdgeS004G023082P01AtanDown) := pow_two q11EdgeS004G023082P01AtanDown
  have hBridge8 : (q11EdgeS004G023082P01AtanDown ^ 2) = N3.frac (3136585844678237449) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082P01AtanDown ^ 2)) = N3.frac (-3136585844678237449) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3136585844678237449) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082P01AtanH2 = N3.frac (4670256841864091026861887404178091053965098573081156905020086496780797) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_c7edd0b6d896dfbb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G023082P01AtanH3 = N3.frac (35319818885055291021344673519390732986363054575) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_572204b1cb07fb11
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3136585844678237449 : Int) * (35319818885055291021344673519390732986363054575 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-110783643951463512834591929611992048507339624799455466222795779175 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G023082P01AtanDown ^ 2)) * q11EdgeS004G023082P01AtanH3) = N3.frac (-110783643951463512834591929611992048507339624799455466222795779175) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-110783643951463512834591929611992048507339624799455466222795779175 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4670256841864091026861887404178091053965098573081156905020086496780797 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G023082P01AtanDown ^ 2)) * q11EdgeS004G023082P01AtanH3)) = N3.frac (4670256841864091026861887404178091053965098573081156905020086496780797) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4670256841864091026861887404178091053965098573081156905020086496780797 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4670256841864091026861887404178091053965098573081156905020086496780797 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G023082P01AtanDown ^ 2)) * q11EdgeS004G023082P01AtanH3)) = q11EdgeS004G023082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G023082P01AtanDown ^ 2) 2 3 q11EdgeS004G023082P01AtanH3 q11EdgeS004G023082P01AtanH2 q11EdgeS004G023082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_44c5d87f7cc9f6cf : q11EdgeS004G023082P01AtanH1 = N3.frac (147033885880144511754930040014774156497059729719087251126793719727998712318465294855144531227) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS004G023082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P01AtanH1_exact : hsum (-q11EdgeS004G023082P01AtanDown ^ 2) 1 5 = q11EdgeS004G023082P01AtanH1 := by
  have hBridge1 : q11EdgeS004G023082P01AtanDown = N3.frac (-1771040893) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1771040893 : Int) * (-1771040893 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (3136585844678237449 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G023082P01AtanDown * q11EdgeS004G023082P01AtanDown) = N3.frac (3136585844678237449) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P01AtanDown ^ 2) = (q11EdgeS004G023082P01AtanDown * q11EdgeS004G023082P01AtanDown) := pow_two q11EdgeS004G023082P01AtanDown
  have hBridge8 : (q11EdgeS004G023082P01AtanDown ^ 2) = N3.frac (3136585844678237449) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082P01AtanDown ^ 2)) = N3.frac (-3136585844678237449) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3136585844678237449) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082P01AtanH1 = N3.frac (147033885880144511754930040014774156497059729719087251126793719727998712318465294855144531227) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_44c5d87f7cc9f6cf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G023082P01AtanH2 = N3.frac (4670256841864091026861887404178091053965098573081156905020086496780797) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_c7edd0b6d896dfbb
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3136585844678237449 : Int) * (4670256841864091026861887404178091053965098573081156905020086496780797 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-14648661501202597573383117277829503843144948672521966002668959770687758200573622469466853 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G023082P01AtanDown ^ 2)) * q11EdgeS004G023082P01AtanH2) = N3.frac (-14648661501202597573383117277829503843144948672521966002668959770687758200573622469466853) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-14648661501202597573383117277829503843144948672521966002668959770687758200573622469466853 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (147033885880144511754930040014774156497059729719087251126793719727998712318465294855144531227 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G023082P01AtanDown ^ 2)) * q11EdgeS004G023082P01AtanH2)) = N3.frac (147033885880144511754930040014774156497059729719087251126793719727998712318465294855144531227) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (147033885880144511754930040014774156497059729719087251126793719727998712318465294855144531227 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (147033885880144511754930040014774156497059729719087251126793719727998712318465294855144531227 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G023082P01AtanDown ^ 2)) * q11EdgeS004G023082P01AtanH2)) = q11EdgeS004G023082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G023082P01AtanDown ^ 2) 1 4 q11EdgeS004G023082P01AtanH2 q11EdgeS004G023082P01AtanH1 q11EdgeS004G023082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_24f37f6a46d77ffa : q11EdgeS004G023082P01AtanH0 = N3.frac (8332543666089664409224418762809929358619662986212471184713211056097503171311123229275992144964502711147816703124237) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS004G023082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P01AtanH0_exact : hsum (-q11EdgeS004G023082P01AtanDown ^ 2) 0 6 = q11EdgeS004G023082P01AtanH0 := by
  have hBridge1 : q11EdgeS004G023082P01AtanDown = N3.frac (-1771040893) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1771040893 : Int) * (-1771040893 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (3136585844678237449 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G023082P01AtanDown * q11EdgeS004G023082P01AtanDown) = N3.frac (3136585844678237449) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P01AtanDown ^ 2) = (q11EdgeS004G023082P01AtanDown * q11EdgeS004G023082P01AtanDown) := pow_two q11EdgeS004G023082P01AtanDown
  have hBridge8 : (q11EdgeS004G023082P01AtanDown ^ 2) = N3.frac (3136585844678237449) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082P01AtanDown ^ 2)) = N3.frac (-3136585844678237449) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3136585844678237449) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082P01AtanH0 = N3.frac (8332543666089664409224418762809929358619662986212471184713211056097503171311123229275992144964502711147816703124237) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_24f37f6a46d77ffa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G023082P01AtanH1 = N3.frac (147033885880144511754930040014774156497059729719087251126793719727998712318465294855144531227) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_44c5d87f7cc9f6cf
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3136585844678237449 : Int) * (147033885880144511754930040014774156497059729719087251126793719727998712318465294855144531227 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-461184405139696643920711494124708433638806522073047735570477454219603239525865484166093144398210201973701319923 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G023082P01AtanDown ^ 2)) * q11EdgeS004G023082P01AtanH1) = N3.frac (-461184405139696643920711494124708433638806522073047735570477454219603239525865484166093144398210201973701319923) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-461184405139696643920711494124708433638806522073047735570477454219603239525865484166093144398210201973701319923 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8332543666089664409224418762809929358619662986212471184713211056097503171311123229275992144964502711147816703124237 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G023082P01AtanDown ^ 2)) * q11EdgeS004G023082P01AtanH1)) = N3.frac (8332543666089664409224418762809929358619662986212471184713211056097503171311123229275992144964502711147816703124237) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8332543666089664409224418762809929358619662986212471184713211056097503171311123229275992144964502711147816703124237 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8332543666089664409224418762809929358619662986212471184713211056097503171311123229275992144964502711147816703124237 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G023082P01AtanDown ^ 2)) * q11EdgeS004G023082P01AtanH1)) = q11EdgeS004G023082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G023082P01AtanDown ^ 2) 0 5 q11EdgeS004G023082P01AtanH1 q11EdgeS004G023082P01AtanH0 q11EdgeS004G023082P01AtanH1_exact hBridge33
theorem q11EdgeS004G023082P01AtanP0_exact : (q11EdgeS004G023082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G023082P01AtanP0 := by
  have hBridge1 : q11EdgeS004G023082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G023082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9a82255c20ba0dbf : q11EdgeS004G023082P01AtanP1 = N3.frac (3136585844678237449) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS004G023082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P01AtanP1_exact : (q11EdgeS004G023082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G023082P01AtanP1 := by
  have hBridge1 : q11EdgeS004G023082P01AtanP1 = N3.frac (3136585844678237449) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_9a82255c20ba0dbf
  have hBridge2 : q11EdgeS004G023082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G023082P01AtanDown = N3.frac (-1771040893) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1771040893 : Int) * (-1771040893 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (3136585844678237449 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G023082P01AtanDown * q11EdgeS004G023082P01AtanDown) = N3.frac (3136585844678237449) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P01AtanDown ^ 2) = (q11EdgeS004G023082P01AtanDown * q11EdgeS004G023082P01AtanDown) := pow_two q11EdgeS004G023082P01AtanDown
  have hBridge10 : (q11EdgeS004G023082P01AtanDown ^ 2) = N3.frac (3136585844678237449) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3136585844678237449 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (3136585844678237449 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082P01AtanP0 * (q11EdgeS004G023082P01AtanDown ^ 2)) = N3.frac (3136585844678237449) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3136585844678237449 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (3136585844678237449 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G023082P01AtanP0 * (q11EdgeS004G023082P01AtanDown ^ 2)) = q11EdgeS004G023082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P01AtanDown ^ 2) 0 q11EdgeS004G023082P01AtanP0 q11EdgeS004G023082P01AtanP1 q11EdgeS004G023082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_362ac17b1cd71924 : q11EdgeS004G023082P01AtanP2 = N3.frac (9838170761035892299268149949226027601) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS004G023082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P01AtanP2_exact : (q11EdgeS004G023082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G023082P01AtanP2 := by
  have hBridge1 : q11EdgeS004G023082P01AtanP2 = N3.frac (9838170761035892299268149949226027601) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_362ac17b1cd71924
  have hBridge2 : q11EdgeS004G023082P01AtanP1 = N3.frac (3136585844678237449) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_9a82255c20ba0dbf
  have hBridge3 : q11EdgeS004G023082P01AtanDown = N3.frac (-1771040893) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1771040893 : Int) * (-1771040893 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (3136585844678237449 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G023082P01AtanDown * q11EdgeS004G023082P01AtanDown) = N3.frac (3136585844678237449) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P01AtanDown ^ 2) = (q11EdgeS004G023082P01AtanDown * q11EdgeS004G023082P01AtanDown) := pow_two q11EdgeS004G023082P01AtanDown
  have hBridge10 : (q11EdgeS004G023082P01AtanDown ^ 2) = N3.frac (3136585844678237449) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3136585844678237449 : Int) * (3136585844678237449 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (9838170761035892299268149949226027601 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082P01AtanP1 * (q11EdgeS004G023082P01AtanDown ^ 2)) = N3.frac (9838170761035892299268149949226027601) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9838170761035892299268149949226027601 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (9838170761035892299268149949226027601 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G023082P01AtanP1 * (q11EdgeS004G023082P01AtanDown ^ 2)) = q11EdgeS004G023082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P01AtanDown ^ 2) 1 q11EdgeS004G023082P01AtanP1 q11EdgeS004G023082P01AtanP2 q11EdgeS004G023082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_aeb0f1e3022f7f70 : q11EdgeS004G023082P01AtanP3 = N3.frac (30858267146592502401584462881306051518162420728505829849) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS004G023082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P01AtanP3_exact : (q11EdgeS004G023082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G023082P01AtanP3 := by
  have hBridge1 : q11EdgeS004G023082P01AtanP3 = N3.frac (30858267146592502401584462881306051518162420728505829849) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_aeb0f1e3022f7f70
  have hBridge2 : q11EdgeS004G023082P01AtanP2 = N3.frac (9838170761035892299268149949226027601) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_362ac17b1cd71924
  have hBridge3 : q11EdgeS004G023082P01AtanDown = N3.frac (-1771040893) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1771040893 : Int) * (-1771040893 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (3136585844678237449 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G023082P01AtanDown * q11EdgeS004G023082P01AtanDown) = N3.frac (3136585844678237449) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P01AtanDown ^ 2) = (q11EdgeS004G023082P01AtanDown * q11EdgeS004G023082P01AtanDown) := pow_two q11EdgeS004G023082P01AtanDown
  have hBridge10 : (q11EdgeS004G023082P01AtanDown ^ 2) = N3.frac (3136585844678237449) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9838170761035892299268149949226027601 : Int) * (3136585844678237449 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (30858267146592502401584462881306051518162420728505829849 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082P01AtanP2 * (q11EdgeS004G023082P01AtanDown ^ 2)) = N3.frac (30858267146592502401584462881306051518162420728505829849) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (30858267146592502401584462881306051518162420728505829849 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (30858267146592502401584462881306051518162420728505829849 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G023082P01AtanP2 * (q11EdgeS004G023082P01AtanDown ^ 2)) = q11EdgeS004G023082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P01AtanDown ^ 2) 2 q11EdgeS004G023082P01AtanP2 q11EdgeS004G023082P01AtanP3 q11EdgeS004G023082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1630200efa377bfe : q11EdgeS004G023082P01AtanP4 = N3.frac (96789603923301548259411237315225033086055163919744610578412573174413815201) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS004G023082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P01AtanP4_exact : (q11EdgeS004G023082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G023082P01AtanP4 := by
  have hBridge1 : q11EdgeS004G023082P01AtanP4 = N3.frac (96789603923301548259411237315225033086055163919744610578412573174413815201) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_1630200efa377bfe
  have hBridge2 : q11EdgeS004G023082P01AtanP3 = N3.frac (30858267146592502401584462881306051518162420728505829849) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_aeb0f1e3022f7f70
  have hBridge3 : q11EdgeS004G023082P01AtanDown = N3.frac (-1771040893) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1771040893 : Int) * (-1771040893 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (3136585844678237449 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G023082P01AtanDown * q11EdgeS004G023082P01AtanDown) = N3.frac (3136585844678237449) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P01AtanDown ^ 2) = (q11EdgeS004G023082P01AtanDown * q11EdgeS004G023082P01AtanDown) := pow_two q11EdgeS004G023082P01AtanDown
  have hBridge10 : (q11EdgeS004G023082P01AtanDown ^ 2) = N3.frac (3136585844678237449) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (30858267146592502401584462881306051518162420728505829849 : Int) * (3136585844678237449 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (96789603923301548259411237315225033086055163919744610578412573174413815201 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082P01AtanP3 * (q11EdgeS004G023082P01AtanDown ^ 2)) = N3.frac (96789603923301548259411237315225033086055163919744610578412573174413815201) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (96789603923301548259411237315225033086055163919744610578412573174413815201 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (96789603923301548259411237315225033086055163919744610578412573174413815201 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G023082P01AtanP3 * (q11EdgeS004G023082P01AtanDown ^ 2)) = q11EdgeS004G023082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P01AtanDown ^ 2) 3 q11EdgeS004G023082P01AtanP3 q11EdgeS004G023082P01AtanP4 q11EdgeS004G023082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_eae7e17cb9ba7131 : q11EdgeS004G023082P01AtanP5 = N3.frac (303588901577840832068412560486672872290764096254997149485745954420681473856828872736283662249) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS004G023082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P01AtanP5_exact : (q11EdgeS004G023082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G023082P01AtanP5 := by
  have hBridge1 : q11EdgeS004G023082P01AtanP5 = N3.frac (303588901577840832068412560486672872290764096254997149485745954420681473856828872736283662249) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_eae7e17cb9ba7131
  have hBridge2 : q11EdgeS004G023082P01AtanP4 = N3.frac (96789603923301548259411237315225033086055163919744610578412573174413815201) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_1630200efa377bfe
  have hBridge3 : q11EdgeS004G023082P01AtanDown = N3.frac (-1771040893) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1771040893 : Int) * (-1771040893 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (3136585844678237449 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G023082P01AtanDown * q11EdgeS004G023082P01AtanDown) = N3.frac (3136585844678237449) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P01AtanDown ^ 2) = (q11EdgeS004G023082P01AtanDown * q11EdgeS004G023082P01AtanDown) := pow_two q11EdgeS004G023082P01AtanDown
  have hBridge10 : (q11EdgeS004G023082P01AtanDown ^ 2) = N3.frac (3136585844678237449) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (96789603923301548259411237315225033086055163919744610578412573174413815201 : Int) * (3136585844678237449 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (303588901577840832068412560486672872290764096254997149485745954420681473856828872736283662249 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082P01AtanP4 * (q11EdgeS004G023082P01AtanDown ^ 2)) = N3.frac (303588901577840832068412560486672872290764096254997149485745954420681473856828872736283662249) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (303588901577840832068412560486672872290764096254997149485745954420681473856828872736283662249 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (303588901577840832068412560486672872290764096254997149485745954420681473856828872736283662249 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G023082P01AtanP4 * (q11EdgeS004G023082P01AtanDown ^ 2)) = q11EdgeS004G023082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P01AtanDown ^ 2) 4 q11EdgeS004G023082P01AtanP4 q11EdgeS004G023082P01AtanP5 q11EdgeS004G023082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_cc7c726a2594aa88 : q11EdgeS004G023082P01AtanP6 = N3.frac (952232651290470180101830917644409410390069723656868100242122360585662729720738800625320686052893283980139362801) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS004G023082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P01AtanP6_exact : (q11EdgeS004G023082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G023082P01AtanP6 := by
  have hBridge1 : q11EdgeS004G023082P01AtanP6 = N3.frac (952232651290470180101830917644409410390069723656868100242122360585662729720738800625320686052893283980139362801) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_cc7c726a2594aa88
  have hBridge2 : q11EdgeS004G023082P01AtanP5 = N3.frac (303588901577840832068412560486672872290764096254997149485745954420681473856828872736283662249) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_eae7e17cb9ba7131
  have hBridge3 : q11EdgeS004G023082P01AtanDown = N3.frac (-1771040893) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1771040893 : Int) * (-1771040893 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (3136585844678237449 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G023082P01AtanDown * q11EdgeS004G023082P01AtanDown) = N3.frac (3136585844678237449) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P01AtanDown ^ 2) = (q11EdgeS004G023082P01AtanDown * q11EdgeS004G023082P01AtanDown) := pow_two q11EdgeS004G023082P01AtanDown
  have hBridge10 : (q11EdgeS004G023082P01AtanDown ^ 2) = N3.frac (3136585844678237449) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (303588901577840832068412560486672872290764096254997149485745954420681473856828872736283662249 : Int) * (3136585844678237449 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (952232651290470180101830917644409410390069723656868100242122360585662729720738800625320686052893283980139362801 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082P01AtanP5 * (q11EdgeS004G023082P01AtanDown ^ 2)) = N3.frac (952232651290470180101830917644409410390069723656868100242122360585662729720738800625320686052893283980139362801) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (952232651290470180101830917644409410390069723656868100242122360585662729720738800625320686052893283980139362801 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (952232651290470180101830917644409410390069723656868100242122360585662729720738800625320686052893283980139362801 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G023082P01AtanP5 * (q11EdgeS004G023082P01AtanDown ^ 2)) = q11EdgeS004G023082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P01AtanDown ^ 2) 5 q11EdgeS004G023082P01AtanP5 q11EdgeS004G023082P01AtanP6 q11EdgeS004G023082P01AtanP5_exact hBridge19
def q11EdgeS004G023082P01AtanSeries : QI := ⟨((-3623841704886912627946486064285509376657501905762440673962408764944546961606458904956260709481779303105650860971169174598948828599292088752615911317 : Rat) / (45045 * 2 ^ 481)), ((-3623841704631127859697289905479555938138527294156636843702317334731615149625128518097388056787137676654066270977035912295589097818277350538403450987 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS004G023082P01AtanShifted : QI := ⟨((12089885341715138227036642624015055110236233377591682323440583382088772688330411291610790594857905767461670416647500655029703339081884827172539205275453353677526651 : Rat) / (4295825958251953125 * 2 ^ 481)), ((2417977068347906352692836384714050778414818367146561222507196698025832904192919260835118980037348714664213336084076303910625660396900308728095780669557282247179137 : Rat) / (859165191650390625 * 2 ^ 481))⟩
def q11EdgeS004G023082P01AtanPositive : QI := ⟨((6008081335530688967135825584459575518029101929416422256540849558721721222797480139915276580898040998416836522653112427413298057125122797050076748566992660093568127 : Rat) / (859165191650390625 * 2 ^ 481)), ((30040406677677838372240772106428904800311485520857421984567483140426486297957541069927675618837689364676289895040471462894479156258680150616949247777254797673523589 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS004G023082P01AtanValue : QI := ⟨((615745215949 : Rat) / 549755813888), ((307872607975 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_0d128e9b639af9ef : q11EdgeS004G023082P01AtanSeries.lo = N3.frac (-3623841704886912627946486064285509376657501905762440673962408764944546961606458904956260709481779303105650860971169174598948828599292088752615911317) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G023082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d4a878fba1d8e7d8 : q11EdgeS004G023082P01AtanSeries.hi = N3.frac (-3623841704631127859697289905479555938138527294156636843702317334731615149625128518097388056787137676654066270977035912295589097818277350538403450987) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G023082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P01AtanSeries_exact : atser q11EdgeS004G023082P01AtanRatio = q11EdgeS004G023082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G023082P01AtanRatio q11EdgeS004G023082P01AtanDown q11EdgeS004G023082P01AtanUp q11EdgeS004G023082P01AtanH0 q11EdgeS004G023082P01AtanP6 q11EdgeS004G023082P01AtanSeries
    q11EdgeS004G023082P01AtanDown_exact q11EdgeS004G023082P01AtanUp_exact q11EdgeS004G023082P01AtanH0_exact q11EdgeS004G023082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082P01AtanDown = N3.frac (-1771040893) (137438953472) := rfl
  have hBridge5 : q11EdgeS004G023082P01AtanUp = N3.frac (-14168327143) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G023082P01AtanH0 = N3.frac (8332543666089664409224418762809929358619662986212471184713211056097503171311123229275992144964502711147816703124237) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_24f37f6a46d77ffa
  have hBridge7 : q11EdgeS004G023082P01AtanP6 = N3.frac (952232651290470180101830917644409410390069723656868100242122360585662729720738800625320686052893283980139362801) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_cc7c726a2594aa88
  have hInt8 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-1771040893 : Int) * 1 < (0 : Int) * 137438953472 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1771040892 rfl
  have hBridge11 : q11EdgeS004G023082P01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-1771040893 : Int) * (8332543666089664409224418762809929358619662986212471184713211056097503171311123229275992144964502711147816703124237 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (-14757275575352933073383132043092852480556685182460781654711253257688395111589183664809996871878918334852150348901464586423641 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G023082P01AtanDown * q11EdgeS004G023082P01AtanH0) = N3.frac (-14757275575352933073383132043092852480556685182460781654711253257688395111589183664809996871878918334852150348901464586423641) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G023082P01AtanDown) = N3.frac (1771040893) (137438953472) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-1771040893) (137438953472))
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1771040893 : Int) * (952232651290470180101830917644409410390069723656868100242122360585662729720738800625320686052893283980139362801 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (1686442965085231910157417459319964298634832561717522905836021901706900123841434886079216906238488766893888611359534021293 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G023082P01AtanDown) * q11EdgeS004G023082P01AtanP6) = N3.frac (1686442965085231910157417459319964298634832561717522905836021901706900123841434886079216906238488766893888611359534021293) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1686442965085231910157417459319964298634832561717522905836021901706900123841434886079216906238488766893888611359534021293 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (1686442965085231910157417459319964298634832561717522905836021901706900123841434886079216906238488766893888611359534021293 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G023082P01AtanDown) * q11EdgeS004G023082P01AtanP6) / (13 : Rat)) = N3.frac (1686442965085231910157417459319964298634832561717522905836021901706900123841434886079216906238488766893888611359534021293) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-14757275575352933073383132043092852480556685182460781654711253257688395111589183664809996871878918334852150348901464586423641 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (1686442965085231910157417459319964298634832561717522905836021901706900123841434886079216906238488766893888611359534021293 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (-3623841704886912627946486064285509376657501905762440673962408764944546961606458904956260709481779303105650860971169174598948828599292088752615911317 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G023082P01AtanDown * q11EdgeS004G023082P01AtanH0) - (((-q11EdgeS004G023082P01AtanDown) * q11EdgeS004G023082P01AtanP6) / (13 : Rat))) = N3.frac (-3623841704886912627946486064285509376657501905762440673962408764944546961606458904956260709481779303105650860971169174598948828599292088752615911317) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-14757275575352933073383132043092852480556685182460781654711253257688395111589183664809996871878918334852150348901464586423641 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (1686442965085231910157417459319964298634832561717522905836021901706900123841434886079216906238488766893888611359534021293 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (-3623841704886912627946474377235761336000364514859447586609819225554894259172721461324481880663921081961890331998008941871794253951215367181848350827 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G023082P01AtanDown * q11EdgeS004G023082P01AtanH0) + (((-q11EdgeS004G023082P01AtanDown) * q11EdgeS004G023082P01AtanP6) / (13 : Rat))) = N3.frac (-3623841704886912627946474377235761336000364514859447586609819225554894259172721461324481880663921081961890331998008941871794253951215367181848350827) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-14168327143 : Int) * 137438953472 - (-1771040893 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge44 : (q11EdgeS004G023082P01AtanUp - q11EdgeS004G023082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-3623841704886912627946474377235761336000364514859447586609819225554894259172721461324481880663921081961890331998008941871794253951215367181848350827 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (-3623841704631127859697289905479555938138527294156636843702317334731615149625128518097388056787137676654066270977035912295589097818277350538403450987 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G023082P01AtanDown * q11EdgeS004G023082P01AtanH0) + (((-q11EdgeS004G023082P01AtanDown) * q11EdgeS004G023082P01AtanP6) / (13 : Rat))) + (q11EdgeS004G023082P01AtanUp - q11EdgeS004G023082P01AtanDown)) = N3.frac (-3623841704631127859697289905479555938138527294156636843702317334731615149625128518097388056787137676654066270977035912295589097818277350538403450987) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G023082P01AtanSeries.lo = N3.frac (-3623841704886912627946486064285509376657501905762440673962408764944546961606458904956260709481779303105650860971169174598948828599292088752615911317) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0d128e9b639af9ef
  have hBridge53 : q11EdgeS004G023082P01AtanSeries.hi = N3.frac (-3623841704631127859697289905479555938138527294156636843702317334731615149625128518097388056787137676654066270977035912295589097818277350538403450987) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d4a878fba1d8e7d8
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-3623841704886912627946486064285509376657501905762440673962408764944546961606458904956260709481779303105650860971169174598948828599292088752615911317 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (-3623841704886912627946486064285509376657501905762440673962408764944546961606458904956260709481779303105650860971169174598948828599292088752615911317 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G023082P01AtanDown * q11EdgeS004G023082P01AtanH0) - (((-q11EdgeS004G023082P01AtanDown) * q11EdgeS004G023082P01AtanP6) / (13 : Rat))) = q11EdgeS004G023082P01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-3623841704631127859697289905479555938138527294156636843702317334731615149625128518097388056787137676654066270977035912295589097818277350538403450987 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (-3623841704631127859697289905479555938138527294156636843702317334731615149625128518097388056787137676654066270977035912295589097818277350538403450987 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G023082P01AtanDown * q11EdgeS004G023082P01AtanH0) + (((-q11EdgeS004G023082P01AtanDown) * q11EdgeS004G023082P01AtanP6) / (13 : Rat))) + (q11EdgeS004G023082P01AtanUp - q11EdgeS004G023082P01AtanDown)) = q11EdgeS004G023082P01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_afc6abbc2262936c : q11EdgeS004G023082P01AtanShifted.lo = N3.frac (12089885341715138227036642624015055110236233377591682323440583382088772688330411291610790594857905767461670416647500655029703339081884827172539205275453353677526651) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G023082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_42e04be5d5a268cc : q11EdgeS004G023082P01AtanShifted.hi = N3.frac (2417977068347906352692836384714050778414818367146561222507196698025832904192919260835118980037348714664213336084076303910625660396900308728095780669557282247179137) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G023082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P01AtanShifted_exact : atanS q11EdgeS004G023082P01AtanReduced = q11EdgeS004G023082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G023082P01AtanReduced q11EdgeS004G023082P01AtanRatio q11EdgeS004G023082P01AtanIndex q11EdgeS004G023082P01AtanSeries q11EdgeS004G023082P01AtanShifted
    q11EdgeS004G023082P01AtanIndex_exact q11EdgeS004G023082P01AtanRatio_exact q11EdgeS004G023082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G023082P01AtanSeries.lo = N3.frac (-3623841704886912627946486064285509376657501905762440673962408764944546961606458904956260709481779303105650860971169174598948828599292088752615911317) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0d128e9b639af9ef
  have hBridge9 : q11EdgeS004G023082P01AtanSeries.hi = N3.frac (-3623841704631127859697289905479555938138527294156636843702317334731615149625128518097388056787137676654066270977035912295589097818277350538403450987) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d4a878fba1d8e7d8
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (-3623841704886912627946486064285509376657501905762440673962408764944546961606458904956260709481779303105650860971169174598948828599292088752615911317 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (12089885341715138227036642624015055110236233377591682323440583382088772688330411291610790594857905767461670416647500655029703339081884827172539205275453353677526651 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G023082P01AtanSeries.lo) = N3.frac (12089885341715138227036642624015055110236233377591682323440583382088772688330411291610790594857905767461670416647500655029703339081884827172539205275453353677526651) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (-3623841704631127859697289905479555938138527294156636843702317334731615149625128518097388056787137676654066270977035912295589097818277350538403450987 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (2417977068347906352692836384714050778414818367146561222507196698025832904192919260835118980037348714664213336084076303910625660396900308728095780669557282247179137 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G023082P01AtanSeries.hi) = N3.frac (2417977068347906352692836384714050778414818367146561222507196698025832904192919260835118980037348714664213336084076303910625660396900308728095780669557282247179137) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G023082P01AtanShifted.lo = N3.frac (12089885341715138227036642624015055110236233377591682323440583382088772688330411291610790594857905767461670416647500655029703339081884827172539205275453353677526651) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_afc6abbc2262936c
  have hBridge21 : q11EdgeS004G023082P01AtanShifted.hi = N3.frac (2417977068347906352692836384714050778414818367146561222507196698025832904192919260835118980037348714664213336084076303910625660396900308728095780669557282247179137) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_42e04be5d5a268cc
  have hInt22 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (12089885341715138227036642624015055110236233377591682323440583382088772688330411291610790594857905767461670416647500655029703339081884827172539205275453353677526651 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (12089885341715138227036642624015055110236233377591682323440583382088772688330411291610790594857905767461670416647500655029703339081884827172539205275453353677526651 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G023082P01AtanSeries.lo) = q11EdgeS004G023082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (2417977068347906352692836384714050778414818367146561222507196698025832904192919260835118980037348714664213336084076303910625660396900308728095780669557282247179137 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (2417977068347906352692836384714050778414818367146561222507196698025832904192919260835118980037348714664213336084076303910625660396900308728095780669557282247179137 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G023082P01AtanSeries.hi) = q11EdgeS004G023082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G023082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_f1c2ff036d346461 : q11EdgeS004G023082P01AtanPositive.lo = N3.frac (6008081335530688967135825584459575518029101929416422256540849558721721222797480139915276580898040998416836522653112427413298057125122797050076748566992660093568127) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G023082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fe464e5275a77c52 : q11EdgeS004G023082P01AtanPositive.hi = N3.frac (30040406677677838372240772106428904800311485520857421984567483140426486297957541069927675618837689364676289895040471462894479156258680150616949247777254797673523589) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G023082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P01AtanPositive_exact : atanP q11EdgeS004G023082P01AtanMagnitude = q11EdgeS004G023082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G023082P01AtanMagnitude q11EdgeS004G023082P01AtanReduced q11EdgeS004G023082P01AtanShifted q11EdgeS004G023082P01AtanPositive
    q11EdgeS004G023082P01AtanReduced_exact q11EdgeS004G023082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082P01AtanMagnitude = N3.frac (303569537422583126063) (146926318418750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (146926318418750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 146926318418749999999 rfl
  have hInt7 : (1 : Int) * 146926318418750000000 < (303569537422583126063 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156643219003833126062 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G023082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G023082P01AtanShifted.lo = N3.frac (12089885341715138227036642624015055110236233377591682323440583382088772688330411291610790594857905767461670416647500655029703339081884827172539205275453353677526651) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_afc6abbc2262936c
  have hBridge24 : q11EdgeS004G023082P01AtanShifted.hi = N3.frac (2417977068347906352692836384714050778414818367146561222507196698025832904192919260835118980037348714664213336084076303910625660396900308728095780669557282247179137) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_42e04be5d5a268cc
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) - (2417977068347906352692836384714050778414818367146561222507196698025832904192919260835118980037348714664213336084076303910625660396900308728095780669557282247179137 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (6008081335530688967135825584459575518029101929416422256540849558721721222797480139915276580898040998416836522653112427413298057125122797050076748566992660093568127 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G023082P01AtanShifted.hi) = N3.frac (6008081335530688967135825584459575518029101929416422256540849558721721222797480139915276580898040998416836522653112427413298057125122797050076748566992660093568127) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) - (12089885341715138227036642624015055110236233377591682323440583382088772688330411291610790594857905767461670416647500655029703339081884827172539205275453353677526651 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (30040406677677838372240772106428904800311485520857421984567483140426486297957541069927675618837689364676289895040471462894479156258680150616949247777254797673523589 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G023082P01AtanShifted.lo) = N3.frac (30040406677677838372240772106428904800311485520857421984567483140426486297957541069927675618837689364676289895040471462894479156258680150616949247777254797673523589) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G023082P01AtanPositive.lo = N3.frac (6008081335530688967135825584459575518029101929416422256540849558721721222797480139915276580898040998416836522653112427413298057125122797050076748566992660093568127) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f1c2ff036d346461
  have hBridge46 : q11EdgeS004G023082P01AtanPositive.hi = N3.frac (30040406677677838372240772106428904800311485520857421984567483140426486297957541069927675618837689364676289895040471462894479156258680150616949247777254797673523589) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_fe464e5275a77c52
  have hInt47 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (6008081335530688967135825584459575518029101929416422256540849558721721222797480139915276580898040998416836522653112427413298057125122797050076748566992660093568127 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (6008081335530688967135825584459575518029101929416422256540849558721721222797480139915276580898040998416836522653112427413298057125122797050076748566992660093568127 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G023082P01AtanShifted.hi) = q11EdgeS004G023082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (30040406677677838372240772106428904800311485520857421984567483140426486297957541069927675618837689364676289895040471462894479156258680150616949247777254797673523589 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (30040406677677838372240772106428904800311485520857421984567483140426486297957541069927675618837689364676289895040471462894479156258680150616949247777254797673523589 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G023082P01AtanShifted.lo) = q11EdgeS004G023082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G023082P01AtanValue_exact : atanI q11EdgeS004G023082P01AtanArgument = q11EdgeS004G023082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G023082P01AtanArgument q11EdgeS004G023082P01AtanMagnitude q11EdgeS004G023082P01AtanPositive q11EdgeS004G023082P01AtanValue
    q11EdgeS004G023082P01AtanMagnitude_exact q11EdgeS004G023082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082P01AtanArgument = N3.frac (303569537422583126063) (146926318418750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (146926318418750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 146926318418749999999 rfl
  have hInt7 : (0 : Int) * 146926318418750000000 ≤ (303569537422583126063 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 303569537422583126063 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G023082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G023082P01AtanPositive.lo = N3.frac (6008081335530688967135825584459575518029101929416422256540849558721721222797480139915276580898040998416836522653112427413298057125122797050076748566992660093568127) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f1c2ff036d346461
  have hBridge10 : q11EdgeS004G023082P01AtanPositive.hi = N3.frac (30040406677677838372240772106428904800311485520857421984567483140426486297957541069927675618837689364676289895040471462894479156258680150616949247777254797673523589) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_fe464e5275a77c52
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1231490431898 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) ≤ (6008081335530688967135825584459575518029101929416422256540849558721721222797480139915276580898040998416836522653112427413298057125122797050076748566992660093568127 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3216261740681587390757695957349545568349200780199407070861875840784996986031172842805491977048674006258631664938979059347826985184531347126768684523367785721495552 rfl
  have hInt13 : (6008081335530688967135825584459575518029101929416422256540849558721721222797480139915276580898040998416836522653112427413298057125122797050076748566992660093568127 : Int) * 1099511627776 < ((1231490431898 : Int)+1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2147933642351549742367000668017930942364208770900126982576338470674539374714689826502948743032464445923924644278998896597205289613806238765788115476632214278504447 rfl
  have hBridge14 : (rdn q11EdgeS004G023082P01AtanPositive.lo) = N3.frac (1231490431898) 1099511627776 := root129_rdn_cert (1231490431898 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1231490431900 : Int)-1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) < (30040406677677838372240772106428904800311485520857421984567483140426486297957541069927675618837689364676289895040471462894479156258680150616949247777254797673523589 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 16081308880349018348994192576450533394414736431298297396625650545370683910587892165537188484307635644733628054539807647188436644033802871801356458721459158923608063 rfl
  have hInt17 : (30040406677677838372240772106428904800311485520857421984567483140426486297957541069927675618837689364676289895040471462894479156258680150616949247777254797673523589 : Int) * 1099511627776 ≤ (1231490431900 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10739668034816667316629290550386849159152311324199372870565421011926997893141421181005015116098056616179153491550082132536724729957885057661427541278540841076391936 rfl
  have hBridge18 : (rup q11EdgeS004G023082P01AtanPositive.hi) = N3.frac (1231490431900) 1099511627776 := root129_rup_cert (1231490431900 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G023082P01AtanValue.lo = N3.frac (615745215949) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G023082P01AtanValue.hi = N3.frac (307872607975) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1231490431898 : Int) * 549755813888 = (615745215949 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G023082P01AtanPositive.lo) = q11EdgeS004G023082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1231490431900 : Int) * 274877906944 = (307872607975 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G023082P01AtanPositive.hi) = q11EdgeS004G023082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G023082P01 : EV := ⟨⟨((284542334121 : Rat) / 1099511627776), ((142271167063 : Rat) / 549755813888)⟩, ⟨((674626521305 : Rat) / 1099511627776), ((337313260653 : Rat) / 549755813888)⟩, ⟨((615745215949 : Rat) / 549755813888), ((307872607975 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS004G023082P01AtU_exact : edge q11EdgeS004G023082P01U q11EdgeS004G023082Y = q11EdgeS004G023082P01 := by
  refine q11Edge082_exact q11EdgeS004G023082P01U q11EdgeS004G023082Y q11EdgeS004G023082P01LogArgument q11EdgeS004G023082P01AtanArgument q11EdgeS004G023082P01LogValue q11EdgeS004G023082P01AtanValue q11EdgeS004G023082P01
    q11EdgeS004G023082P01LogArgument_exact q11EdgeS004G023082P01AtanArgument_exact q11EdgeS004G023082P01LogValue_exact q11EdgeS004G023082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082P01U = N3.frac (303569537422583126063) (182595606583048122500) := rfl
  have hBridge5 : q11EdgeS004G023082Y = N3.frac (58770527367500000) (73038242633219249) := rfl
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
  have hInt17 : 0 < (182595606583048122500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 182595606583048122499 rfl
  have hInt18 : (0 : Int) * 182595606583048122500 ≤ (303569537422583126063 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 303569537422583126063 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G023082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (73038242633219249 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73038242633219248 rfl
  have hInt22 : (0 : Int) * 73038242633219249 ≤ (58770527367500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58770527367500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G023082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G023082P01LogValue.lo = N3.frac (674626521305) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G023082P01LogValue.hi = N3.frac (337313260653) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (674626521305 : Int) * (1099511627776 : Int) = (674626521305 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P01LogValue.lo) = N3.frac (674626521305) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (337313260653 : Int) * (549755813888 : Int) = (337313260653 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P01LogValue.hi) = N3.frac (337313260653) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G023082P01AtanValue.lo = N3.frac (615745215949) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G023082P01AtanValue.hi = N3.frac (307872607975) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((674626521305 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-424885106471 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P01LogValue.lo) - (1 : Rat)) = N3.frac (-424885106471) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (182595606583048122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (200765992618873342497715650560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (303569537422583126063 : Int) * (-424885106471 : Int) * (200765992618873342497715650560000 : Int) = (-128982175229146450437125770053673 : Int) * 182595606583048122500 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G023082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P01LogValue.lo) - (1 : Rat))) = N3.frac (-128982175229146450437125770053673) (200765992618873342497715650560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (73038242633219249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1254787453867958390610722816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (58770527367500000 : Int) * (615745215949 : Int) * (1254787453867958390610722816 : Int) = (1130864720791809437008046875 : Int) * 73038242633219249 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G023082Y * q11EdgeS004G023082P01AtanValue.lo) = N3.frac (1130864720791809437008046875) (1254787453867958390610722816) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (200765992618873342497715650560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1254787453867958390610722816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (200765992618873342497715650560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-128982175229146450437125770053673 : Int) * 1254787453867958390610722816 + (1130864720791809437008046875 : Int) * 200765992618873342497715650560000) * (200765992618873342497715650560000 : Int) = (51956180097543059484161729946327 : Int) * 200765992618873342497715650560000 * 1254787453867958390610722816 := rfl
  have hBridge57 : ((q11EdgeS004G023082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G023082Y * q11EdgeS004G023082P01AtanValue.lo)) = N3.frac (51956180097543059484161729946327) (200765992618873342497715650560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((337313260653 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-212442553235 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P01LogValue.hi) - (1 : Rat)) = N3.frac (-212442553235) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (182595606583048122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (20076599261887334249771565056000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (303569537422583126063 : Int) * (-212442553235 : Int) * (20076599261887334249771565056000 : Int) = (-12898217522884288089970318692761 : Int) * 182595606583048122500 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS004G023082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P01LogValue.hi) - (1 : Rat))) = N3.frac (-12898217522884288089970318692761) (20076599261887334249771565056000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (73038242633219249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (627393726933979195305361408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (58770527367500000 : Int) * (307872607975 : Int) * (627393726933979195305361408 : Int) = (565432360396823007994140625 : Int) * 73038242633219249 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS004G023082Y * q11EdgeS004G023082P01AtanValue.hi) = N3.frac (565432360396823007994140625) (627393726933979195305361408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (20076599261887334249771565056000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (627393726933979195305361408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (20076599261887334249771565056000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-12898217522884288089970318692761 : Int) * 627393726933979195305361408 + (565432360396823007994140625 : Int) * 20076599261887334249771565056000) * (20076599261887334249771565056000 : Int) = (5195618009814048165842181307239 : Int) * 20076599261887334249771565056000 * 627393726933979195305361408 := rfl
  have hBridge77 : ((q11EdgeS004G023082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G023082Y * q11EdgeS004G023082P01AtanValue.hi)) = N3.frac (5195618009814048165842181307239) (20076599261887334249771565056000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (200765992618873342497715650560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (284542334121 : Int) * 200765992618873342497715650560000 ≤ (51956180097543059484161729946327 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 178905360116783263235724124618752 rfl
  have hInt80 : (51956180097543059484161729946327 : Int) * 1099511627776 < ((284542334121 : Int)+1) * 200765992618873342497715650560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21860632502090079261991525941247 rfl
  have hBridge81 : (rdn ((q11EdgeS004G023082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G023082Y * q11EdgeS004G023082P01AtanValue.lo))) = N3.frac (284542334121) 1099511627776 := root129_rdn_cert (284542334121 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (20076599261887334249771565056000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((284542334126 : Int)-1) * 20076599261887334249771565056000 < (5195618009814048165842181307239 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3271401693147101956346126270463 rfl
  have hInt84 : (5195618009814048165842181307239 : Int) * 1099511627776 ≤ (284542334126 : Int) * 20076599261887334249771565056000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16805197568740232293425438785536 rfl
  have hBridge85 : (rup ((q11EdgeS004G023082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G023082Y * q11EdgeS004G023082P01AtanValue.hi))) = N3.frac (284542334126) 1099511627776 := root129_rup_cert (284542334126 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G023082P01.g.lo = N3.frac (284542334121) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (284542334121 : Int) * 1099511627776 = (284542334121 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G023082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G023082Y * q11EdgeS004G023082P01AtanValue.lo))) = q11EdgeS004G023082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G023082P01.g.hi = N3.frac (142271167063) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (284542334126 : Int) * 549755813888 = (142271167063 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G023082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G023082Y * q11EdgeS004G023082P01AtanValue.hi))) = q11EdgeS004G023082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G023082P01.l.lo = N3.frac (674626521305) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (674626521305 : Int) * 1099511627776 = (674626521305 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P01LogValue.lo) = q11EdgeS004G023082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G023082P01.l.hi = N3.frac (337313260653) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (337313260653 : Int) * 549755813888 = (337313260653 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P01LogValue.hi) = q11EdgeS004G023082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G023082P01.a.lo = N3.frac (615745215949) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (615745215949 : Int) * 549755813888 = (615745215949 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G023082P01AtanValue.lo = q11EdgeS004G023082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G023082P01.a.hi = N3.frac (307872607975) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (307872607975 : Int) * 274877906944 = (307872607975 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS004G023082P01AtanValue.hi = q11EdgeS004G023082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G023082P01_exact : edge (q11EdgeS004G023082X - pinnedEdge 1) q11EdgeS004G023082Y = q11EdgeS004G023082P01 := by
  rw [q11EdgeS004G023082P01U_exact]
  exact q11EdgeS004G023082P01AtU_exact

end Li2Lean.P0.Q11Data
end
