/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G014.Coordinates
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
def q11EdgeS001G014082E2U : Rat := ((5032981601700477961 : Rat) / 12521866988326445000)
def q11EdgeS001G014082E2LogArgument : Rat := ((26764312221589386386978660495846717521 : Rat) / 156797152873339593881901886338025000000)
def q11EdgeS001G014082E2AtanArgument : Rat := ((5032981601700477961 : Rat) / 1197250357500000000)
theorem q11EdgeS001G014082E2U_exact : q11EdgeS001G014082X - 2 = q11EdgeS001G014082E2U := by
  have hBridge1 : q11EdgeS001G014082X = N3.frac (30076715578353367961) (12521866988326445000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((30076715578353367961 : Int) * 1 - (2 : Int) * 12521866988326445000) * (12521866988326445000 : Int) = (5032981601700477961 : Int) * 12521866988326445000 * 1 := rfl
  have hBridge7 : (q11EdgeS001G014082X - (2 : Rat)) = N3.frac (5032981601700477961) (12521866988326445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G014082E2U = N3.frac (5032981601700477961) (12521866988326445000) := rfl
  have hInt9 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5032981601700477961 : Int) * 12521866988326445000 = (5032981601700477961 : Int) * 12521866988326445000 := rfl
  have hBridge12 : (q11EdgeS001G014082X - (2 : Rat)) = q11EdgeS001G014082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G014082E2LogArgument_exact : q11EdgeS001G014082E2U ^ 2 + q11EdgeS001G014082Y ^ 2 = q11EdgeS001G014082E2LogArgument := by
  have hBridge1 : q11EdgeS001G014082E2U = N3.frac (5032981601700477961) (12521866988326445000) := rfl
  have hInt2 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (156797152873339593881901886338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5032981601700477961 : Int) * (5032981601700477961 : Int) * (156797152873339593881901886338025000000 : Int) = (25330903803055508580728660495846717521 : Int) * 12521866988326445000 * 12521866988326445000 := rfl
  have hBridge6 : (q11EdgeS001G014082E2U * q11EdgeS001G014082E2U) = N3.frac (25330903803055508580728660495846717521) (156797152873339593881901886338025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082E2U ^ 2) = (q11EdgeS001G014082E2U * q11EdgeS001G014082E2U) := pow_two q11EdgeS001G014082E2U
  have hBridge8 : (q11EdgeS001G014082E2U ^ 2) = N3.frac (25330903803055508580728660495846717521) (156797152873339593881901886338025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082Y = N3.frac (239450071500000) (2504373397665289) := rfl
  have hInt10 : (2504373397665289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2504373397665289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6271886114933583755276075453521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (239450071500000 : Int) * (239450071500000 : Int) * (6271886114933583755276075453521 : Int) = (57336336741355112250000000000 : Int) * 2504373397665289 * 2504373397665289 := rfl
  have hBridge14 : (q11EdgeS001G014082Y * q11EdgeS001G014082Y) = N3.frac (57336336741355112250000000000) (6271886114933583755276075453521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G014082Y ^ 2) = (q11EdgeS001G014082Y * q11EdgeS001G014082Y) := pow_two q11EdgeS001G014082Y
  have hBridge16 : (q11EdgeS001G014082Y ^ 2) = N3.frac (57336336741355112250000000000) (6271886114933583755276075453521) := hBridge15.trans hBridge14
  have hInt17 : (156797152873339593881901886338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6271886114933583755276075453521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (156797152873339593881901886338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((25330903803055508580728660495846717521 : Int) * 6271886114933583755276075453521 + (57336336741355112250000000000 : Int) * 156797152873339593881901886338025000000) * (156797152873339593881901886338025000000 : Int) = (26764312221589386386978660495846717521 : Int) * 156797152873339593881901886338025000000 * 6271886114933583755276075453521 := rfl
  have hBridge21 : ((q11EdgeS001G014082E2U ^ 2) + (q11EdgeS001G014082Y ^ 2)) = N3.frac (26764312221589386386978660495846717521) (156797152873339593881901886338025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G014082E2LogArgument = N3.frac (26764312221589386386978660495846717521) (156797152873339593881901886338025000000) := rfl
  have hInt23 : (156797152873339593881901886338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (156797152873339593881901886338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (26764312221589386386978660495846717521 : Int) * 156797152873339593881901886338025000000 = (26764312221589386386978660495846717521 : Int) * 156797152873339593881901886338025000000 := rfl
  have hBridge26 : ((q11EdgeS001G014082E2U ^ 2) + (q11EdgeS001G014082Y ^ 2)) = q11EdgeS001G014082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G014082E2AtanArgument_exact : q11EdgeS001G014082E2U / q11EdgeS001G014082Y = q11EdgeS001G014082E2AtanArgument := by
  have hBridge1 : q11EdgeS001G014082E2U = N3.frac (5032981601700477961) (12521866988326445000) := rfl
  have hBridge2 : q11EdgeS001G014082Y = N3.frac (239450071500000) (2504373397665289) := rfl
  have hInt3 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2504373397665289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1197250357500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (239450071500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5032981601700477961 : Int) * 2504373397665289 * (1197250357500000000 : Int) = (5032981601700477961 : Int) * 12521866988326445000 * (239450071500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G014082E2U / q11EdgeS001G014082Y) = N3.frac (5032981601700477961) (1197250357500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G014082E2AtanArgument = N3.frac (5032981601700477961) (1197250357500000000) := rfl
  have hInt10 : (1197250357500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1197250357500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5032981601700477961 : Int) * 1197250357500000000 = (5032981601700477961 : Int) * 1197250357500000000 := rfl
  have hBridge13 : (q11EdgeS001G014082E2U / q11EdgeS001G014082Y) = q11EdgeS001G014082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G014082E2LogK : Int := -2
def q11EdgeS001G014082E2LogDown : Rat := ((46919972649 : Rat) / 68719476736)
def q11EdgeS001G014082E2LogUp : Rat := ((750719562385 : Rat) / 1099511627776)
def q11EdgeS001G014082E2LogY : Rat := ((-21799504087 : Rat) / 115639449385)
theorem q11EdgeS001G014082E2LogK_exact : logRed q11EdgeS001G014082E2LogArgument = q11EdgeS001G014082E2LogK := by
  have hBridge1 : q11EdgeS001G014082E2LogArgument = N3.frac (26764312221589386386978660495846717521) (156797152873339593881901886338025000000) := rfl
  have hInt2 : (156797152873339593881901886338025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-33518431126704508985839974317416815119 : Int) * 26764312221589386386978660495846717521 + (5721390595514404861117627046791121931 : Int) * 156797152873339593881901886338025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G014082E2LogArgument.num = (26764312221589386386978660495846717521 : Int) ∧ q11EdgeS001G014082E2LogArgument.den = (156797152873339593881901886338025000000 : Nat) := N3.canonical hInt2 (-33518431126704508985839974317416815119) (5721390595514404861117627046791121931) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 124 ≤ 26764312221589386386978660495846717521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (26764312221589386386978660495846717521 : Nat) < 2 ^ (124 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 26764312221589386386978660495846717521 = 124 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 126 ≤ 156797152873339593881901886338025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (156797152873339593881901886338025000000 : Nat) < 2 ^ (126 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 156797152873339593881901886338025000000 = 126 := N3.log2 hInt8 hInt9
  have hInt11 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt12 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge13 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge13]
  have hBridge16 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge15
  have hBridge17 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge16.trans hBridge14
  have hInt18 : (156797152873339593881901886338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (39199288218334898470475471584506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26764312221589386386978660495846717521 : Int) * 4 * (39199288218334898470475471584506250000 : Int) = (26764312221589386386978660495846717521 : Int) * 156797152873339593881901886338025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS001G014082E2LogArgument / pow2z (-2 : Int)) = N3.frac (26764312221589386386978660495846717521) (39199288218334898470475471584506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (39199288218334898470475471584506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39199288218334898470475471584506249999 rfl
  have hInt41 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt42 : (26764312221589386386978660495846717521 : Int) * 3 ≤ (4 : Int) * 39199288218334898470475471584506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76504216208571434720965904850484847437 rfl
  have hBridge43 : (q11EdgeS001G014082E2LogArgument / pow2z (-2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : 0 < (39199288218334898470475471584506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39199288218334898470475471584506249999 rfl
  have hInt46 : (2 : Int) * 39199288218334898470475471584506250000 ≤ (26764312221589386386978660495846717521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1894360228098362219985038318527652563 rfl
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G014082E2LogArgument / pow2z (-2 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (124 : Int) - 126 = -2 := rfl
  have he : (Nat.log2 q11EdgeS001G014082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G014082E2LogArgument.den : Int) = -2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 26764312221589386386978660495846717521 : Int) - (Nat.log2 156797152873339593881901886338025000000 : Int)) = -2
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS001G014082E2LogArgument (-2) he hBridge43 hBridge47
theorem q11EdgeS001G014082E2LogDown_exact : rdn (q11EdgeS001G014082E2LogArgument / pow2z q11EdgeS001G014082E2LogK) = q11EdgeS001G014082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS001G014082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS001G014082E2LogK]
  have hBridge9 : pow2z q11EdgeS001G014082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS001G014082E2LogArgument = N3.frac (26764312221589386386978660495846717521) (156797152873339593881901886338025000000) := rfl
  have hInt11 : (156797152873339593881901886338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (39199288218334898470475471584506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (26764312221589386386978660495846717521 : Int) * 4 * (39199288218334898470475471584506250000 : Int) = (26764312221589386386978660495846717521 : Int) * 156797152873339593881901886338025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS001G014082E2LogArgument / pow2z q11EdgeS001G014082E2LogK) = N3.frac (26764312221589386386978660495846717521) (39199288218334898470475471584506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (39199288218334898470475471584506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (750719562384 : Int) * 39199288218334898470475471584506250000 ≤ (26764312221589386386978660495846717521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32175011321505480037932594188269463296 rfl
  have hInt19 : (26764312221589386386978660495846717521 : Int) * 1099511627776 < ((750719562384 : Int)+1) * 39199288218334898470475471584506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7024276896829418432542877396236786703 rfl
  have hBridge20 : (rdn (q11EdgeS001G014082E2LogArgument / pow2z q11EdgeS001G014082E2LogK)) = N3.frac (750719562384) 1099511627776 := root129_rdn_cert (750719562384 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS001G014082E2LogDown = N3.frac (46919972649) (68719476736) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (750719562384 : Int) * 68719476736 = (46919972649 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS001G014082E2LogArgument / pow2z q11EdgeS001G014082E2LogK)) = q11EdgeS001G014082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS001G014082E2LogUp_exact : rup (q11EdgeS001G014082E2LogArgument / pow2z q11EdgeS001G014082E2LogK) = q11EdgeS001G014082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt10 : (-(-2 : Int)).toNat = 2 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 2 = 4 := rfl
  have hBridge12 : (2 : Rat) ^ 2 = 4 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-2 : Int) = ((1 : Rat) / (4 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS001G014082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS001G014082E2LogK]
  have hBridge16 : pow2z q11EdgeS001G014082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS001G014082E2LogArgument = N3.frac (26764312221589386386978660495846717521) (156797152873339593881901886338025000000) := rfl
  have hInt18 : (156797152873339593881901886338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (39199288218334898470475471584506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26764312221589386386978660495846717521 : Int) * 4 * (39199288218334898470475471584506250000 : Int) = (26764312221589386386978660495846717521 : Int) * 156797152873339593881901886338025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS001G014082E2LogArgument / pow2z q11EdgeS001G014082E2LogK) = N3.frac (26764312221589386386978660495846717521) (39199288218334898470475471584506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (39199288218334898470475471584506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((750719562385 : Int)-1) * 39199288218334898470475471584506250000 < (26764312221589386386978660495846717521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32175011321505480037932594188269463295 rfl
  have hInt26 : (26764312221589386386978660495846717521 : Int) * 1099511627776 ≤ (750719562385 : Int) * 39199288218334898470475471584506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7024276896829418432542877396236786704 rfl
  have hBridge27 : (rup (q11EdgeS001G014082E2LogArgument / pow2z q11EdgeS001G014082E2LogK)) = N3.frac (750719562385) 1099511627776 := root129_rup_cert (750719562385 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS001G014082E2LogUp = N3.frac (750719562385) (1099511627776) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (750719562385 : Int) * 1099511627776 = (750719562385 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS001G014082E2LogArgument / pow2z q11EdgeS001G014082E2LogK)) = q11EdgeS001G014082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS001G014082E2LogY_exact : logCoordinate q11EdgeS001G014082E2LogDown = q11EdgeS001G014082E2LogY := by
  have hBridge1 : q11EdgeS001G014082E2LogDown = N3.frac (46919972649) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((46919972649 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-21799504087 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS001G014082E2LogDown - (1 : Rat)) = N3.frac (-21799504087) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((46919972649 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (115639449385 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS001G014082E2LogDown + (1 : Rat)) = N3.frac (115639449385) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (115639449385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (115639449385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-21799504087 : Int) * 68719476736 * (115639449385 : Int) = (-21799504087 : Int) * 68719476736 * (115639449385 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G014082E2LogDown - (1 : Rat)) / (q11EdgeS001G014082E2LogDown + (1 : Rat))) = N3.frac (-21799504087) (115639449385) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G014082E2LogDown = ((q11EdgeS001G014082E2LogDown - (1 : Rat)) / (q11EdgeS001G014082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G014082E2LogDown = N3.frac (-21799504087) (115639449385) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G014082E2LogY = N3.frac (-21799504087) (115639449385) := rfl
  have hInt23 : (115639449385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (115639449385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-21799504087 : Int) * 115639449385 = (-21799504087 : Int) * 115639449385 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G014082E2LogDown = q11EdgeS001G014082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G014082E2LogH0 : Rat := ((299929298051452989692178573428524266442062107717592711910088034072886579090376573345159841179382454389640985034812 : Rat) / 296342121601289611875809878558688177364414756355359956678422390637675021168020319318681430109753651949880439453125)
def q11EdgeS001G014082E2LogH1 : Rat := ((7548480052361560832941214792110697148974787678286135824160274527062977057131883992890188423 : Rat) / 22160591875991097890614085356480374917563191775750442926023671517878459598426762756458203125)
def q11EdgeS001G014082E2LogH2 : Rat := ((340088054314512999729490557605141014499780830140626762679469683495392 : Rat) / 1657178634075438603134048945607068566832415148420754479155180944953125)
def q11EdgeS001G014082E2LogH3 : Rat := ((18207055728450847323463328977121277117638337743 : Rat) / 123924534173269462559259066878824899320051383125)
def q11EdgeS001G014082E2LogH4 : Rat := ((151374270200677912992596 : Rat) / 1323875743152531710944275)
def q11EdgeS001G014082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G014082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G014082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G014082E2LogP1 : Rat := ((475218378439129703569 : Rat) / 13372482254065976878225)
def q11EdgeS001G014082E2LogP2 : Rat := ((225832507206315895116196878720597811337761 : Rat) / 178823281635309469782480615986760316479150625)
def q11EdgeS001G014082E2LogP3 : Rat := ((107319757873428512978490757581213637257499953438879175266169009 : Rat) / 2391311160282018186340618969129969071908246967418116131537057640625)
def q11EdgeS001G014082E2LogP4 : Rat := ((51000321311090720698645843431692663618634080180445932483612869125087395596424493121 : Rat) / 31977766054821209077365202534603715609759295491703380845633003633302250502780321437890625)
def q11EdgeS001G014082E2LogP5 : Rat := ((24236289993331121680524526124513863205220083233636277845880219607311018412630410629909901358515809648849 : Rat) / 427622109092770002706796361556548596485446978867763285250248759938924994470447791224648528296902816666494140625)
def q11EdgeS001G014082E2LogP6 : Rat := ((11517530430011321302323315944541108388390538220852938363668737604496041815617467553745634755200961097425849231821091352042081 : Rat) / 5718369065289332072718097661803233147916535972368692542991144058017862213478558928382694904320398618605178555682657753103691650390625)
theorem q11EdgeS001G014082E2LogH6_exact : hsum (q11EdgeS001G014082E2LogY ^ 2) 6 0 = q11EdgeS001G014082E2LogH6 := by
  have hBridge1 : q11EdgeS001G014082E2LogY = N3.frac (-21799504087) (115639449385) := rfl
  have hInt2 : (115639449385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (115639449385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13372482254065976878225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21799504087 : Int) * (-21799504087 : Int) * (13372482254065976878225 : Int) = (475218378439129703569 : Int) * 115639449385 * 115639449385 := rfl
  have hBridge6 : (q11EdgeS001G014082E2LogY * q11EdgeS001G014082E2LogY) = N3.frac (475218378439129703569) (13372482254065976878225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082E2LogY ^ 2) = (q11EdgeS001G014082E2LogY * q11EdgeS001G014082E2LogY) := pow_two q11EdgeS001G014082E2LogY
  have hBridge8 : (q11EdgeS001G014082E2LogY ^ 2) = N3.frac (475218378439129703569) (13372482254065976878225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G014082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G014082E2LogH5_exact : hsum (q11EdgeS001G014082E2LogY ^ 2) 5 1 = q11EdgeS001G014082E2LogH5 := by
  have hBridge1 : q11EdgeS001G014082E2LogY = N3.frac (-21799504087) (115639449385) := rfl
  have hInt2 : (115639449385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (115639449385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13372482254065976878225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21799504087 : Int) * (-21799504087 : Int) * (13372482254065976878225 : Int) = (475218378439129703569 : Int) * 115639449385 * 115639449385 := rfl
  have hBridge6 : (q11EdgeS001G014082E2LogY * q11EdgeS001G014082E2LogY) = N3.frac (475218378439129703569) (13372482254065976878225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082E2LogY ^ 2) = (q11EdgeS001G014082E2LogY * q11EdgeS001G014082E2LogY) := pow_two q11EdgeS001G014082E2LogY
  have hBridge8 : (q11EdgeS001G014082E2LogY ^ 2) = N3.frac (475218378439129703569) (13372482254065976878225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G014082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (13372482254065976878225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (475218378439129703569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 13372482254065976878225 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G014082E2LogY ^ 2) * q11EdgeS001G014082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G014082E2LogY ^ 2) * q11EdgeS001G014082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G014082E2LogY ^ 2) * q11EdgeS001G014082E2LogH6)) = q11EdgeS001G014082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G014082E2LogY ^ 2) 5 0 q11EdgeS001G014082E2LogH6 q11EdgeS001G014082E2LogH5 q11EdgeS001G014082E2LogH6_exact hBridge32
theorem q11EdgeS001G014082E2LogH4_exact : hsum (q11EdgeS001G014082E2LogY ^ 2) 4 2 = q11EdgeS001G014082E2LogH4 := by
  have hBridge1 : q11EdgeS001G014082E2LogY = N3.frac (-21799504087) (115639449385) := rfl
  have hInt2 : (115639449385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (115639449385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13372482254065976878225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21799504087 : Int) * (-21799504087 : Int) * (13372482254065976878225 : Int) = (475218378439129703569 : Int) * 115639449385 * 115639449385 := rfl
  have hBridge6 : (q11EdgeS001G014082E2LogY * q11EdgeS001G014082E2LogY) = N3.frac (475218378439129703569) (13372482254065976878225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082E2LogY ^ 2) = (q11EdgeS001G014082E2LogY * q11EdgeS001G014082E2LogY) := pow_two q11EdgeS001G014082E2LogY
  have hBridge8 : (q11EdgeS001G014082E2LogY ^ 2) = N3.frac (475218378439129703569) (13372482254065976878225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082E2LogH4 = N3.frac (151374270200677912992596) (1323875743152531710944275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G014082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (13372482254065976878225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (147097304794725745660475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (475218378439129703569 : Int) * (1 : Int) * (147097304794725745660475 : Int) = (475218378439129703569 : Int) * 13372482254065976878225 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G014082E2LogY ^ 2) * q11EdgeS001G014082E2LogH5) = N3.frac (475218378439129703569) (147097304794725745660475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (147097304794725745660475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1323875743152531710944275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 147097304794725745660475 + (475218378439129703569 : Int) * 9) * (1323875743152531710944275 : Int) = (151374270200677912992596 : Int) * 9 * 147097304794725745660475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G014082E2LogY ^ 2) * q11EdgeS001G014082E2LogH5)) = N3.frac (151374270200677912992596) (1323875743152531710944275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1323875743152531710944275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1323875743152531710944275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (151374270200677912992596 : Int) * 1323875743152531710944275 = (151374270200677912992596 : Int) * 1323875743152531710944275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G014082E2LogY ^ 2) * q11EdgeS001G014082E2LogH5)) = q11EdgeS001G014082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G014082E2LogY ^ 2) 4 1 q11EdgeS001G014082E2LogH5 q11EdgeS001G014082E2LogH4 q11EdgeS001G014082E2LogH5_exact hBridge32
theorem q11EdgeS001G014082E2LogH3_exact : hsum (q11EdgeS001G014082E2LogY ^ 2) 3 3 = q11EdgeS001G014082E2LogH3 := by
  have hBridge1 : q11EdgeS001G014082E2LogY = N3.frac (-21799504087) (115639449385) := rfl
  have hInt2 : (115639449385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (115639449385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13372482254065976878225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21799504087 : Int) * (-21799504087 : Int) * (13372482254065976878225 : Int) = (475218378439129703569 : Int) * 115639449385 * 115639449385 := rfl
  have hBridge6 : (q11EdgeS001G014082E2LogY * q11EdgeS001G014082E2LogY) = N3.frac (475218378439129703569) (13372482254065976878225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082E2LogY ^ 2) = (q11EdgeS001G014082E2LogY * q11EdgeS001G014082E2LogY) := pow_two q11EdgeS001G014082E2LogY
  have hBridge8 : (q11EdgeS001G014082E2LogY ^ 2) = N3.frac (475218378439129703569) (13372482254065976878225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082E2LogH3 = N3.frac (18207055728450847323463328977121277117638337743) (123924534173269462559259066878824899320051383125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G014082E2LogH4 = N3.frac (151374270200677912992596) (1323875743152531710944275) := rfl
  have hInt19 : (13372482254065976878225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1323875743152531710944275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17703504881895637508465580982689271331435911875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (475218378439129703569 : Int) * (151374270200677912992596 : Int) * (17703504881895637508465580982689271331435911875 : Int) = (71935835222172830713963999204572255171775124 : Int) * 13372482254065976878225 * 1323875743152531710944275 := rfl
  have hBridge23 : ((q11EdgeS001G014082E2LogY ^ 2) * q11EdgeS001G014082E2LogH4) = N3.frac (71935835222172830713963999204572255171775124) (17703504881895637508465580982689271331435911875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17703504881895637508465580982689271331435911875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (123924534173269462559259066878824899320051383125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17703504881895637508465580982689271331435911875 + (71935835222172830713963999204572255171775124 : Int) * 7) * (123924534173269462559259066878824899320051383125 : Int) = (18207055728450847323463328977121277117638337743 : Int) * 7 * 17703504881895637508465580982689271331435911875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G014082E2LogY ^ 2) * q11EdgeS001G014082E2LogH4)) = N3.frac (18207055728450847323463328977121277117638337743) (123924534173269462559259066878824899320051383125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (123924534173269462559259066878824899320051383125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (123924534173269462559259066878824899320051383125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18207055728450847323463328977121277117638337743 : Int) * 123924534173269462559259066878824899320051383125 = (18207055728450847323463328977121277117638337743 : Int) * 123924534173269462559259066878824899320051383125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G014082E2LogY ^ 2) * q11EdgeS001G014082E2LogH4)) = q11EdgeS001G014082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G014082E2LogY ^ 2) 3 2 q11EdgeS001G014082E2LogH4 q11EdgeS001G014082E2LogH3 q11EdgeS001G014082E2LogH4_exact hBridge32
theorem q11EdgeS001G014082E2LogH2_exact : hsum (q11EdgeS001G014082E2LogY ^ 2) 2 4 = q11EdgeS001G014082E2LogH2 := by
  have hBridge1 : q11EdgeS001G014082E2LogY = N3.frac (-21799504087) (115639449385) := rfl
  have hInt2 : (115639449385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (115639449385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13372482254065976878225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21799504087 : Int) * (-21799504087 : Int) * (13372482254065976878225 : Int) = (475218378439129703569 : Int) * 115639449385 * 115639449385 := rfl
  have hBridge6 : (q11EdgeS001G014082E2LogY * q11EdgeS001G014082E2LogY) = N3.frac (475218378439129703569) (13372482254065976878225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082E2LogY ^ 2) = (q11EdgeS001G014082E2LogY * q11EdgeS001G014082E2LogY) := pow_two q11EdgeS001G014082E2LogY
  have hBridge8 : (q11EdgeS001G014082E2LogY ^ 2) = N3.frac (475218378439129703569) (13372482254065976878225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082E2LogH2 = N3.frac (340088054314512999729490557605141014499780830140626762679469683495392) (1657178634075438603134048945607068566832415148420754479155180944953125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G014082E2LogH3 = N3.frac (18207055728450847323463328977121277117638337743) (123924534173269462559259066878824899320051383125) := rfl
  have hInt19 : (13372482254065976878225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (123924534173269462559259066878824899320051383125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1657178634075438603134048945607068566832415148420754479155180944953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (475218378439129703569 : Int) * (18207055728450847323463328977121277117638337743 : Int) * (1657178634075438603134048945607068566832415148420754479155180944953125 : Int) = (8652327499425279102680768483727301133297800456475866848433494504767 : Int) * 13372482254065976878225 * 123924534173269462559259066878824899320051383125 := rfl
  have hBridge23 : ((q11EdgeS001G014082E2LogY ^ 2) * q11EdgeS001G014082E2LogH3) = N3.frac (8652327499425279102680768483727301133297800456475866848433494504767) (1657178634075438603134048945607068566832415148420754479155180944953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1657178634075438603134048945607068566832415148420754479155180944953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1657178634075438603134048945607068566832415148420754479155180944953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1657178634075438603134048945607068566832415148420754479155180944953125 + (8652327499425279102680768483727301133297800456475866848433494504767 : Int) * 5) * (1657178634075438603134048945607068566832415148420754479155180944953125 : Int) = (340088054314512999729490557605141014499780830140626762679469683495392 : Int) * 5 * 1657178634075438603134048945607068566832415148420754479155180944953125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G014082E2LogY ^ 2) * q11EdgeS001G014082E2LogH3)) = N3.frac (340088054314512999729490557605141014499780830140626762679469683495392) (1657178634075438603134048945607068566832415148420754479155180944953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1657178634075438603134048945607068566832415148420754479155180944953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1657178634075438603134048945607068566832415148420754479155180944953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (340088054314512999729490557605141014499780830140626762679469683495392 : Int) * 1657178634075438603134048945607068566832415148420754479155180944953125 = (340088054314512999729490557605141014499780830140626762679469683495392 : Int) * 1657178634075438603134048945607068566832415148420754479155180944953125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G014082E2LogY ^ 2) * q11EdgeS001G014082E2LogH3)) = q11EdgeS001G014082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G014082E2LogY ^ 2) 2 3 q11EdgeS001G014082E2LogH3 q11EdgeS001G014082E2LogH2 q11EdgeS001G014082E2LogH3_exact hBridge32
theorem q11EdgeS001G014082E2LogH1_exact : hsum (q11EdgeS001G014082E2LogY ^ 2) 1 5 = q11EdgeS001G014082E2LogH1 := by
  have hBridge1 : q11EdgeS001G014082E2LogY = N3.frac (-21799504087) (115639449385) := rfl
  have hInt2 : (115639449385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (115639449385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13372482254065976878225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21799504087 : Int) * (-21799504087 : Int) * (13372482254065976878225 : Int) = (475218378439129703569 : Int) * 115639449385 * 115639449385 := rfl
  have hBridge6 : (q11EdgeS001G014082E2LogY * q11EdgeS001G014082E2LogY) = N3.frac (475218378439129703569) (13372482254065976878225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082E2LogY ^ 2) = (q11EdgeS001G014082E2LogY * q11EdgeS001G014082E2LogY) := pow_two q11EdgeS001G014082E2LogY
  have hBridge8 : (q11EdgeS001G014082E2LogY ^ 2) = N3.frac (475218378439129703569) (13372482254065976878225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082E2LogH1 = N3.frac (7548480052361560832941214792110697148974787678286135824160274527062977057131883992890188423) (22160591875991097890614085356480374917563191775750442926023671517878459598426762756458203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G014082E2LogH2 = N3.frac (340088054314512999729490557605141014499780830140626762679469683495392) (1657178634075438603134048945607068566832415148420754479155180944953125) := rfl
  have hInt19 : (13372482254065976878225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1657178634075438603134048945607068566832415148420754479155180944953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (22160591875991097890614085356480374917563191775750442926023671517878459598426762756458203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (475218378439129703569 : Int) * (340088054314512999729490557605141014499780830140626762679469683495392 : Int) * (22160591875991097890614085356480374917563191775750442926023671517878459598426762756458203125 : Int) = (161616093697861536069853006617238843120390419702654848819050687770157190989629740737454048 : Int) * 13372482254065976878225 * 1657178634075438603134048945607068566832415148420754479155180944953125 := rfl
  have hBridge23 : ((q11EdgeS001G014082E2LogY ^ 2) * q11EdgeS001G014082E2LogH2) = N3.frac (161616093697861536069853006617238843120390419702654848819050687770157190989629740737454048) (22160591875991097890614085356480374917563191775750442926023671517878459598426762756458203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22160591875991097890614085356480374917563191775750442926023671517878459598426762756458203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22160591875991097890614085356480374917563191775750442926023671517878459598426762756458203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 22160591875991097890614085356480374917563191775750442926023671517878459598426762756458203125 + (161616093697861536069853006617238843120390419702654848819050687770157190989629740737454048 : Int) * 3) * (22160591875991097890614085356480374917563191775750442926023671517878459598426762756458203125 : Int) = (7548480052361560832941214792110697148974787678286135824160274527062977057131883992890188423 : Int) * 3 * 22160591875991097890614085356480374917563191775750442926023671517878459598426762756458203125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G014082E2LogY ^ 2) * q11EdgeS001G014082E2LogH2)) = N3.frac (7548480052361560832941214792110697148974787678286135824160274527062977057131883992890188423) (22160591875991097890614085356480374917563191775750442926023671517878459598426762756458203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22160591875991097890614085356480374917563191775750442926023671517878459598426762756458203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22160591875991097890614085356480374917563191775750442926023671517878459598426762756458203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7548480052361560832941214792110697148974787678286135824160274527062977057131883992890188423 : Int) * 22160591875991097890614085356480374917563191775750442926023671517878459598426762756458203125 = (7548480052361560832941214792110697148974787678286135824160274527062977057131883992890188423 : Int) * 22160591875991097890614085356480374917563191775750442926023671517878459598426762756458203125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G014082E2LogY ^ 2) * q11EdgeS001G014082E2LogH2)) = q11EdgeS001G014082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G014082E2LogY ^ 2) 1 4 q11EdgeS001G014082E2LogH2 q11EdgeS001G014082E2LogH1 q11EdgeS001G014082E2LogH2_exact hBridge32
theorem q11EdgeS001G014082E2LogH0_exact : hsum (q11EdgeS001G014082E2LogY ^ 2) 0 6 = q11EdgeS001G014082E2LogH0 := by
  have hBridge1 : q11EdgeS001G014082E2LogY = N3.frac (-21799504087) (115639449385) := rfl
  have hInt2 : (115639449385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (115639449385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13372482254065976878225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21799504087 : Int) * (-21799504087 : Int) * (13372482254065976878225 : Int) = (475218378439129703569 : Int) * 115639449385 * 115639449385 := rfl
  have hBridge6 : (q11EdgeS001G014082E2LogY * q11EdgeS001G014082E2LogY) = N3.frac (475218378439129703569) (13372482254065976878225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082E2LogY ^ 2) = (q11EdgeS001G014082E2LogY * q11EdgeS001G014082E2LogY) := pow_two q11EdgeS001G014082E2LogY
  have hBridge8 : (q11EdgeS001G014082E2LogY ^ 2) = N3.frac (475218378439129703569) (13372482254065976878225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082E2LogH0 = N3.frac (299929298051452989692178573428524266442062107717592711910088034072886579090376573345159841179382454389640985034812) (296342121601289611875809878558688177364414756355359956678422390637675021168020319318681430109753651949880439453125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G014082E2LogH1 = N3.frac (7548480052361560832941214792110697148974787678286135824160274527062977057131883992890188423) (22160591875991097890614085356480374917563191775750442926023671517878459598426762756458203125) := rfl
  have hInt19 : (13372482254065976878225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22160591875991097890614085356480374917563191775750442926023671517878459598426762756458203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (296342121601289611875809878558688177364414756355359956678422390637675021168020319318681430109753651949880439453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (475218378439129703569 : Int) * (7548480052361560832941214792110697148974787678286135824160274527062977057131883992890188423 : Int) * (296342121601289611875809878558688177364414756355359956678422390637675021168020319318681430109753651949880439453125 : Int) = (3587176450163377816368694869836089077647351362232755231665643435211557922356254026478411069628802439760545581687 : Int) * 13372482254065976878225 * 22160591875991097890614085356480374917563191775750442926023671517878459598426762756458203125 := rfl
  have hBridge23 : ((q11EdgeS001G014082E2LogY ^ 2) * q11EdgeS001G014082E2LogH1) = N3.frac (3587176450163377816368694869836089077647351362232755231665643435211557922356254026478411069628802439760545581687) (296342121601289611875809878558688177364414756355359956678422390637675021168020319318681430109753651949880439453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (296342121601289611875809878558688177364414756355359956678422390637675021168020319318681430109753651949880439453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (296342121601289611875809878558688177364414756355359956678422390637675021168020319318681430109753651949880439453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 296342121601289611875809878558688177364414756355359956678422390637675021168020319318681430109753651949880439453125 + (3587176450163377816368694869836089077647351362232755231665643435211557922356254026478411069628802439760545581687 : Int) * 1) * (296342121601289611875809878558688177364414756355359956678422390637675021168020319318681430109753651949880439453125 : Int) = (299929298051452989692178573428524266442062107717592711910088034072886579090376573345159841179382454389640985034812 : Int) * 1 * 296342121601289611875809878558688177364414756355359956678422390637675021168020319318681430109753651949880439453125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G014082E2LogY ^ 2) * q11EdgeS001G014082E2LogH1)) = N3.frac (299929298051452989692178573428524266442062107717592711910088034072886579090376573345159841179382454389640985034812) (296342121601289611875809878558688177364414756355359956678422390637675021168020319318681430109753651949880439453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (296342121601289611875809878558688177364414756355359956678422390637675021168020319318681430109753651949880439453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (296342121601289611875809878558688177364414756355359956678422390637675021168020319318681430109753651949880439453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (299929298051452989692178573428524266442062107717592711910088034072886579090376573345159841179382454389640985034812 : Int) * 296342121601289611875809878558688177364414756355359956678422390637675021168020319318681430109753651949880439453125 = (299929298051452989692178573428524266442062107717592711910088034072886579090376573345159841179382454389640985034812 : Int) * 296342121601289611875809878558688177364414756355359956678422390637675021168020319318681430109753651949880439453125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G014082E2LogY ^ 2) * q11EdgeS001G014082E2LogH1)) = q11EdgeS001G014082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G014082E2LogY ^ 2) 0 5 q11EdgeS001G014082E2LogH1 q11EdgeS001G014082E2LogH0 q11EdgeS001G014082E2LogH1_exact hBridge32
theorem q11EdgeS001G014082E2LogP0_exact : (q11EdgeS001G014082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G014082E2LogP0 := by
  have hBridge1 : q11EdgeS001G014082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G014082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G014082E2LogP1_exact : (q11EdgeS001G014082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G014082E2LogP1 := by
  have hBridge1 : q11EdgeS001G014082E2LogP1 = N3.frac (475218378439129703569) (13372482254065976878225) := rfl
  have hBridge2 : q11EdgeS001G014082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G014082E2LogY = N3.frac (-21799504087) (115639449385) := rfl
  have hInt4 : (115639449385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (115639449385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13372482254065976878225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-21799504087 : Int) * (-21799504087 : Int) * (13372482254065976878225 : Int) = (475218378439129703569 : Int) * 115639449385 * 115639449385 := rfl
  have hBridge8 : (q11EdgeS001G014082E2LogY * q11EdgeS001G014082E2LogY) = N3.frac (475218378439129703569) (13372482254065976878225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082E2LogY ^ 2) = (q11EdgeS001G014082E2LogY * q11EdgeS001G014082E2LogY) := pow_two q11EdgeS001G014082E2LogY
  have hBridge10 : (q11EdgeS001G014082E2LogY ^ 2) = N3.frac (475218378439129703569) (13372482254065976878225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13372482254065976878225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13372482254065976878225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (475218378439129703569 : Int) * (13372482254065976878225 : Int) = (475218378439129703569 : Int) * 1 * 13372482254065976878225 := rfl
  have hBridge15 : (q11EdgeS001G014082E2LogP0 * (q11EdgeS001G014082E2LogY ^ 2)) = N3.frac (475218378439129703569) (13372482254065976878225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13372482254065976878225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13372482254065976878225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (475218378439129703569 : Int) * 13372482254065976878225 = (475218378439129703569 : Int) * 13372482254065976878225 := rfl
  have hBridge19 : (q11EdgeS001G014082E2LogP0 * (q11EdgeS001G014082E2LogY ^ 2)) = q11EdgeS001G014082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082E2LogY ^ 2) 0 q11EdgeS001G014082E2LogP0 q11EdgeS001G014082E2LogP1 q11EdgeS001G014082E2LogP0_exact hBridge19
theorem q11EdgeS001G014082E2LogP2_exact : (q11EdgeS001G014082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G014082E2LogP2 := by
  have hBridge1 : q11EdgeS001G014082E2LogP2 = N3.frac (225832507206315895116196878720597811337761) (178823281635309469782480615986760316479150625) := rfl
  have hBridge2 : q11EdgeS001G014082E2LogP1 = N3.frac (475218378439129703569) (13372482254065976878225) := rfl
  have hBridge3 : q11EdgeS001G014082E2LogY = N3.frac (-21799504087) (115639449385) := rfl
  have hInt4 : (115639449385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (115639449385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13372482254065976878225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-21799504087 : Int) * (-21799504087 : Int) * (13372482254065976878225 : Int) = (475218378439129703569 : Int) * 115639449385 * 115639449385 := rfl
  have hBridge8 : (q11EdgeS001G014082E2LogY * q11EdgeS001G014082E2LogY) = N3.frac (475218378439129703569) (13372482254065976878225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082E2LogY ^ 2) = (q11EdgeS001G014082E2LogY * q11EdgeS001G014082E2LogY) := pow_two q11EdgeS001G014082E2LogY
  have hBridge10 : (q11EdgeS001G014082E2LogY ^ 2) = N3.frac (475218378439129703569) (13372482254065976878225) := hBridge9.trans hBridge8
  have hInt11 : (13372482254065976878225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13372482254065976878225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (178823281635309469782480615986760316479150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (475218378439129703569 : Int) * (475218378439129703569 : Int) * (178823281635309469782480615986760316479150625 : Int) = (225832507206315895116196878720597811337761 : Int) * 13372482254065976878225 * 13372482254065976878225 := rfl
  have hBridge15 : (q11EdgeS001G014082E2LogP1 * (q11EdgeS001G014082E2LogY ^ 2)) = N3.frac (225832507206315895116196878720597811337761) (178823281635309469782480615986760316479150625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (178823281635309469782480615986760316479150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (178823281635309469782480615986760316479150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (225832507206315895116196878720597811337761 : Int) * 178823281635309469782480615986760316479150625 = (225832507206315895116196878720597811337761 : Int) * 178823281635309469782480615986760316479150625 := rfl
  have hBridge19 : (q11EdgeS001G014082E2LogP1 * (q11EdgeS001G014082E2LogY ^ 2)) = q11EdgeS001G014082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082E2LogY ^ 2) 1 q11EdgeS001G014082E2LogP1 q11EdgeS001G014082E2LogP2 q11EdgeS001G014082E2LogP1_exact hBridge19
theorem q11EdgeS001G014082E2LogP3_exact : (q11EdgeS001G014082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G014082E2LogP3 := by
  have hBridge1 : q11EdgeS001G014082E2LogP3 = N3.frac (107319757873428512978490757581213637257499953438879175266169009) (2391311160282018186340618969129969071908246967418116131537057640625) := rfl
  have hBridge2 : q11EdgeS001G014082E2LogP2 = N3.frac (225832507206315895116196878720597811337761) (178823281635309469782480615986760316479150625) := rfl
  have hBridge3 : q11EdgeS001G014082E2LogY = N3.frac (-21799504087) (115639449385) := rfl
  have hInt4 : (115639449385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (115639449385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13372482254065976878225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-21799504087 : Int) * (-21799504087 : Int) * (13372482254065976878225 : Int) = (475218378439129703569 : Int) * 115639449385 * 115639449385 := rfl
  have hBridge8 : (q11EdgeS001G014082E2LogY * q11EdgeS001G014082E2LogY) = N3.frac (475218378439129703569) (13372482254065976878225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082E2LogY ^ 2) = (q11EdgeS001G014082E2LogY * q11EdgeS001G014082E2LogY) := pow_two q11EdgeS001G014082E2LogY
  have hBridge10 : (q11EdgeS001G014082E2LogY ^ 2) = N3.frac (475218378439129703569) (13372482254065976878225) := hBridge9.trans hBridge8
  have hInt11 : (178823281635309469782480615986760316479150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13372482254065976878225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2391311160282018186340618969129969071908246967418116131537057640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (225832507206315895116196878720597811337761 : Int) * (475218378439129703569 : Int) * (2391311160282018186340618969129969071908246967418116131537057640625 : Int) = (107319757873428512978490757581213637257499953438879175266169009 : Int) * 178823281635309469782480615986760316479150625 * 13372482254065976878225 := rfl
  have hBridge15 : (q11EdgeS001G014082E2LogP2 * (q11EdgeS001G014082E2LogY ^ 2)) = N3.frac (107319757873428512978490757581213637257499953438879175266169009) (2391311160282018186340618969129969071908246967418116131537057640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2391311160282018186340618969129969071908246967418116131537057640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2391311160282018186340618969129969071908246967418116131537057640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (107319757873428512978490757581213637257499953438879175266169009 : Int) * 2391311160282018186340618969129969071908246967418116131537057640625 = (107319757873428512978490757581213637257499953438879175266169009 : Int) * 2391311160282018186340618969129969071908246967418116131537057640625 := rfl
  have hBridge19 : (q11EdgeS001G014082E2LogP2 * (q11EdgeS001G014082E2LogY ^ 2)) = q11EdgeS001G014082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082E2LogY ^ 2) 2 q11EdgeS001G014082E2LogP2 q11EdgeS001G014082E2LogP3 q11EdgeS001G014082E2LogP2_exact hBridge19
theorem q11EdgeS001G014082E2LogP4_exact : (q11EdgeS001G014082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G014082E2LogP4 := by
  have hBridge1 : q11EdgeS001G014082E2LogP4 = N3.frac (51000321311090720698645843431692663618634080180445932483612869125087395596424493121) (31977766054821209077365202534603715609759295491703380845633003633302250502780321437890625) := rfl
  have hBridge2 : q11EdgeS001G014082E2LogP3 = N3.frac (107319757873428512978490757581213637257499953438879175266169009) (2391311160282018186340618969129969071908246967418116131537057640625) := rfl
  have hBridge3 : q11EdgeS001G014082E2LogY = N3.frac (-21799504087) (115639449385) := rfl
  have hInt4 : (115639449385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (115639449385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13372482254065976878225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-21799504087 : Int) * (-21799504087 : Int) * (13372482254065976878225 : Int) = (475218378439129703569 : Int) * 115639449385 * 115639449385 := rfl
  have hBridge8 : (q11EdgeS001G014082E2LogY * q11EdgeS001G014082E2LogY) = N3.frac (475218378439129703569) (13372482254065976878225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082E2LogY ^ 2) = (q11EdgeS001G014082E2LogY * q11EdgeS001G014082E2LogY) := pow_two q11EdgeS001G014082E2LogY
  have hBridge10 : (q11EdgeS001G014082E2LogY ^ 2) = N3.frac (475218378439129703569) (13372482254065976878225) := hBridge9.trans hBridge8
  have hInt11 : (2391311160282018186340618969129969071908246967418116131537057640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13372482254065976878225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31977766054821209077365202534603715609759295491703380845633003633302250502780321437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (107319757873428512978490757581213637257499953438879175266169009 : Int) * (475218378439129703569 : Int) * (31977766054821209077365202534603715609759295491703380845633003633302250502780321437890625 : Int) = (51000321311090720698645843431692663618634080180445932483612869125087395596424493121 : Int) * 2391311160282018186340618969129969071908246967418116131537057640625 * 13372482254065976878225 := rfl
  have hBridge15 : (q11EdgeS001G014082E2LogP3 * (q11EdgeS001G014082E2LogY ^ 2)) = N3.frac (51000321311090720698645843431692663618634080180445932483612869125087395596424493121) (31977766054821209077365202534603715609759295491703380845633003633302250502780321437890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31977766054821209077365202534603715609759295491703380845633003633302250502780321437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31977766054821209077365202534603715609759295491703380845633003633302250502780321437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (51000321311090720698645843431692663618634080180445932483612869125087395596424493121 : Int) * 31977766054821209077365202534603715609759295491703380845633003633302250502780321437890625 = (51000321311090720698645843431692663618634080180445932483612869125087395596424493121 : Int) * 31977766054821209077365202534603715609759295491703380845633003633302250502780321437890625 := rfl
  have hBridge19 : (q11EdgeS001G014082E2LogP3 * (q11EdgeS001G014082E2LogY ^ 2)) = q11EdgeS001G014082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082E2LogY ^ 2) 3 q11EdgeS001G014082E2LogP3 q11EdgeS001G014082E2LogP4 q11EdgeS001G014082E2LogP3_exact hBridge19
theorem q11EdgeS001G014082E2LogP5_exact : (q11EdgeS001G014082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G014082E2LogP5 := by
  have hBridge1 : q11EdgeS001G014082E2LogP5 = N3.frac (24236289993331121680524526124513863205220083233636277845880219607311018412630410629909901358515809648849) (427622109092770002706796361556548596485446978867763285250248759938924994470447791224648528296902816666494140625) := rfl
  have hBridge2 : q11EdgeS001G014082E2LogP4 = N3.frac (51000321311090720698645843431692663618634080180445932483612869125087395596424493121) (31977766054821209077365202534603715609759295491703380845633003633302250502780321437890625) := rfl
  have hBridge3 : q11EdgeS001G014082E2LogY = N3.frac (-21799504087) (115639449385) := rfl
  have hInt4 : (115639449385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (115639449385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13372482254065976878225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-21799504087 : Int) * (-21799504087 : Int) * (13372482254065976878225 : Int) = (475218378439129703569 : Int) * 115639449385 * 115639449385 := rfl
  have hBridge8 : (q11EdgeS001G014082E2LogY * q11EdgeS001G014082E2LogY) = N3.frac (475218378439129703569) (13372482254065976878225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082E2LogY ^ 2) = (q11EdgeS001G014082E2LogY * q11EdgeS001G014082E2LogY) := pow_two q11EdgeS001G014082E2LogY
  have hBridge10 : (q11EdgeS001G014082E2LogY ^ 2) = N3.frac (475218378439129703569) (13372482254065976878225) := hBridge9.trans hBridge8
  have hInt11 : (31977766054821209077365202534603715609759295491703380845633003633302250502780321437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13372482254065976878225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (427622109092770002706796361556548596485446978867763285250248759938924994470447791224648528296902816666494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (51000321311090720698645843431692663618634080180445932483612869125087395596424493121 : Int) * (475218378439129703569 : Int) * (427622109092770002706796361556548596485446978867763285250248759938924994470447791224648528296902816666494140625 : Int) = (24236289993331121680524526124513863205220083233636277845880219607311018412630410629909901358515809648849 : Int) * 31977766054821209077365202534603715609759295491703380845633003633302250502780321437890625 * 13372482254065976878225 := rfl
  have hBridge15 : (q11EdgeS001G014082E2LogP4 * (q11EdgeS001G014082E2LogY ^ 2)) = N3.frac (24236289993331121680524526124513863205220083233636277845880219607311018412630410629909901358515809648849) (427622109092770002706796361556548596485446978867763285250248759938924994470447791224648528296902816666494140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (427622109092770002706796361556548596485446978867763285250248759938924994470447791224648528296902816666494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (427622109092770002706796361556548596485446978867763285250248759938924994470447791224648528296902816666494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24236289993331121680524526124513863205220083233636277845880219607311018412630410629909901358515809648849 : Int) * 427622109092770002706796361556548596485446978867763285250248759938924994470447791224648528296902816666494140625 = (24236289993331121680524526124513863205220083233636277845880219607311018412630410629909901358515809648849 : Int) * 427622109092770002706796361556548596485446978867763285250248759938924994470447791224648528296902816666494140625 := rfl
  have hBridge19 : (q11EdgeS001G014082E2LogP4 * (q11EdgeS001G014082E2LogY ^ 2)) = q11EdgeS001G014082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082E2LogY ^ 2) 4 q11EdgeS001G014082E2LogP4 q11EdgeS001G014082E2LogP5 q11EdgeS001G014082E2LogP4_exact hBridge19
theorem q11EdgeS001G014082E2LogP6_exact : (q11EdgeS001G014082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G014082E2LogP6 := by
  have hBridge1 : q11EdgeS001G014082E2LogP6 = N3.frac (11517530430011321302323315944541108388390538220852938363668737604496041815617467553745634755200961097425849231821091352042081) (5718369065289332072718097661803233147916535972368692542991144058017862213478558928382694904320398618605178555682657753103691650390625) := rfl
  have hBridge2 : q11EdgeS001G014082E2LogP5 = N3.frac (24236289993331121680524526124513863205220083233636277845880219607311018412630410629909901358515809648849) (427622109092770002706796361556548596485446978867763285250248759938924994470447791224648528296902816666494140625) := rfl
  have hBridge3 : q11EdgeS001G014082E2LogY = N3.frac (-21799504087) (115639449385) := rfl
  have hInt4 : (115639449385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (115639449385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13372482254065976878225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-21799504087 : Int) * (-21799504087 : Int) * (13372482254065976878225 : Int) = (475218378439129703569 : Int) * 115639449385 * 115639449385 := rfl
  have hBridge8 : (q11EdgeS001G014082E2LogY * q11EdgeS001G014082E2LogY) = N3.frac (475218378439129703569) (13372482254065976878225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082E2LogY ^ 2) = (q11EdgeS001G014082E2LogY * q11EdgeS001G014082E2LogY) := pow_two q11EdgeS001G014082E2LogY
  have hBridge10 : (q11EdgeS001G014082E2LogY ^ 2) = N3.frac (475218378439129703569) (13372482254065976878225) := hBridge9.trans hBridge8
  have hInt11 : (427622109092770002706796361556548596485446978867763285250248759938924994470447791224648528296902816666494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13372482254065976878225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5718369065289332072718097661803233147916535972368692542991144058017862213478558928382694904320398618605178555682657753103691650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24236289993331121680524526124513863205220083233636277845880219607311018412630410629909901358515809648849 : Int) * (475218378439129703569 : Int) * (5718369065289332072718097661803233147916535972368692542991144058017862213478558928382694904320398618605178555682657753103691650390625 : Int) = (11517530430011321302323315944541108388390538220852938363668737604496041815617467553745634755200961097425849231821091352042081 : Int) * 427622109092770002706796361556548596485446978867763285250248759938924994470447791224648528296902816666494140625 * 13372482254065976878225 := rfl
  have hBridge15 : (q11EdgeS001G014082E2LogP5 * (q11EdgeS001G014082E2LogY ^ 2)) = N3.frac (11517530430011321302323315944541108388390538220852938363668737604496041815617467553745634755200961097425849231821091352042081) (5718369065289332072718097661803233147916535972368692542991144058017862213478558928382694904320398618605178555682657753103691650390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5718369065289332072718097661803233147916535972368692542991144058017862213478558928382694904320398618605178555682657753103691650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5718369065289332072718097661803233147916535972368692542991144058017862213478558928382694904320398618605178555682657753103691650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11517530430011321302323315944541108388390538220852938363668737604496041815617467553745634755200961097425849231821091352042081 : Int) * 5718369065289332072718097661803233147916535972368692542991144058017862213478558928382694904320398618605178555682657753103691650390625 = (11517530430011321302323315944541108388390538220852938363668737604496041815617467553745634755200961097425849231821091352042081 : Int) * 5718369065289332072718097661803233147916535972368692542991144058017862213478558928382694904320398618605178555682657753103691650390625 := rfl
  have hBridge19 : (q11EdgeS001G014082E2LogP5 * (q11EdgeS001G014082E2LogY ^ 2)) = q11EdgeS001G014082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082E2LogY ^ 2) 5 q11EdgeS001G014082E2LogP5 q11EdgeS001G014082E2LogP6 q11EdgeS001G014082E2LogP5_exact hBridge19
def q11EdgeS001G014082E2LogPositive : QI := ⟨((-1943808557385 : Rat) / 1099511627776), ((-1943808555651 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G014082E2LogPositive_exact : logPos q11EdgeS001G014082E2LogArgument q11EdgeS001G014082E2LogK = q11EdgeS001G014082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G014082E2LogArgument q11EdgeS001G014082E2LogK q11EdgeS001G014082E2LogDown q11EdgeS001G014082E2LogUp q11EdgeS001G014082E2LogY q11EdgeS001G014082E2LogH0 q11EdgeS001G014082E2LogP6 q11EdgeS001G014082E2LogPositive
    q11EdgeS001G014082E2LogDown_exact q11EdgeS001G014082E2LogUp_exact q11EdgeS001G014082E2LogY_exact q11EdgeS001G014082E2LogH0_exact q11EdgeS001G014082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082E2LogDown = N3.frac (46919972649) (68719476736) := rfl
  have hBridge5 : q11EdgeS001G014082E2LogUp = N3.frac (750719562385) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G014082E2LogY = N3.frac (-21799504087) (115639449385) := rfl
  have hBridge7 : q11EdgeS001G014082E2LogH0 = N3.frac (299929298051452989692178573428524266442062107717592711910088034072886579090376573345159841179382454389640985034812) (296342121601289611875809878558688177364414756355359956678422390637675021168020319318681430109753651949880439453125) := rfl
  have hBridge8 : q11EdgeS001G014082E2LogP6 = N3.frac (11517530430011321302323315944541108388390538220852938363668737604496041815617467553745634755200961097425849231821091352042081) (5718369065289332072718097661803233147916535972368692542991144058017862213478558928382694904320398618605178555682657753103691650390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (46919972649 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46919972648 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G014082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (115639449385 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 115639449384 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-21799504087 : Int) * 1 < (0 : Int) * 115639449385 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21799504086 rfl
  have hBridge16 : q11EdgeS001G014082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G014082E2LogY) = N3.frac (21799504087) (115639449385) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-21799504087) (115639449385))
  have hInt18 : (115639449385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (296342121601289611875809878558688177364414756355359956678422390637675021168020319318681430109753651949880439453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (34268839771555845223239011357470418238330142917702754783770218763796118484438089296504198922116272429477105634941205517578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-21799504087 : Int) * (299929298051452989692178573428524266442062107717592711910088034072886579090376573345159841179382454389640985034812 : Int) * (34268839771555845223239011357470418238330142917702754783770218763796118484438089296504198922116272429477105634941205517578125 : Int) = (-6538309958683690585083015683388944348682409865897496565085377675301686236768112853006867219458218714603069743729090031276644 : Int) * 115639449385 * 296342121601289611875809878558688177364414756355359956678422390637675021168020319318681430109753651949880439453125 := rfl
  have hBridge22 : (q11EdgeS001G014082E2LogY * q11EdgeS001G014082E2LogH0) = N3.frac (-6538309958683690585083015683388944348682409865897496565085377675301686236768112853006867219458218714603069743729090031276644) (34268839771555845223239011357470418238330142917702754783770218763796118484438089296504198922116272429477105634941205517578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (34268839771555845223239011357470418238330142917702754783770218763796118484438089296504198922116272429477105634941205517578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (34268839771555845223239011357470418238330142917702754783770218763796118484438089296504198922116272429477105634941205517578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-6538309958683690585083015683388944348682409865897496565085377675301686236768112853006867219458218714603069743729090031276644 : Int) * (34268839771555845223239011357470418238330142917702754783770218763796118484438089296504198922116272429477105634941205517578125 : Int) = (-13076619917367381170166031366777888697364819731794993130170755350603372473536225706013734438916437429206139487458180062553288 : Int) * 1 * 34268839771555845223239011357470418238330142917702754783770218763796118484438089296504198922116272429477105634941205517578125 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G014082E2LogY * q11EdgeS001G014082E2LogH0)) = N3.frac (-13076619917367381170166031366777888697364819731794993130170755350603372473536225706013734438916437429206139487458180062553288) (34268839771555845223239011357470418238330142917702754783770218763796118484438089296504198922116272429477105634941205517578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (115639449385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5718369065289332072718097661803233147916535972368692542991144058017862213478558928382694904320398618605178555682657753103691650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (661269050090275476603541593935581827437848479781261179883851339800400080861457879981450487298056153879217464888752105362312177261993795166015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (21799504087 : Int) * (11517530430011321302323315944541108388390538220852938363668737604496041815617467553745634755200961097425849231821091352042081 : Int) * (661269050090275476603541593935581827437848479781261179883851339800400080861457879981450487298056153879217464888752105362312177261993795166015625 : Int) = (251076451681178666186267288528416157652229521297613338484755737723342053134875884366467857004412595949662805508529691381641700555485047 : Int) * 115639449385 * 5718369065289332072718097661803233147916535972368692542991144058017862213478558928382694904320398618605178555682657753103691650390625 := rfl
  have hBridge32 : ((-q11EdgeS001G014082E2LogY) * q11EdgeS001G014082E2LogP6) = N3.frac (251076451681178666186267288528416157652229521297613338484755737723342053134875884366467857004412595949662805508529691381641700555485047) (661269050090275476603541593935581827437848479781261179883851339800400080861457879981450487298056153879217464888752105362312177261993795166015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (115639449385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (115639449385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (13372482254065976878225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-21799504087 : Int) * (-21799504087 : Int) * (13372482254065976878225 : Int) = (475218378439129703569 : Int) * 115639449385 * 115639449385 := rfl
  have hBridge37 : (q11EdgeS001G014082E2LogY * q11EdgeS001G014082E2LogY) = N3.frac (475218378439129703569) (13372482254065976878225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G014082E2LogY ^ 2) = (q11EdgeS001G014082E2LogY * q11EdgeS001G014082E2LogY) := pow_two q11EdgeS001G014082E2LogY
  have hBridge39 : (q11EdgeS001G014082E2LogY ^ 2) = N3.frac (475218378439129703569) (13372482254065976878225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (13372482254065976878225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (13372482254065976878225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 13372482254065976878225 - (475218378439129703569 : Int) * 1) * (13372482254065976878225 : Int) = (12897263875626847174656 : Int) * 1 * 13372482254065976878225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G014082E2LogY ^ 2)) = N3.frac (12897263875626847174656) (13372482254065976878225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (661269050090275476603541593935581827437848479781261179883851339800400080861457879981450487298056153879217464888752105362312177261993795166015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (13372482254065976878225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (637769508290522049830174253568437726390743895364892842989936131205467801775128070203488025286131068840292562207541501225844705171865600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (12897263875626847174656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (251076451681178666186267288528416157652229521297613338484755737723342053134875884366467857004412595949662805508529691381641700555485047 : Int) * 13372482254065976878225 * (637769508290522049830174253568437726390743895364892842989936131205467801775128070203488025286131068840292562207541501225844705171865600000000000 : Int) = (251076451681178666186267288528416157652229521297613338484755737723342053134875884366467857004412595949662805508529691381641700555485047 : Int) * 661269050090275476603541593935581827437848479781261179883851339800400080861457879981450487298056153879217464888752105362312177261993795166015625 * (12897263875626847174656 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G014082E2LogY) * q11EdgeS001G014082E2LogP6) / ((1 : Rat) - (q11EdgeS001G014082E2LogY ^ 2))) = N3.frac (251076451681178666186267288528416157652229521297613338484755737723342053134875884366467857004412595949662805508529691381641700555485047) (637769508290522049830174253568437726390743895364892842989936131205467801775128070203488025286131068840292562207541501225844705171865600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (637769508290522049830174253568437726390743895364892842989936131205467801775128070203488025286131068840292562207541501225844705171865600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (318884754145261024915087126784218863195371947682446421494968065602733900887564035101744012643065534420146281103770750612922352585932800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (251076451681178666186267288528416157652229521297613338484755737723342053134875884366467857004412595949662805508529691381641700555485047 : Int) * (318884754145261024915087126784218863195371947682446421494968065602733900887564035101744012643065534420146281103770750612922352585932800000000000 : Int) = (251076451681178666186267288528416157652229521297613338484755737723342053134875884366467857004412595949662805508529691381641700555485047 : Int) * 1 * 637769508290522049830174253568437726390743895364892842989936131205467801775128070203488025286131068840292562207541501225844705171865600000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G014082E2LogY) * q11EdgeS001G014082E2LogP6) / ((1 : Rat) - (q11EdgeS001G014082E2LogY ^ 2)))) = N3.frac (251076451681178666186267288528416157652229521297613338484755737723342053134875884366467857004412595949662805508529691381641700555485047) (318884754145261024915087126784218863195371947682446421494968065602733900887564035101744012643065534420146281103770750612922352585932800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS001G014082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS001G014082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS001G014082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS001G014082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((750719562385 : Int) * 68719476736 - (46919972649 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge71 : (q11EdgeS001G014082E2LogUp - q11EdgeS001G014082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (750719562384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (46919972649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 68719476736 * (750719562384 : Int) = (1 : Int) * 1099511627776 * (46919972649 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G014082E2LogUp - q11EdgeS001G014082E2LogDown) / q11EdgeS001G014082E2LogDown) = N3.frac (1) (750719562384) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (34268839771555845223239011357470418238330142917702754783770218763796118484438089296504198922116272429477105634941205517578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (318884754145261024915087126784218863195371947682446421494968065602733900887564035101744012643065534420146281103770750612922352585932800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1339315967410096304643365932493719225420562180266274970278865875531482383727768947427324853100875244564614380635837152574273880860917760000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-13076619917367381170166031366777888697364819731794993130170755350603372473536225706013734438916437429206139487458180062553288 : Int) * 318884754145261024915087126784218863195371947682446421494968065602733900887564035101744012643065534420146281103770750612922352585932800000000000 - (251076451681178666186267288528416157652229521297613338484755737723342053134875884366467857004412595949662805508529691381641700555485047 : Int) * 34268839771555845223239011357470418238330142917702754783770218763796118484438089296504198922116272429477105634941205517578125) * (1339315967410096304643365932493719225420562180266274970278865875531482383727768947427324853100875244564614380635837152574273880860917760000000000 : Int) = (-511068539465323680450616165167030887473842076730281344859039375271896228372798065717747479932986183966304014977614928131994272603011014842864679 : Int) * 34268839771555845223239011357470418238330142917702754783770218763796118484438089296504198922116272429477105634941205517578125 * 318884754145261024915087126784218863195371947682446421494968065602733900887564035101744012643065534420146281103770750612922352585932800000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G014082E2LogY * q11EdgeS001G014082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G014082E2LogY) * q11EdgeS001G014082E2LogP6) / ((1 : Rat) - (q11EdgeS001G014082E2LogY ^ 2))))) = N3.frac (-511068539465323680450616165167030887473842076730281344859039375271896228372798065717747479932986183966304014977614928131994272603011014842864679) (1339315967410096304643365932493719225420562180266274970278865875531482383727768947427324853100875244564614380635837152574273880860917760000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G014082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1339315967410096304643365932493719225420562180266274970278865875531482383727768947427324853100875244564614380635837152574273880860917760000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (65396287471196108625164352172544884053738387708314207533147747828685663267957468136099846342816174051006561554484235965540716838912000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-511068539465323680450616165167030887473842076730281344859039375271896228372798065717747479932986183966304014977614928131994272603011014842864679 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 1339315967410096304643365932493719225420562180266274970278865875531482383727768947427324853100875244564614380635837152574273880860917760000000000) * (65396287471196108625164352172544884053738387708314207533147747828685663267957468136099846342816174051006561554484235965540716838912000000000000000000000 : Int) = (-115613023088074774521210201542999533179703490200302031092930411593935003526130600099253321131180138010009353398274806188581160092340672697528457309243307 : Int) * 1339315967410096304643365932493719225420562180266274970278865875531482383727768947427324853100875244564614380635837152574273880860917760000000000 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G014082E2LogY * q11EdgeS001G014082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G014082E2LogY) * q11EdgeS001G014082E2LogP6) / ((1 : Rat) - (q11EdgeS001G014082E2LogY ^ 2))))) + ((q11EdgeS001G014082E2LogK : Rat) * L2.hi)) = N3.frac (-115613023088074774521210201542999533179703490200302031092930411593935003526130600099253321131180138010009353398274806188581160092340672697528457309243307) (65396287471196108625164352172544884053738387708314207533147747828685663267957468136099846342816174051006561554484235965540716838912000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (34268839771555845223239011357470418238330142917702754783770218763796118484438089296504198922116272429477105634941205517578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (318884754145261024915087126784218863195371947682446421494968065602733900887564035101744012643065534420146281103770750612922352585932800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (6696579837050481523216829662468596127102810901331374851394329377657411918638844737136624265504376222823071903179185762871369404304588800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-13076619917367381170166031366777888697364819731794993130170755350603372473536225706013734438916437429206139487458180062553288 : Int) * 318884754145261024915087126784218863195371947682446421494968065602733900887564035101744012643065534420146281103770750612922352585932800000000000 + (251076451681178666186267288528416157652229521297613338484755737723342053134875884366467857004412595949662805508529691381641700555485047 : Int) * 34268839771555845223239011357470418238330142917702754783770218763796118484438089296504198922116272429477105634941205517578125) * (6696579837050481523216829662468596127102810901331374851394329377657411918638844737136624265504376222823071903179185762871369404304588800000000000 : Int) = (-2555342686781407431643576846011928319175731762257766829795436659999740157483624096923950256273280925646191045002236809301724324986103650883951421 : Int) * 34268839771555845223239011357470418238330142917702754783770218763796118484438089296504198922116272429477105634941205517578125 * 318884754145261024915087126784218863195371947682446421494968065602733900887564035101744012643065534420146281103770750612922352585932800000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G014082E2LogY * q11EdgeS001G014082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G014082E2LogY) * q11EdgeS001G014082E2LogP6) / ((1 : Rat) - (q11EdgeS001G014082E2LogY ^ 2))))) = N3.frac (-2555342686781407431643576846011928319175731762257766829795436659999740157483624096923950256273280925646191045002236809301724324986103650883951421) (6696579837050481523216829662468596127102810901331374851394329377657411918638844737136624265504376222823071903179185762871369404304588800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (6696579837050481523216829662468596127102810901331374851394329377657411918638844737136624265504376222823071903179185762871369404304588800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (750719562384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (6696579837050481523216829662468596127102810901331374851394329377657411918638844737136624265504376222823071903179185762871369404304588800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2555342686781407431643576846011928319175731762257766829795436659999740157483624096923950256273280925646191045002236809301724324986103650883951421 : Int) * 750719562384 + (1 : Int) * 6696579837050481523216829662468596127102810901331374851394329377657411918638844737136624265504376222823071903179185762871369404304588800000000000) * (6696579837050481523216829662468596127102810901331374851394329377657411918638844737136624265504376222823071903179185762871369404304588800000000000 : Int) = (-2555342686772487216728989181389416235965325216098914108735888820530321936806698649790471306063268005555453600081386467781554034526660450883951421 : Int) * 6696579837050481523216829662468596127102810901331374851394329377657411918638844737136624265504376222823071903179185762871369404304588800000000000 * 750719562384 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G014082E2LogY * q11EdgeS001G014082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G014082E2LogY) * q11EdgeS001G014082E2LogP6) / ((1 : Rat) - (q11EdgeS001G014082E2LogY ^ 2))))) + ((q11EdgeS001G014082E2LogUp - q11EdgeS001G014082E2LogDown) / q11EdgeS001G014082E2LogDown)) = N3.frac (-2555342686772487216728989181389416235965325216098914108735888820530321936806698649790471306063268005555453600081386467781554034526660450883951421) (6696579837050481523216829662468596127102810901331374851394329377657411918638844737136624265504376222823071903179185762871369404304588800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G014082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (6696579837050481523216829662468596127102810901331374851394329377657411918638844737136624265504376222823071903179185762871369404304588800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (65396287471196108625164352172544884053738387708314207533147747828685663267957468136099846342816174051006561554484235965540716838912000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2555342686772487216728989181389416235965325216098914108735888820530321936806698649790471306063268005555453600081386467781554034526660450883951421 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 6696579837050481523216829662468596127102810901331374851394329377657411918638844737136624265504376222823071903179185762871369404304588800000000000) * (65396287471196108625164352172544884053738387708314207533147747828685663267957468136099846342816174051006561554484235965540716838912000000000000000000000 : Int) = (-115613022985007087162445701502766728839368345406577130626001567085811742249176690552831632484315483676509942037555109652213352745712225482136712066971733 : Int) * 6696579837050481523216829662468596127102810901331374851394329377657411918638844737136624265504376222823071903179185762871369404304588800000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G014082E2LogY * q11EdgeS001G014082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G014082E2LogY) * q11EdgeS001G014082E2LogP6) / ((1 : Rat) - (q11EdgeS001G014082E2LogY ^ 2))))) + ((q11EdgeS001G014082E2LogUp - q11EdgeS001G014082E2LogDown) / q11EdgeS001G014082E2LogDown)) + ((q11EdgeS001G014082E2LogK : Rat) * L2.lo)) = N3.frac (-115613022985007087162445701502766728839368345406577130626001567085811742249176690552831632484315483676509942037555109652213352745712225482136712066971733) (65396287471196108625164352172544884053738387708314207533147747828685663267957468136099846342816174051006561554484235965540716838912000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (65396287471196108625164352172544884053738387708314207533147747828685663267957468136099846342816174051006561554484235965540716838912000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1943808557385 : Int) * 65396287471196108625164352172544884053738387708314207533147747828685663267957468136099846342816174051006561554484235965540716838912000000000000000000000 ≤ (-115613023088074774521210201542999533179703490200302031092930411593935003526130600099253321131180138010009353398274806188581160092340672697528457309243307 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47092099286475369042118092635400592331505421480542097398106781360134967275620880831744269066422286468836407323843613108368645374765011831766509596704768 rfl
  have hInt115 : (-115613023088074774521210201542999533179703490200302031092930411593935003526130600099253321131180138010009353398274806188581160092340672697528457309243307 : Int) * 1099511627776 < ((-1943808557385 : Int)+1) * 65396287471196108625164352172544884053738387708314207533147747828685663267957468136099846342816174051006561554484235965540716838912000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18304188184720739583046259537144291722232966227772110135040966468550695992336587304355577276393887582170154230640622857172071464146988168233490403295231 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G014082E2LogY * q11EdgeS001G014082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G014082E2LogY) * q11EdgeS001G014082E2LogP6) / ((1 : Rat) - (q11EdgeS001G014082E2LogY ^ 2))))) + ((q11EdgeS001G014082E2LogK : Rat) * L2.hi))) = N3.frac (-1943808557385) 1099511627776 := root129_rdn_cert (-1943808557385 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (65396287471196108625164352172544884053738387708314207533147747828685663267957468136099846342816174051006561554484235965540716838912000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1943808555651 : Int)-1) * 65396287471196108625164352172544884053738387708314207533147747828685663267957468136099846342816174051006561554484235965540716838912000000000000000000000 < (-115613022985007087162445701502766728839368345406577130626001567085811742249176690552831632484315483676509942037555109652213352745712225482136712066971733 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39446610646632661111483967850329472731996585708536723146464855721221964218505321195525481951502807637205878969179723161721826802941304675288322190344191 rfl
  have hInt119 : (-115613022985007087162445701502766728839368345406577130626001567085811742249176690552831632484315483676509942037555109652213352745712225482136712066971733 : Int) * 1099511627776 ≤ (-1943808555651 : Int) * 65396287471196108625164352172544884053738387708314207533147747828685663267957468136099846342816174051006561554484235965540716838912000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25949676824563447513680384322215411321741801999777484386682892107463699049452146940574364391313366413800682585304512803818890035970695324711677809655808 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G014082E2LogY * q11EdgeS001G014082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G014082E2LogY) * q11EdgeS001G014082E2LogP6) / ((1 : Rat) - (q11EdgeS001G014082E2LogY ^ 2))))) + ((q11EdgeS001G014082E2LogUp - q11EdgeS001G014082E2LogDown) / q11EdgeS001G014082E2LogDown)) + ((q11EdgeS001G014082E2LogK : Rat) * L2.lo))) = N3.frac (-1943808555651) 1099511627776 := root129_rup_cert (-1943808555651 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G014082E2LogPositive.lo = N3.frac (-1943808557385) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G014082E2LogPositive.hi = N3.frac (-1943808555651) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1943808557385 : Int) * 1099511627776 = (-1943808557385 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G014082E2LogY * q11EdgeS001G014082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G014082E2LogY) * q11EdgeS001G014082E2LogP6) / ((1 : Rat) - (q11EdgeS001G014082E2LogY ^ 2))))) + ((q11EdgeS001G014082E2LogK : Rat) * L2.hi))) = q11EdgeS001G014082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1943808555651 : Int) * 1099511627776 = (-1943808555651 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G014082E2LogY * q11EdgeS001G014082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G014082E2LogY) * q11EdgeS001G014082E2LogP6) / ((1 : Rat) - (q11EdgeS001G014082E2LogY ^ 2))))) + ((q11EdgeS001G014082E2LogUp - q11EdgeS001G014082E2LogDown) / q11EdgeS001G014082E2LogDown)) + ((q11EdgeS001G014082E2LogK : Rat) * L2.lo))) = q11EdgeS001G014082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G014082E2LogValue : QI := ⟨((-1943808557385 : Rat) / 1099511627776), ((-1943808555651 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G014082E2LogValue_exact : logI q11EdgeS001G014082E2LogArgument = q11EdgeS001G014082E2LogValue := by
  refine q11LogI082_exact q11EdgeS001G014082E2LogArgument q11EdgeS001G014082E2LogK q11EdgeS001G014082E2LogPositive q11EdgeS001G014082E2LogValue q11EdgeS001G014082E2LogK_exact q11EdgeS001G014082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082E2LogArgument = N3.frac (26764312221589386386978660495846717521) (156797152873339593881901886338025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (156797152873339593881901886338025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156797152873339593881901886338024999999 rfl
  have hInt7 : (0 : Int) * 156797152873339593881901886338025000000 < (26764312221589386386978660495846717521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26764312221589386386978660495846717520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G014082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G014082E2LogPositive.lo = N3.frac (-1943808557385) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G014082E2LogPositive.hi = N3.frac (-1943808555651) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G014082E2LogValue.lo = N3.frac (-1943808557385) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G014082E2LogValue.hi = N3.frac (-1943808555651) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-1943808557385 : Int) * 1099511627776 = (-1943808557385 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G014082E2LogPositive.lo = q11EdgeS001G014082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-1943808555651 : Int) * 1099511627776 = (-1943808555651 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G014082E2LogPositive.hi = q11EdgeS001G014082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G014082E2AtanMagnitude : Rat := ((5032981601700477961 : Rat) / 1197250357500000000)
def q11EdgeS001G014082E2AtanReduced : Rat := ((1197250357500000000 : Rat) / 5032981601700477961)
def q11EdgeS001G014082E2AtanRatio : Rat := ((-243980171700477961 : Rat) / 21329176764301911844)
def q11EdgeS001G014082E2AtanDown : Rat := ((-12577092811 : Rat) / 1099511627776)
def q11EdgeS001G014082E2AtanUp : Rat := ((-6288546405 : Rat) / 549755813888)
def q11EdgeS001G014082E2AtanIndex : Nat := 1
theorem q11EdgeS001G014082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G014082E2AtanArgument = q11EdgeS001G014082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS001G014082E2AtanArgument = N3.frac (5032981601700477961) (1197250357500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1197250357500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1197250357499999999 rfl
  have hInt5 : (0 : Int) * 1197250357500000000 ≤ (5032981601700477961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5032981601700477961 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G014082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G014082E2AtanMagnitude = N3.frac (5032981601700477961) (1197250357500000000) := rfl
  have hInt8 : (1197250357500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1197250357500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5032981601700477961 : Int) * 1197250357500000000 = (5032981601700477961 : Int) * 1197250357500000000 := rfl
  have hBridge11 : q11EdgeS001G014082E2AtanArgument = q11EdgeS001G014082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G014082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS001G014082E2AtanMagnitude = q11EdgeS001G014082E2AtanReduced := by
  have hBridge1 : q11EdgeS001G014082E2AtanMagnitude = N3.frac (5032981601700477961) (1197250357500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1197250357500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1197250357499999999 rfl
  have hInt5 : (1 : Int) * 1197250357500000000 < (5032981601700477961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3835731244200477960 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G014082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1197250357500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5032981601700477961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5032981601700477961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1197250357500000000 * (5032981601700477961 : Int) = (1197250357500000000 : Int) * 1 * (5032981601700477961 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G014082E2AtanMagnitude) = N3.frac (1197250357500000000) (5032981601700477961) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G014082E2AtanReduced = N3.frac (1197250357500000000) (5032981601700477961) := rfl
  have hInt14 : (5032981601700477961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5032981601700477961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1197250357500000000 : Int) * 5032981601700477961 = (1197250357500000000 : Int) * 5032981601700477961 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G014082E2AtanMagnitude) = q11EdgeS001G014082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G014082E2AtanIndex_exact : atIdx q11EdgeS001G014082E2AtanReduced = q11EdgeS001G014082E2AtanIndex := by
  have hBridge1 : q11EdgeS001G014082E2AtanReduced = N3.frac (1197250357500000000) (5032981601700477961) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (5032981601700477961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5032981601700477960 rfl
  have hInt12 : (1 : Int) * 5032981601700477961 ≤ (1197250357500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4545021258299522039 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS001G014082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (5032981601700477961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5032981601700477960 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1197250357500000000 : Int) * 8 < (3 : Int) * 5032981601700477961 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5520941945101433882 rfl
  have hBridge25 : q11EdgeS001G014082E2AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS001G014082E2AtanIndex]
theorem q11EdgeS001G014082E2AtanRatio_exact : (q11EdgeS001G014082E2AtanReduced - (q11EdgeS001G014082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS001G014082E2AtanReduced * ((q11EdgeS001G014082E2AtanIndex : Rat) / 4)) = q11EdgeS001G014082E2AtanRatio := by
  have hBridge1 : q11EdgeS001G014082E2AtanReduced = N3.frac (1197250357500000000) (5032981601700477961) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS001G014082E2AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS001G014082E2AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS001G014082E2AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G014082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5032981601700477961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20131926406801911844 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1197250357500000000 : Int) * 4 - (1 : Int) * 5032981601700477961) * (20131926406801911844 : Int) = (-243980171700477961 : Int) * 5032981601700477961 * 4 := rfl
  have hBridge16 : (q11EdgeS001G014082E2AtanReduced - ((q11EdgeS001G014082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (-243980171700477961) (20131926406801911844) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5032981601700477961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5032981601700477961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1197250357500000000 : Int) * (1 : Int) * (5032981601700477961 : Int) = (299312589375000000 : Int) * 5032981601700477961 * 4 := rfl
  have hBridge22 : (q11EdgeS001G014082E2AtanReduced * ((q11EdgeS001G014082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (299312589375000000) (5032981601700477961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5032981601700477961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5032981601700477961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 5032981601700477961 + (299312589375000000 : Int) * 1) * (5032981601700477961 : Int) = (5332294191075477961 : Int) * 1 * 5032981601700477961 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G014082E2AtanReduced * ((q11EdgeS001G014082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (5332294191075477961) (5032981601700477961) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (20131926406801911844 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5032981601700477961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21329176764301911844 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5332294191075477961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-243980171700477961 : Int) * 5032981601700477961 * (21329176764301911844 : Int) = (-243980171700477961 : Int) * 20131926406801911844 * (5332294191075477961 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G014082E2AtanReduced - ((q11EdgeS001G014082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G014082E2AtanReduced * ((q11EdgeS001G014082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-243980171700477961) (21329176764301911844) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G014082E2AtanRatio = N3.frac (-243980171700477961) (21329176764301911844) := rfl
  have hInt35 : (21329176764301911844 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (21329176764301911844 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-243980171700477961 : Int) * 21329176764301911844 = (-243980171700477961 : Int) * 21329176764301911844 := rfl
  have hBridge38 : ((q11EdgeS001G014082E2AtanReduced - ((q11EdgeS001G014082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G014082E2AtanReduced * ((q11EdgeS001G014082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G014082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G014082E2AtanDown_exact : rdn q11EdgeS001G014082E2AtanRatio = q11EdgeS001G014082E2AtanDown := by
  have hBridge1 : q11EdgeS001G014082E2AtanRatio = N3.frac (-243980171700477961) (21329176764301911844) := rfl
  have hInt2 : 0 < (21329176764301911844 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-12577092811 : Int) * 21329176764301911844 ≤ (-243980171700477961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15389324070404708748 rfl
  have hInt4 : (-243980171700477961 : Int) * 1099511627776 < ((-12577092811 : Int)+1) * 21329176764301911844 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5939852693897203095 rfl
  have hBridge5 : (rdn q11EdgeS001G014082E2AtanRatio) = N3.frac (-12577092811) 1099511627776 := root129_rdn_cert (-12577092811 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G014082E2AtanDown = N3.frac (-12577092811) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-12577092811 : Int) * 1099511627776 = (-12577092811 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G014082E2AtanRatio) = q11EdgeS001G014082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G014082E2AtanUp_exact : rup q11EdgeS001G014082E2AtanRatio = q11EdgeS001G014082E2AtanUp := by
  have hBridge1 : q11EdgeS001G014082E2AtanRatio = N3.frac (-243980171700477961) (21329176764301911844) := rfl
  have hInt2 : 0 < (21329176764301911844 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-12577092810 : Int)-1) * 21329176764301911844 < (-243980171700477961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15389324070404708747 rfl
  have hInt4 : (-243980171700477961 : Int) * 1099511627776 ≤ (-12577092810 : Int) * 21329176764301911844 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5939852693897203096 rfl
  have hBridge5 : (rup q11EdgeS001G014082E2AtanRatio) = N3.frac (-12577092810) 1099511627776 := root129_rup_cert (-12577092810 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G014082E2AtanUp = N3.frac (-6288546405) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-12577092810 : Int) * 549755813888 = (-6288546405 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G014082E2AtanRatio) = q11EdgeS001G014082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G014082E2AtanH0 : Rat := ((8947105609808424941019608330021734196436507003515300539104682048826900101047297527812466554356875466377372037622335972923773 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G014082E2AtanH1 : Rat := ((2466871361043749333442874047117684600156123619252582745942591753985199821643090458275789070083585627 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G014082E2AtanH2 : Rat := ((1224310590912434383405722065370801134521510147906507428423176788004208487693 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G014082E2AtanH3 : Rat := ((144673938821111137975628930466744731148520566745615 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G014082E2AtanH4 : Rat := ((13296760366388732350832447 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G014082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G014082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G014082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G014082E2AtanP1 : Rat := ((158183263576507881721 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G014082E2AtanP2 : Rat := ((25021944875714965084053008932434525921841 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G014082E2AtanP3 : Rat := ((3958052901472071071764639353887516741089012497908419718568361 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G014082E2AtanP4 : Rat := ((626097725363318399466959437241933540453792533277086304133563026544375770840829281 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G014082E2AtanP5 : Rat := ((99038181515797838335164210063533648551100747640083389160836814897886160423086399548206910848301472601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G014082E2AtanP6 : Rat := ((15666182770851480351375271064543517808528393057649512934403863587987168586798192477572620305635842540698654203007430226321 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G014082E2AtanH6_exact : hsum (-q11EdgeS001G014082E2AtanDown ^ 2) 6 0 = q11EdgeS001G014082E2AtanH6 := by
  have hBridge1 : q11EdgeS001G014082E2AtanDown = N3.frac (-12577092811) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12577092811 : Int) * (-12577092811 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (158183263576507881721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G014082E2AtanDown * q11EdgeS001G014082E2AtanDown) = N3.frac (158183263576507881721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082E2AtanDown ^ 2) = (q11EdgeS001G014082E2AtanDown * q11EdgeS001G014082E2AtanDown) := pow_two q11EdgeS001G014082E2AtanDown
  have hBridge8 : (q11EdgeS001G014082E2AtanDown ^ 2) = N3.frac (158183263576507881721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082E2AtanDown ^ 2)) = N3.frac (-158183263576507881721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (158183263576507881721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G014082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G014082E2AtanH5_exact : hsum (-q11EdgeS001G014082E2AtanDown ^ 2) 5 1 = q11EdgeS001G014082E2AtanH5 := by
  have hBridge1 : q11EdgeS001G014082E2AtanDown = N3.frac (-12577092811) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12577092811 : Int) * (-12577092811 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (158183263576507881721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G014082E2AtanDown * q11EdgeS001G014082E2AtanDown) = N3.frac (158183263576507881721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082E2AtanDown ^ 2) = (q11EdgeS001G014082E2AtanDown * q11EdgeS001G014082E2AtanDown) := pow_two q11EdgeS001G014082E2AtanDown
  have hBridge8 : (q11EdgeS001G014082E2AtanDown ^ 2) = N3.frac (158183263576507881721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082E2AtanDown ^ 2)) = N3.frac (-158183263576507881721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (158183263576507881721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G014082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-158183263576507881721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G014082E2AtanDown ^ 2)) * q11EdgeS001G014082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G014082E2AtanDown ^ 2)) * q11EdgeS001G014082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G014082E2AtanDown ^ 2)) * q11EdgeS001G014082E2AtanH6)) = q11EdgeS001G014082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G014082E2AtanDown ^ 2) 5 0 q11EdgeS001G014082E2AtanH6 q11EdgeS001G014082E2AtanH5 q11EdgeS001G014082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b8c2575a6a5f05ee : q11EdgeS001G014082E2AtanH4 = N3.frac (13296760366388732350832447) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G014082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082E2AtanH4_exact : hsum (-q11EdgeS001G014082E2AtanDown ^ 2) 4 2 = q11EdgeS001G014082E2AtanH4 := by
  have hBridge1 : q11EdgeS001G014082E2AtanDown = N3.frac (-12577092811) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12577092811 : Int) * (-12577092811 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (158183263576507881721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G014082E2AtanDown * q11EdgeS001G014082E2AtanDown) = N3.frac (158183263576507881721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082E2AtanDown ^ 2) = (q11EdgeS001G014082E2AtanDown * q11EdgeS001G014082E2AtanDown) := pow_two q11EdgeS001G014082E2AtanDown
  have hBridge8 : (q11EdgeS001G014082E2AtanDown ^ 2) = N3.frac (158183263576507881721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082E2AtanDown ^ 2)) = N3.frac (-158183263576507881721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (158183263576507881721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082E2AtanH4 = N3.frac (13296760366388732350832447) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b8c2575a6a5f05ee
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G014082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-158183263576507881721 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-158183263576507881721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G014082E2AtanDown ^ 2)) * q11EdgeS001G014082E2AtanH5) = N3.frac (-158183263576507881721) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-158183263576507881721 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13296760366388732350832447 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G014082E2AtanDown ^ 2)) * q11EdgeS001G014082E2AtanH5)) = N3.frac (13296760366388732350832447) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13296760366388732350832447 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13296760366388732350832447 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G014082E2AtanDown ^ 2)) * q11EdgeS001G014082E2AtanH5)) = q11EdgeS001G014082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G014082E2AtanDown ^ 2) 4 1 q11EdgeS001G014082E2AtanH5 q11EdgeS001G014082E2AtanH4 q11EdgeS001G014082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d68f50de239eff80 : q11EdgeS001G014082E2AtanH3 = N3.frac (144673938821111137975628930466744731148520566745615) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G014082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082E2AtanH3_exact : hsum (-q11EdgeS001G014082E2AtanDown ^ 2) 3 3 = q11EdgeS001G014082E2AtanH3 := by
  have hBridge1 : q11EdgeS001G014082E2AtanDown = N3.frac (-12577092811) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12577092811 : Int) * (-12577092811 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (158183263576507881721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G014082E2AtanDown * q11EdgeS001G014082E2AtanDown) = N3.frac (158183263576507881721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082E2AtanDown ^ 2) = (q11EdgeS001G014082E2AtanDown * q11EdgeS001G014082E2AtanDown) := pow_two q11EdgeS001G014082E2AtanDown
  have hBridge8 : (q11EdgeS001G014082E2AtanDown ^ 2) = N3.frac (158183263576507881721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082E2AtanDown ^ 2)) = N3.frac (-158183263576507881721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (158183263576507881721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082E2AtanH3 = N3.frac (144673938821111137975628930466744731148520566745615) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d68f50de239eff80
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G014082E2AtanH4 = N3.frac (13296760366388732350832447) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b8c2575a6a5f05ee
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-158183263576507881721 : Int) * (13296760366388732350832447 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-2103324949750132362266853166755399630965001287 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G014082E2AtanDown ^ 2)) * q11EdgeS001G014082E2AtanH4) = N3.frac (-2103324949750132362266853166755399630965001287) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-2103324949750132362266853166755399630965001287 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144673938821111137975628930466744731148520566745615 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G014082E2AtanDown ^ 2)) * q11EdgeS001G014082E2AtanH4)) = N3.frac (144673938821111137975628930466744731148520566745615) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144673938821111137975628930466744731148520566745615 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144673938821111137975628930466744731148520566745615 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G014082E2AtanDown ^ 2)) * q11EdgeS001G014082E2AtanH4)) = q11EdgeS001G014082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G014082E2AtanDown ^ 2) 3 2 q11EdgeS001G014082E2AtanH4 q11EdgeS001G014082E2AtanH3 q11EdgeS001G014082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_102f58ce81ec8163 : q11EdgeS001G014082E2AtanH2 = N3.frac (1224310590912434383405722065370801134521510147906507428423176788004208487693) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G014082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082E2AtanH2_exact : hsum (-q11EdgeS001G014082E2AtanDown ^ 2) 2 4 = q11EdgeS001G014082E2AtanH2 := by
  have hBridge1 : q11EdgeS001G014082E2AtanDown = N3.frac (-12577092811) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12577092811 : Int) * (-12577092811 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (158183263576507881721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G014082E2AtanDown * q11EdgeS001G014082E2AtanDown) = N3.frac (158183263576507881721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082E2AtanDown ^ 2) = (q11EdgeS001G014082E2AtanDown * q11EdgeS001G014082E2AtanDown) := pow_two q11EdgeS001G014082E2AtanDown
  have hBridge8 : (q11EdgeS001G014082E2AtanDown ^ 2) = N3.frac (158183263576507881721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082E2AtanDown ^ 2)) = N3.frac (-158183263576507881721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (158183263576507881721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082E2AtanH2 = N3.frac (1224310590912434383405722065370801134521510147906507428423176788004208487693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_102f58ce81ec8163
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G014082E2AtanH3 = N3.frac (144673938821111137975628930466744731148520566745615) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d68f50de239eff80
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-158183263576507881721 : Int) * (144673938821111137975628930466744731148520566745615 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-22884995797191399100620528808279389387238525659301911019261898315403415 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G014082E2AtanDown ^ 2)) * q11EdgeS001G014082E2AtanH3) = N3.frac (-22884995797191399100620528808279389387238525659301911019261898315403415) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-22884995797191399100620528808279389387238525659301911019261898315403415 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224310590912434383405722065370801134521510147906507428423176788004208487693 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G014082E2AtanDown ^ 2)) * q11EdgeS001G014082E2AtanH3)) = N3.frac (1224310590912434383405722065370801134521510147906507428423176788004208487693) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224310590912434383405722065370801134521510147906507428423176788004208487693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224310590912434383405722065370801134521510147906507428423176788004208487693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G014082E2AtanDown ^ 2)) * q11EdgeS001G014082E2AtanH3)) = q11EdgeS001G014082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G014082E2AtanDown ^ 2) 2 3 q11EdgeS001G014082E2AtanH3 q11EdgeS001G014082E2AtanH2 q11EdgeS001G014082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4a171f3b92df4a7d : q11EdgeS001G014082E2AtanH1 = N3.frac (2466871361043749333442874047117684600156123619252582745942591753985199821643090458275789070083585627) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G014082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082E2AtanH1_exact : hsum (-q11EdgeS001G014082E2AtanDown ^ 2) 1 5 = q11EdgeS001G014082E2AtanH1 := by
  have hBridge1 : q11EdgeS001G014082E2AtanDown = N3.frac (-12577092811) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12577092811 : Int) * (-12577092811 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (158183263576507881721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G014082E2AtanDown * q11EdgeS001G014082E2AtanDown) = N3.frac (158183263576507881721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082E2AtanDown ^ 2) = (q11EdgeS001G014082E2AtanDown * q11EdgeS001G014082E2AtanDown) := pow_two q11EdgeS001G014082E2AtanDown
  have hBridge8 : (q11EdgeS001G014082E2AtanDown ^ 2) = N3.frac (158183263576507881721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082E2AtanDown ^ 2)) = N3.frac (-158183263576507881721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (158183263576507881721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082E2AtanH1 = N3.frac (2466871361043749333442874047117684600156123619252582745942591753985199821643090458275789070083585627) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4a171f3b92df4a7d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G014082E2AtanH2 = N3.frac (1224310590912434383405722065370801134521510147906507428423176788004208487693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_102f58ce81ec8163
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-158183263576507881721 : Int) * (1224310590912434383405722065370801134521510147906507428423176788004208487693 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-193665444901811723376023508148092210000104069351203346241303049463961633549377000732140328159653 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G014082E2AtanDown ^ 2)) * q11EdgeS001G014082E2AtanH2) = N3.frac (-193665444901811723376023508148092210000104069351203346241303049463961633549377000732140328159653) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-193665444901811723376023508148092210000104069351203346241303049463961633549377000732140328159653 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466871361043749333442874047117684600156123619252582745942591753985199821643090458275789070083585627 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G014082E2AtanDown ^ 2)) * q11EdgeS001G014082E2AtanH2)) = N3.frac (2466871361043749333442874047117684600156123619252582745942591753985199821643090458275789070083585627) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466871361043749333442874047117684600156123619252582745942591753985199821643090458275789070083585627 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466871361043749333442874047117684600156123619252582745942591753985199821643090458275789070083585627 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G014082E2AtanDown ^ 2)) * q11EdgeS001G014082E2AtanH2)) = q11EdgeS001G014082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G014082E2AtanDown ^ 2) 1 4 q11EdgeS001G014082E2AtanH2 q11EdgeS001G014082E2AtanH1 q11EdgeS001G014082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8a4e434509439983 : q11EdgeS001G014082E2AtanH0 = N3.frac (8947105609808424941019608330021734196436507003515300539104682048826900101047297527812466554356875466377372037622335972923773) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G014082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082E2AtanH0_exact : hsum (-q11EdgeS001G014082E2AtanDown ^ 2) 0 6 = q11EdgeS001G014082E2AtanH0 := by
  have hBridge1 : q11EdgeS001G014082E2AtanDown = N3.frac (-12577092811) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12577092811 : Int) * (-12577092811 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (158183263576507881721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G014082E2AtanDown * q11EdgeS001G014082E2AtanDown) = N3.frac (158183263576507881721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082E2AtanDown ^ 2) = (q11EdgeS001G014082E2AtanDown * q11EdgeS001G014082E2AtanDown) := pow_two q11EdgeS001G014082E2AtanDown
  have hBridge8 : (q11EdgeS001G014082E2AtanDown ^ 2) = N3.frac (158183263576507881721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082E2AtanDown ^ 2)) = N3.frac (-158183263576507881721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (158183263576507881721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082E2AtanH0 = N3.frac (8947105609808424941019608330021734196436507003515300539104682048826900101047297527812466554356875466377372037622335972923773) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8a4e434509439983
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G014082E2AtanH1 = N3.frac (2466871361043749333442874047117684600156123619252582745942591753985199821643090458275789070083585627) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4a171f3b92df4a7d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-158183263576507881721 : Int) * (2466871361043749333442874047117684600156123619252582745942591753985199821643090458275789070083585627 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-390217762713322138151600968701948115923568637958932853552621586443909241057211579254594758802119548032453263234091624067 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G014082E2AtanDown ^ 2)) * q11EdgeS001G014082E2AtanH1) = N3.frac (-390217762713322138151600968701948115923568637958932853552621586443909241057211579254594758802119548032453263234091624067) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-390217762713322138151600968701948115923568637958932853552621586443909241057211579254594758802119548032453263234091624067 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947105609808424941019608330021734196436507003515300539104682048826900101047297527812466554356875466377372037622335972923773 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G014082E2AtanDown ^ 2)) * q11EdgeS001G014082E2AtanH1)) = N3.frac (8947105609808424941019608330021734196436507003515300539104682048826900101047297527812466554356875466377372037622335972923773) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947105609808424941019608330021734196436507003515300539104682048826900101047297527812466554356875466377372037622335972923773 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947105609808424941019608330021734196436507003515300539104682048826900101047297527812466554356875466377372037622335972923773 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G014082E2AtanDown ^ 2)) * q11EdgeS001G014082E2AtanH1)) = q11EdgeS001G014082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G014082E2AtanDown ^ 2) 0 5 q11EdgeS001G014082E2AtanH1 q11EdgeS001G014082E2AtanH0 q11EdgeS001G014082E2AtanH1_exact hBridge33
theorem q11EdgeS001G014082E2AtanP0_exact : (q11EdgeS001G014082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G014082E2AtanP0 := by
  have hBridge1 : q11EdgeS001G014082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G014082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_52897376a8eed277 : q11EdgeS001G014082E2AtanP1 = N3.frac (158183263576507881721) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G014082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082E2AtanP1_exact : (q11EdgeS001G014082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G014082E2AtanP1 := by
  have hBridge1 : q11EdgeS001G014082E2AtanP1 = N3.frac (158183263576507881721) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_52897376a8eed277
  have hBridge2 : q11EdgeS001G014082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G014082E2AtanDown = N3.frac (-12577092811) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12577092811 : Int) * (-12577092811 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (158183263576507881721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G014082E2AtanDown * q11EdgeS001G014082E2AtanDown) = N3.frac (158183263576507881721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082E2AtanDown ^ 2) = (q11EdgeS001G014082E2AtanDown * q11EdgeS001G014082E2AtanDown) := pow_two q11EdgeS001G014082E2AtanDown
  have hBridge10 : (q11EdgeS001G014082E2AtanDown ^ 2) = N3.frac (158183263576507881721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (158183263576507881721 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (158183263576507881721 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082E2AtanP0 * (q11EdgeS001G014082E2AtanDown ^ 2)) = N3.frac (158183263576507881721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (158183263576507881721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (158183263576507881721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G014082E2AtanP0 * (q11EdgeS001G014082E2AtanDown ^ 2)) = q11EdgeS001G014082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082E2AtanDown ^ 2) 0 q11EdgeS001G014082E2AtanP0 q11EdgeS001G014082E2AtanP1 q11EdgeS001G014082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2a6356d2df4a13e2 : q11EdgeS001G014082E2AtanP2 = N3.frac (25021944875714965084053008932434525921841) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G014082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082E2AtanP2_exact : (q11EdgeS001G014082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G014082E2AtanP2 := by
  have hBridge1 : q11EdgeS001G014082E2AtanP2 = N3.frac (25021944875714965084053008932434525921841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2a6356d2df4a13e2
  have hBridge2 : q11EdgeS001G014082E2AtanP1 = N3.frac (158183263576507881721) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_52897376a8eed277
  have hBridge3 : q11EdgeS001G014082E2AtanDown = N3.frac (-12577092811) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12577092811 : Int) * (-12577092811 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (158183263576507881721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G014082E2AtanDown * q11EdgeS001G014082E2AtanDown) = N3.frac (158183263576507881721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082E2AtanDown ^ 2) = (q11EdgeS001G014082E2AtanDown * q11EdgeS001G014082E2AtanDown) := pow_two q11EdgeS001G014082E2AtanDown
  have hBridge10 : (q11EdgeS001G014082E2AtanDown ^ 2) = N3.frac (158183263576507881721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (158183263576507881721 : Int) * (158183263576507881721 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (25021944875714965084053008932434525921841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082E2AtanP1 * (q11EdgeS001G014082E2AtanDown ^ 2)) = N3.frac (25021944875714965084053008932434525921841) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25021944875714965084053008932434525921841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (25021944875714965084053008932434525921841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G014082E2AtanP1 * (q11EdgeS001G014082E2AtanDown ^ 2)) = q11EdgeS001G014082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082E2AtanDown ^ 2) 1 q11EdgeS001G014082E2AtanP1 q11EdgeS001G014082E2AtanP2 q11EdgeS001G014082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_35b7dca5905ef781 : q11EdgeS001G014082E2AtanP3 = N3.frac (3958052901472071071764639353887516741089012497908419718568361) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G014082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082E2AtanP3_exact : (q11EdgeS001G014082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G014082E2AtanP3 := by
  have hBridge1 : q11EdgeS001G014082E2AtanP3 = N3.frac (3958052901472071071764639353887516741089012497908419718568361) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_35b7dca5905ef781
  have hBridge2 : q11EdgeS001G014082E2AtanP2 = N3.frac (25021944875714965084053008932434525921841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2a6356d2df4a13e2
  have hBridge3 : q11EdgeS001G014082E2AtanDown = N3.frac (-12577092811) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12577092811 : Int) * (-12577092811 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (158183263576507881721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G014082E2AtanDown * q11EdgeS001G014082E2AtanDown) = N3.frac (158183263576507881721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082E2AtanDown ^ 2) = (q11EdgeS001G014082E2AtanDown * q11EdgeS001G014082E2AtanDown) := pow_two q11EdgeS001G014082E2AtanDown
  have hBridge10 : (q11EdgeS001G014082E2AtanDown ^ 2) = N3.frac (158183263576507881721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (25021944875714965084053008932434525921841 : Int) * (158183263576507881721 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3958052901472071071764639353887516741089012497908419718568361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082E2AtanP2 * (q11EdgeS001G014082E2AtanDown ^ 2)) = N3.frac (3958052901472071071764639353887516741089012497908419718568361) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3958052901472071071764639353887516741089012497908419718568361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3958052901472071071764639353887516741089012497908419718568361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G014082E2AtanP2 * (q11EdgeS001G014082E2AtanDown ^ 2)) = q11EdgeS001G014082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082E2AtanDown ^ 2) 2 q11EdgeS001G014082E2AtanP2 q11EdgeS001G014082E2AtanP3 q11EdgeS001G014082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_63bc20d81c460943 : q11EdgeS001G014082E2AtanP4 = N3.frac (626097725363318399466959437241933540453792533277086304133563026544375770840829281) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G014082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082E2AtanP4_exact : (q11EdgeS001G014082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G014082E2AtanP4 := by
  have hBridge1 : q11EdgeS001G014082E2AtanP4 = N3.frac (626097725363318399466959437241933540453792533277086304133563026544375770840829281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_63bc20d81c460943
  have hBridge2 : q11EdgeS001G014082E2AtanP3 = N3.frac (3958052901472071071764639353887516741089012497908419718568361) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_35b7dca5905ef781
  have hBridge3 : q11EdgeS001G014082E2AtanDown = N3.frac (-12577092811) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12577092811 : Int) * (-12577092811 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (158183263576507881721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G014082E2AtanDown * q11EdgeS001G014082E2AtanDown) = N3.frac (158183263576507881721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082E2AtanDown ^ 2) = (q11EdgeS001G014082E2AtanDown * q11EdgeS001G014082E2AtanDown) := pow_two q11EdgeS001G014082E2AtanDown
  have hBridge10 : (q11EdgeS001G014082E2AtanDown ^ 2) = N3.frac (158183263576507881721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3958052901472071071764639353887516741089012497908419718568361 : Int) * (158183263576507881721 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (626097725363318399466959437241933540453792533277086304133563026544375770840829281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082E2AtanP3 * (q11EdgeS001G014082E2AtanDown ^ 2)) = N3.frac (626097725363318399466959437241933540453792533277086304133563026544375770840829281) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (626097725363318399466959437241933540453792533277086304133563026544375770840829281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (626097725363318399466959437241933540453792533277086304133563026544375770840829281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G014082E2AtanP3 * (q11EdgeS001G014082E2AtanDown ^ 2)) = q11EdgeS001G014082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082E2AtanDown ^ 2) 3 q11EdgeS001G014082E2AtanP3 q11EdgeS001G014082E2AtanP4 q11EdgeS001G014082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1db1f70b50903422 : q11EdgeS001G014082E2AtanP5 = N3.frac (99038181515797838335164210063533648551100747640083389160836814897886160423086399548206910848301472601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G014082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082E2AtanP5_exact : (q11EdgeS001G014082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G014082E2AtanP5 := by
  have hBridge1 : q11EdgeS001G014082E2AtanP5 = N3.frac (99038181515797838335164210063533648551100747640083389160836814897886160423086399548206910848301472601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1db1f70b50903422
  have hBridge2 : q11EdgeS001G014082E2AtanP4 = N3.frac (626097725363318399466959437241933540453792533277086304133563026544375770840829281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_63bc20d81c460943
  have hBridge3 : q11EdgeS001G014082E2AtanDown = N3.frac (-12577092811) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12577092811 : Int) * (-12577092811 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (158183263576507881721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G014082E2AtanDown * q11EdgeS001G014082E2AtanDown) = N3.frac (158183263576507881721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082E2AtanDown ^ 2) = (q11EdgeS001G014082E2AtanDown * q11EdgeS001G014082E2AtanDown) := pow_two q11EdgeS001G014082E2AtanDown
  have hBridge10 : (q11EdgeS001G014082E2AtanDown ^ 2) = N3.frac (158183263576507881721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (626097725363318399466959437241933540453792533277086304133563026544375770840829281 : Int) * (158183263576507881721 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (99038181515797838335164210063533648551100747640083389160836814897886160423086399548206910848301472601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082E2AtanP4 * (q11EdgeS001G014082E2AtanDown ^ 2)) = N3.frac (99038181515797838335164210063533648551100747640083389160836814897886160423086399548206910848301472601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (99038181515797838335164210063533648551100747640083389160836814897886160423086399548206910848301472601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (99038181515797838335164210063533648551100747640083389160836814897886160423086399548206910848301472601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G014082E2AtanP4 * (q11EdgeS001G014082E2AtanDown ^ 2)) = q11EdgeS001G014082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082E2AtanDown ^ 2) 4 q11EdgeS001G014082E2AtanP4 q11EdgeS001G014082E2AtanP5 q11EdgeS001G014082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5f61f8847ca87aa2 : q11EdgeS001G014082E2AtanP6 = N3.frac (15666182770851480351375271064543517808528393057649512934403863587987168586798192477572620305635842540698654203007430226321) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G014082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082E2AtanP6_exact : (q11EdgeS001G014082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G014082E2AtanP6 := by
  have hBridge1 : q11EdgeS001G014082E2AtanP6 = N3.frac (15666182770851480351375271064543517808528393057649512934403863587987168586798192477572620305635842540698654203007430226321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5f61f8847ca87aa2
  have hBridge2 : q11EdgeS001G014082E2AtanP5 = N3.frac (99038181515797838335164210063533648551100747640083389160836814897886160423086399548206910848301472601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1db1f70b50903422
  have hBridge3 : q11EdgeS001G014082E2AtanDown = N3.frac (-12577092811) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12577092811 : Int) * (-12577092811 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (158183263576507881721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G014082E2AtanDown * q11EdgeS001G014082E2AtanDown) = N3.frac (158183263576507881721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082E2AtanDown ^ 2) = (q11EdgeS001G014082E2AtanDown * q11EdgeS001G014082E2AtanDown) := pow_two q11EdgeS001G014082E2AtanDown
  have hBridge10 : (q11EdgeS001G014082E2AtanDown ^ 2) = N3.frac (158183263576507881721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (99038181515797838335164210063533648551100747640083389160836814897886160423086399548206910848301472601 : Int) * (158183263576507881721 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (15666182770851480351375271064543517808528393057649512934403863587987168586798192477572620305635842540698654203007430226321 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082E2AtanP5 * (q11EdgeS001G014082E2AtanDown ^ 2)) = N3.frac (15666182770851480351375271064543517808528393057649512934403863587987168586798192477572620305635842540698654203007430226321) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15666182770851480351375271064543517808528393057649512934403863587987168586798192477572620305635842540698654203007430226321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (15666182770851480351375271064543517808528393057649512934403863587987168586798192477572620305635842540698654203007430226321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G014082E2AtanP5 * (q11EdgeS001G014082E2AtanDown ^ 2)) = q11EdgeS001G014082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082E2AtanDown ^ 2) 5 q11EdgeS001G014082E2AtanP5 q11EdgeS001G014082E2AtanP6 q11EdgeS001G014082E2AtanP5_exact hBridge19
def q11EdgeS001G014082E2AtanSeries : QI := ⟨((-1768503138464396071580492097939106283146236907982371449374359917046002165239669021510127471418606909548198653848873961198762914920285253292937009726426124176979 : Rat) / (45045 * 2 ^ 520)), ((-1768503138323776908131506862423731743528881571131473459545114145345568613803580194884524318590565647812191163920910232321315595927260249672044485126356380365229 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G014082E2AtanShifted : QI := ⟨((3443549844248765913785847975059166395600495056558906326825040382920511663668838719082652483736161955655053092491093144964265872474884862808913639389903246238966058893598597149 : Rat) / (4295825958251953125 * 2 ^ 520)), ((3443549844262176402272920924098240135055595598469604201590545933762357056239550086989663129175709368394222040563675289635362639074507041732632538596972355205057920342303629283 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS001G014082E2AtanPositive : QI := ⟨((19717823134198320527700047703767158321873837215462322356297236392910260097945151565618942818524177983092454785434177804774866576385225053674471233381642588938426999389842382877 : Rat) / (4295825958251953125 * 2 ^ 520)), ((19717823134211731016260845592772572916596309822319819832968541264234110417237000363363898637393249678493982184161170125825394188328110204297495228249266401669562452601179135971 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS001G014082E2AtanValue : QI := ⟨((367582120453 : Rat) / 274877906944), ((735164240907 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_384e6a75aa42be98 : q11EdgeS001G014082E2AtanSeries.lo = N3.frac (-1768503138464396071580492097939106283146236907982371449374359917046002165239669021510127471418606909548198653848873961198762914920285253292937009726426124176979) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G014082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d5a8b3f456e1ccb3 : q11EdgeS001G014082E2AtanSeries.hi = N3.frac (-1768503138323776908131506862423731743528881571131473459545114145345568613803580194884524318590565647812191163920910232321315595927260249672044485126356380365229) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G014082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082E2AtanSeries_exact : atser q11EdgeS001G014082E2AtanRatio = q11EdgeS001G014082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G014082E2AtanRatio q11EdgeS001G014082E2AtanDown q11EdgeS001G014082E2AtanUp q11EdgeS001G014082E2AtanH0 q11EdgeS001G014082E2AtanP6 q11EdgeS001G014082E2AtanSeries
    q11EdgeS001G014082E2AtanDown_exact q11EdgeS001G014082E2AtanUp_exact q11EdgeS001G014082E2AtanH0_exact q11EdgeS001G014082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082E2AtanDown = N3.frac (-12577092811) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G014082E2AtanUp = N3.frac (-6288546405) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G014082E2AtanH0 = N3.frac (8947105609808424941019608330021734196436507003515300539104682048826900101047297527812466554356875466377372037622335972923773) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8a4e434509439983
  have hBridge7 : q11EdgeS001G014082E2AtanP6 = N3.frac (15666182770851480351375271064543517808528393057649512934403863587987168586798192477572620305635842540698654203007430226321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5f61f8847ca87aa2
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-12577092811 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12577092810 rfl
  have hBridge11 : q11EdgeS001G014082E2AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-12577092811 : Int) * (8947105609808424941019608330021734196436507003515300539104682048826900101047297527812466554356875466377372037622335972923773 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-112528577644379312412930814937552068635754454051863438138877920972741556244297139308028245656979799156597118067452303298086276049295903 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G014082E2AtanDown * q11EdgeS001G014082E2AtanH0) = N3.frac (-112528577644379312412930814937552068635754454051863438138877920972741556244297139308028245656979799156597118067452303298086276049295903) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS001G014082E2AtanDown) = N3.frac (12577092811) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-12577092811) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (12577092811 : Int) * (15666182770851480351375271064543517808528393057649512934403863587987168586798192477572620305635842540698654203007430226321 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (197035034703088213875989675669046594826292926814745997684942347303098083993264576117472881576445178002549018694019685279045952078331 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS001G014082E2AtanDown) * q11EdgeS001G014082E2AtanP6) = N3.frac (197035034703088213875989675669046594826292926814745997684942347303098083993264576117472881576445178002549018694019685279045952078331) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (197035034703088213875989675669046594826292926814745997684942347303098083993264576117472881576445178002549018694019685279045952078331 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (197035034703088213875989675669046594826292926814745997684942347303098083993264576117472881576445178002549018694019685279045952078331 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS001G014082E2AtanDown) * q11EdgeS001G014082E2AtanP6) / (13 : Rat)) = N3.frac (197035034703088213875989675669046594826292926814745997684942347303098083993264576117472881576445178002549018694019685279045952078331) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-112528577644379312412930814937552068635754454051863438138877920972741556244297139308028245656979799156597118067452303298086276049295903 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (197035034703088213875989675669046594826292926814745997684942347303098083993264576117472881576445178002549018694019685279045952078331 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-1768503138464396071580492097939106283146236907982371449374359917046002165239669021510127471418606909548198653848873961198762914920285253292937009726426124176979 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS001G014082E2AtanDown * q11EdgeS001G014082E2AtanH0) - (((-q11EdgeS001G014082E2AtanDown) * q11EdgeS001G014082E2AtanP6) / (13 : Rat))) = N3.frac (-1768503138464396071580492097939106283146236907982371449374359917046002165239669021510127471418606909548198653848873961198762914920285253292937009726426124176979) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-112528577644379312412930814937552068635754454051863438138877920972741556244297139308028245656979799156597118067452303298086276049295903 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (197035034703088213875989675669046594826292926814745997684942347303098083993264576117472881576445178002549018694019685279045952078331 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-1768503138464396071580490732486315790744914747373919062881457770836019339049905064859660660948884836224686159761804636433679357255585703736518025937978221343149 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS001G014082E2AtanDown * q11EdgeS001G014082E2AtanH0) + (((-q11EdgeS001G014082E2AtanDown) * q11EdgeS001G014082E2AtanP6) / (13 : Rat))) = N3.frac (-1768503138464396071580490732486315790744914747373919062881457770836019339049905064859660660948884836224686159761804636433679357255585703736518025937978221343149) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-6288546405 : Int) * 1099511627776 - (-12577092811 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS001G014082E2AtanUp - q11EdgeS001G014082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-1768503138464396071580490732486315790744914747373919062881457770836019339049905064859660660948884836224686159761804636433679357255585703736518025937978221343149 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-1768503138323776908131506862423731743528881571131473459545114145345568613803580194884524318590565647812191163920910232321315595927260249672044485126356380365229 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS001G014082E2AtanDown * q11EdgeS001G014082E2AtanH0) + (((-q11EdgeS001G014082E2AtanDown) * q11EdgeS001G014082E2AtanP6) / (13 : Rat))) + (q11EdgeS001G014082E2AtanUp - q11EdgeS001G014082E2AtanDown)) = N3.frac (-1768503138323776908131506862423731743528881571131473459545114145345568613803580194884524318590565647812191163920910232321315595927260249672044485126356380365229) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS001G014082E2AtanSeries.lo = N3.frac (-1768503138464396071580492097939106283146236907982371449374359917046002165239669021510127471418606909548198653848873961198762914920285253292937009726426124176979) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_384e6a75aa42be98
  have hBridge53 : q11EdgeS001G014082E2AtanSeries.hi = N3.frac (-1768503138323776908131506862423731743528881571131473459545114145345568613803580194884524318590565647812191163920910232321315595927260249672044485126356380365229) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d5a8b3f456e1ccb3
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-1768503138464396071580492097939106283146236907982371449374359917046002165239669021510127471418606909548198653848873961198762914920285253292937009726426124176979 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-1768503138464396071580492097939106283146236907982371449374359917046002165239669021510127471418606909548198653848873961198762914920285253292937009726426124176979 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS001G014082E2AtanDown * q11EdgeS001G014082E2AtanH0) - (((-q11EdgeS001G014082E2AtanDown) * q11EdgeS001G014082E2AtanP6) / (13 : Rat))) = q11EdgeS001G014082E2AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-1768503138323776908131506862423731743528881571131473459545114145345568613803580194884524318590565647812191163920910232321315595927260249672044485126356380365229 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-1768503138323776908131506862423731743528881571131473459545114145345568613803580194884524318590565647812191163920910232321315595927260249672044485126356380365229 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS001G014082E2AtanDown * q11EdgeS001G014082E2AtanH0) + (((-q11EdgeS001G014082E2AtanDown) * q11EdgeS001G014082E2AtanP6) / (13 : Rat))) + (q11EdgeS001G014082E2AtanUp - q11EdgeS001G014082E2AtanDown)) = q11EdgeS001G014082E2AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_6d45b59ecd1284e4 : q11EdgeS001G014082E2AtanShifted.lo = N3.frac (3443549844248765913785847975059166395600495056558906326825040382920511663668838719082652483736161955655053092491093144964265872474884862808913639389903246238966058893598597149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G014082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2ba2607d14be08ad : q11EdgeS001G014082E2AtanShifted.hi = N3.frac (3443549844262176402272920924098240135055595598469604201590545933762357056239550086989663129175709368394222040563675289635362639074507041732632538596972355205057920342303629283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G014082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082E2AtanShifted_exact : atanS q11EdgeS001G014082E2AtanReduced = q11EdgeS001G014082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G014082E2AtanReduced q11EdgeS001G014082E2AtanRatio q11EdgeS001G014082E2AtanIndex q11EdgeS001G014082E2AtanSeries q11EdgeS001G014082E2AtanShifted
    q11EdgeS001G014082E2AtanIndex_exact q11EdgeS001G014082E2AtanRatio_exact q11EdgeS001G014082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS001G014082E2AtanSeries.lo = N3.frac (-1768503138464396071580492097939106283146236907982371449374359917046002165239669021510127471418606909548198653848873961198762914920285253292937009726426124176979) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_384e6a75aa42be98
  have hBridge9 : q11EdgeS001G014082E2AtanSeries.hi = N3.frac (-1768503138323776908131506862423731743528881571131473459545114145345568613803580194884524318590565647812191163920910232321315595927260249672044485126356380365229) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d5a8b3f456e1ccb3
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-1768503138464396071580492097939106283146236907982371449374359917046002165239669021510127471418606909548198653848873961198762914920285253292937009726426124176979 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3443549844248765913785847975059166395600495056558906326825040382920511663668838719082652483736161955655053092491093144964265872474884862808913639389903246238966058893598597149 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS001G014082E2AtanSeries.lo) = N3.frac (3443549844248765913785847975059166395600495056558906326825040382920511663668838719082652483736161955655053092491093144964265872474884862808913639389903246238966058893598597149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-1768503138323776908131506862423731743528881571131473459545114145345568613803580194884524318590565647812191163920910232321315595927260249672044485126356380365229 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3443549844262176402272920924098240135055595598469604201590545933762357056239550086989663129175709368394222040563675289635362639074507041732632538596972355205057920342303629283 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS001G014082E2AtanSeries.hi) = N3.frac (3443549844262176402272920924098240135055595598469604201590545933762357056239550086989663129175709368394222040563675289635362639074507041732632538596972355205057920342303629283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS001G014082E2AtanShifted.lo = N3.frac (3443549844248765913785847975059166395600495056558906326825040382920511663668838719082652483736161955655053092491093144964265872474884862808913639389903246238966058893598597149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6d45b59ecd1284e4
  have hBridge21 : q11EdgeS001G014082E2AtanShifted.hi = N3.frac (3443549844262176402272920924098240135055595598469604201590545933762357056239550086989663129175709368394222040563675289635362639074507041732632538596972355205057920342303629283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2ba2607d14be08ad
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (3443549844248765913785847975059166395600495056558906326825040382920511663668838719082652483736161955655053092491093144964265872474884862808913639389903246238966058893598597149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3443549844248765913785847975059166395600495056558906326825040382920511663668838719082652483736161955655053092491093144964265872474884862808913639389903246238966058893598597149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS001G014082E2AtanSeries.lo) = q11EdgeS001G014082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (3443549844262176402272920924098240135055595598469604201590545933762357056239550086989663129175709368394222040563675289635362639074507041732632538596972355205057920342303629283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3443549844262176402272920924098240135055595598469604201590545933762357056239550086989663129175709368394222040563675289635362639074507041732632538596972355205057920342303629283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS001G014082E2AtanSeries.hi) = q11EdgeS001G014082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS001G014082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_fdaea2e34e6d5ddb : q11EdgeS001G014082E2AtanPositive.lo = N3.frac (19717823134198320527700047703767158321873837215462322356297236392910260097945151565618942818524177983092454785434177804774866576385225053674471233381642588938426999389842382877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G014082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2e6f88270fe73945 : q11EdgeS001G014082E2AtanPositive.hi = N3.frac (19717823134211731016260845592772572916596309822319819832968541264234110417237000363363898637393249678493982184161170125825394188328110204297495228249266401669562452601179135971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G014082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082E2AtanPositive_exact : atanP q11EdgeS001G014082E2AtanMagnitude = q11EdgeS001G014082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G014082E2AtanMagnitude q11EdgeS001G014082E2AtanReduced q11EdgeS001G014082E2AtanShifted q11EdgeS001G014082E2AtanPositive
    q11EdgeS001G014082E2AtanReduced_exact q11EdgeS001G014082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082E2AtanMagnitude = N3.frac (5032981601700477961) (1197250357500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1197250357500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1197250357499999999 rfl
  have hInt7 : (1 : Int) * 1197250357500000000 < (5032981601700477961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3835731244200477960 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G014082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G014082E2AtanShifted.lo = N3.frac (3443549844248765913785847975059166395600495056558906326825040382920511663668838719082652483736161955655053092491093144964265872474884862808913639389903246238966058893598597149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6d45b59ecd1284e4
  have hBridge24 : q11EdgeS001G014082E2AtanShifted.hi = N3.frac (3443549844262176402272920924098240135055595598469604201590545933762357056239550086989663129175709368394222040563675289635362639074507041732632538596972355205057920342303629283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2ba2607d14be08ad
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3443549844262176402272920924098240135055595598469604201590545933762357056239550086989663129175709368394222040563675289635362639074507041732632538596972355205057920342303629283 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19717823134198320527700047703767158321873837215462322356297236392910260097945151565618942818524177983092454785434177804774866576385225053674471233381642588938426999389842382877 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G014082E2AtanShifted.hi) = N3.frac (19717823134198320527700047703767158321873837215462322356297236392910260097945151565618942818524177983092454785434177804774866576385225053674471233381642588938426999389842382877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3443549844248765913785847975059166395600495056558906326825040382920511663668838719082652483736161955655053092491093144964265872474884862808913639389903246238966058893598597149 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19717823134211731016260845592772572916596309822319819832968541264234110417237000363363898637393249678493982184161170125825394188328110204297495228249266401669562452601179135971 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G014082E2AtanShifted.lo) = N3.frac (19717823134211731016260845592772572916596309822319819832968541264234110417237000363363898637393249678493982184161170125825394188328110204297495228249266401669562452601179135971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G014082E2AtanPositive.lo = N3.frac (19717823134198320527700047703767158321873837215462322356297236392910260097945151565618942818524177983092454785434177804774866576385225053674471233381642588938426999389842382877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fdaea2e34e6d5ddb
  have hBridge46 : q11EdgeS001G014082E2AtanPositive.hi = N3.frac (19717823134211731016260845592772572916596309822319819832968541264234110417237000363363898637393249678493982184161170125825394188328110204297495228249266401669562452601179135971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2e6f88270fe73945
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (19717823134198320527700047703767158321873837215462322356297236392910260097945151565618942818524177983092454785434177804774866576385225053674471233381642588938426999389842382877 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19717823134198320527700047703767158321873837215462322356297236392910260097945151565618942818524177983092454785434177804774866576385225053674471233381642588938426999389842382877 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G014082E2AtanShifted.hi) = q11EdgeS001G014082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (19717823134211731016260845592772572916596309822319819832968541264234110417237000363363898637393249678493982184161170125825394188328110204297495228249266401669562452601179135971 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19717823134211731016260845592772572916596309822319819832968541264234110417237000363363898637393249678493982184161170125825394188328110204297495228249266401669562452601179135971 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G014082E2AtanShifted.lo) = q11EdgeS001G014082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G014082E2AtanValue_exact : atanI q11EdgeS001G014082E2AtanArgument = q11EdgeS001G014082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G014082E2AtanArgument q11EdgeS001G014082E2AtanMagnitude q11EdgeS001G014082E2AtanPositive q11EdgeS001G014082E2AtanValue
    q11EdgeS001G014082E2AtanMagnitude_exact q11EdgeS001G014082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082E2AtanArgument = N3.frac (5032981601700477961) (1197250357500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1197250357500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1197250357499999999 rfl
  have hInt7 : (0 : Int) * 1197250357500000000 ≤ (5032981601700477961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5032981601700477961 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G014082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G014082E2AtanPositive.lo = N3.frac (19717823134198320527700047703767158321873837215462322356297236392910260097945151565618942818524177983092454785434177804774866576385225053674471233381642588938426999389842382877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fdaea2e34e6d5ddb
  have hBridge10 : q11EdgeS001G014082E2AtanPositive.hi = N3.frac (19717823134211731016260845592772572916596309822319819832968541264234110417237000363363898637393249678493982184161170125825394188328110204297495228249266401669562452601179135971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2e6f88270fe73945
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1470328481812 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (19717823134198320527700047703767158321873837215462322356297236392910260097945151565618942818524177983092454785434177804774866576385225053674471233381642588938426999389842382877 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3507074979916429808415050101427958750717296010748569772307578518118809813947865326297796543986027795690616849267279018769664675325909361574761442412886032072957197164899991552 rfl
  have hInt13 : (19717823134198320527700047703767158321873837215462322356297236392910260097945151565618942818524177983092454785434177804774866576385225053674471233381642588938426999389842382877 : Int) * 1099511627776 < ((1470328481812 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11237913013351741245059362887931961630442568085652415571919907449470224871956991206173893586896007480195552219385315321091354456785031391433956910113458159927042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS001G014082E2AtanPositive.lo) = N3.frac (1470328481812) 1099511627776 := root129_rdn_cert (1470328481812 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1470328481814 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (19717823134211731016260845592772572916596309822319819832968541264234110417237000363363898637393249678493982184161170125825394188328110204297495228249266401669562452601179135971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3507075093402573236628611833121233303014582559026589607324981166887782345067979291762141646085436610782764927532689629864355446555021748973371067116676237213317128443444330495 rfl
  have hInt17 : (19717823134211731016260845592772572916596309822319819832968541264234110417237000363363898637393249678493982184161170125825394188328110204297495228249266401669562452601179135971 : Int) * 1099511627776 ≤ (1470328481814 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11237912899865597816845801156238687078145281537374395736902504800701252340836877240709548484796598665103404141119904709996663685555919004035347285409667954786682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS001G014082E2AtanPositive.hi) = N3.frac (1470328481814) 1099511627776 := root129_rup_cert (1470328481814 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G014082E2AtanValue.lo = N3.frac (367582120453) (274877906944) := rfl
  have hBridge20 : q11EdgeS001G014082E2AtanValue.hi = N3.frac (735164240907) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1470328481812 : Int) * 274877906944 = (367582120453 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G014082E2AtanPositive.lo) = q11EdgeS001G014082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1470328481814 : Int) * 549755813888 = (735164240907 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G014082E2AtanPositive.hi) = q11EdgeS001G014082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G014082E2 : EV := ⟨⟨((-172998300779 : Rat) / 274877906944), ((-345996601383 : Rat) / 549755813888)⟩, ⟨((-1943808557385 : Rat) / 2199023255552), ((-1943808555651 : Rat) / 2199023255552)⟩, ⟨((367582120453 : Rat) / 274877906944), ((735164240907 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G014082E2AtU_exact : edge q11EdgeS001G014082E2U q11EdgeS001G014082Y = q11EdgeS001G014082E2 := by
  refine q11Edge082_exact q11EdgeS001G014082E2U q11EdgeS001G014082Y q11EdgeS001G014082E2LogArgument q11EdgeS001G014082E2AtanArgument q11EdgeS001G014082E2LogValue q11EdgeS001G014082E2AtanValue q11EdgeS001G014082E2
    q11EdgeS001G014082E2LogArgument_exact q11EdgeS001G014082E2AtanArgument_exact q11EdgeS001G014082E2LogValue_exact q11EdgeS001G014082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082E2U = N3.frac (5032981601700477961) (12521866988326445000) := rfl
  have hBridge5 : q11EdgeS001G014082Y = N3.frac (239450071500000) (2504373397665289) := rfl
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
  have hInt17 : 0 < (12521866988326445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12521866988326444999 rfl
  have hInt18 : (0 : Int) * 12521866988326445000 ≤ (5032981601700477961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5032981601700477961 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G014082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (2504373397665289 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2504373397665288 rfl
  have hInt22 : (0 : Int) * 2504373397665289 ≤ (239450071500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 239450071500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G014082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G014082E2LogValue.lo = N3.frac (-1943808557385) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G014082E2LogValue.hi = N3.frac (-1943808555651) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-1943808557385 : Int) * (2199023255552 : Int) = (-1943808557385 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082E2LogValue.lo) = N3.frac (-1943808557385) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-1943808555651 : Int) * (2199023255552 : Int) = (-1943808555651 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082E2LogValue.hi) = N3.frac (-1943808555651) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G014082E2AtanValue.lo = N3.frac (367582120453) (274877906944) := rfl
  have hBridge37 : q11EdgeS001G014082E2AtanValue.hi = N3.frac (735164240907) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-1943808557385 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4142831812937 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082E2LogValue.lo) - (1 : Rat)) = N3.frac (-4142831812937) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (27535876710258736664034672640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5032981601700477961 : Int) * (-4142831812937 : Int) * (27535876710258736664034672640000 : Int) = (-20850796293451357153229043181457 : Int) * 12521866988326445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G014082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082E2LogValue.lo) - (1 : Rat))) = N3.frac (-20850796293451357153229043181457) (27535876710258736664034672640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2504373397665289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (21512403679889638018777088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (239450071500000 : Int) * (367582120453 : Int) * (21512403679889638018777088 : Int) = (2750548907018514449671875 : Int) * 2504373397665289 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS001G014082Y * q11EdgeS001G014082E2AtanValue.lo) = N3.frac (2750548907018514449671875) (21512403679889638018777088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (27535876710258736664034672640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (21512403679889638018777088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (27535876710258736664034672640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-20850796293451357153229043181457 : Int) * 21512403679889638018777088 + (2750548907018514449671875 : Int) * 27535876710258736664034672640000) * (27535876710258736664034672640000 : Int) = (-17330093692467658657649043181457 : Int) * 27535876710258736664034672640000 * 21512403679889638018777088 := rfl
  have hBridge57 : ((q11EdgeS001G014082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G014082Y * q11EdgeS001G014082E2AtanValue.lo)) = N3.frac (-17330093692467658657649043181457) (27535876710258736664034672640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-1943808555651 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4142831811203 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082E2LogValue.hi) - (1 : Rat)) = N3.frac (-4142831811203) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (27535876710258736664034672640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5032981601700477961 : Int) * (-4142831811203 : Int) * (27535876710258736664034672640000 : Int) = (-20850796284724167055880414397083 : Int) * 12521866988326445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G014082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082E2LogValue.hi) - (1 : Rat))) = N3.frac (-20850796284724167055880414397083) (27535876710258736664034672640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2504373397665289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (43024807359779276037554176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (239450071500000 : Int) * (735164240907 : Int) * (43024807359779276037554176 : Int) = (5501097814044511714078125 : Int) * 2504373397665289 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G014082Y * q11EdgeS001G014082E2AtanValue.hi) = N3.frac (5501097814044511714078125) (43024807359779276037554176) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (27535876710258736664034672640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (43024807359779276037554176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (27535876710258736664034672640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-20850796284724167055880414397083 : Int) * 43024807359779276037554176 + (5501097814044511714078125 : Int) * 27535876710258736664034672640000) * (27535876710258736664034672640000 : Int) = (-17330093683735679558870414397083 : Int) * 27535876710258736664034672640000 * 43024807359779276037554176 := rfl
  have hBridge77 : ((q11EdgeS001G014082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G014082Y * q11EdgeS001G014082E2AtanValue.hi)) = N3.frac (-17330093683735679558870414397083) (27535876710258736664034672640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (27535876710258736664034672640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-691993203116 : Int) * 27535876710258736664034672640000 ≤ (-17330093692467658657649043181457 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23502120361662894465388136890368 rfl
  have hInt80 : (-17330093692467658657649043181457 : Int) * 1099511627776 < ((-691993203116 : Int)+1) * 27535876710258736664034672640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4033756348595842198646535749631 rfl
  have hBridge81 : (rdn ((q11EdgeS001G014082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G014082Y * q11EdgeS001G014082E2AtanValue.lo))) = N3.frac (-691993203116) 1099511627776 := root129_rdn_cert (-691993203116 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (27535876710258736664034672640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-691993202766 : Int)-1) * 27535876710258736664034672640000 < (-17330093683735679558870414397083 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14393701085463426905592238702591 rfl
  have hInt84 : (-17330093683735679558870414397083 : Int) * 1099511627776 ≤ (-691993202766 : Int) * 27535876710258736664034672640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13142175624795309758442433937408 rfl
  have hBridge85 : (rup ((q11EdgeS001G014082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G014082Y * q11EdgeS001G014082E2AtanValue.hi))) = N3.frac (-691993202766) 1099511627776 := root129_rup_cert (-691993202766 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G014082E2.g.lo = N3.frac (-172998300779) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-691993203116 : Int) * 274877906944 = (-172998300779 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G014082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G014082Y * q11EdgeS001G014082E2AtanValue.lo))) = q11EdgeS001G014082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G014082E2.g.hi = N3.frac (-345996601383) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-691993202766 : Int) * 549755813888 = (-345996601383 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G014082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G014082Y * q11EdgeS001G014082E2AtanValue.hi))) = q11EdgeS001G014082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G014082E2.l.lo = N3.frac (-1943808557385) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-1943808557385 : Int) * 2199023255552 = (-1943808557385 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082E2LogValue.lo) = q11EdgeS001G014082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G014082E2.l.hi = N3.frac (-1943808555651) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-1943808555651 : Int) * 2199023255552 = (-1943808555651 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082E2LogValue.hi) = q11EdgeS001G014082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G014082E2.a.lo = N3.frac (367582120453) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (367582120453 : Int) * 274877906944 = (367582120453 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS001G014082E2AtanValue.lo = q11EdgeS001G014082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G014082E2.a.hi = N3.frac (735164240907) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (735164240907 : Int) * 549755813888 = (735164240907 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G014082E2AtanValue.hi = q11EdgeS001G014082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G014082E2_exact : edge (q11EdgeS001G014082X - 2) q11EdgeS001G014082Y = q11EdgeS001G014082E2 := by
  rw [q11EdgeS001G014082E2U_exact]
  exact q11EdgeS001G014082E2AtU_exact

end Li2Lean.P0.Q11Data
end
