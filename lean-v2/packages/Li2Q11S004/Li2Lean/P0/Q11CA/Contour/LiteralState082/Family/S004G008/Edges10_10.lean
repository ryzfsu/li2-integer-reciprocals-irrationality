/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G008.Coordinates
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
def q11EdgeS004G008082F01U : Rat := ((315106942295557391629 : Rat) / 85473823748375605000)
def q11EdgeS004G008082F01LogArgument : Rat := ((102303163724953900668626911282538079273641 : Rat) / 7305774546168377558641876159116025000000)
def q11EdgeS004G008082F01AtanArgument : Rat := ((315106942295557391629 : Rat) / 54870562618750000000)
theorem q11EdgeS004G008082F01U_exact : q11EdgeS004G008082X + frequencyEdge 1 = q11EdgeS004G008082F01U := by
  have hBridge1 : q11EdgeS004G008082X = N3.frac (186896206672993984129) (85473823748375605000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((186896206672993984129 : Int) * 2 + (3 : Int) * 85473823748375605000) * (85473823748375605000 : Int) = (315106942295557391629 : Int) * 85473823748375605000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G008082X + frequencyEdge 1) = N3.frac (315106942295557391629) (85473823748375605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G008082F01U = N3.frac (315106942295557391629) (85473823748375605000) := rfl
  have hInt9 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (315106942295557391629 : Int) * 85473823748375605000 = (315106942295557391629 : Int) * 85473823748375605000 := rfl
  have hBridge12 : (q11EdgeS004G008082X + frequencyEdge 1) = q11EdgeS004G008082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G008082F01LogArgument_exact : q11EdgeS004G008082F01U ^ 2 + q11EdgeS004G008082Y ^ 2 = q11EdgeS004G008082F01LogArgument := by
  have hBridge1 : q11EdgeS004G008082F01U = N3.frac (315106942295557391629) (85473823748375605000) := rfl
  have hInt2 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (7305774546168377558641876159116025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (315106942295557391629 : Int) * (315106942295557391629 : Int) * (7305774546168377558641876159116025000000 : Int) = (99292385082855735810775348782538079273641 : Int) * 85473823748375605000 * 85473823748375605000 := rfl
  have hBridge6 : (q11EdgeS004G008082F01U * q11EdgeS004G008082F01U) = N3.frac (99292385082855735810775348782538079273641) (7305774546168377558641876159116025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082F01U ^ 2) = (q11EdgeS004G008082F01U * q11EdgeS004G008082F01U) := pow_two q11EdgeS004G008082F01U
  have hBridge8 : (q11EdgeS004G008082F01U ^ 2) = N3.frac (99292385082855735810775348782538079273641) (7305774546168377558641876159116025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082Y = N3.frac (10974112523750000) (17094764749675121) := rfl
  have hInt10 : (17094764749675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (17094764749675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (292230981846735102345675046364641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10974112523750000 : Int) * (10974112523750000 : Int) * (292230981846735102345675046364641 : Int) = (120431145683926594314062500000000 : Int) * 17094764749675121 * 17094764749675121 := rfl
  have hBridge14 : (q11EdgeS004G008082Y * q11EdgeS004G008082Y) = N3.frac (120431145683926594314062500000000) (292230981846735102345675046364641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G008082Y ^ 2) = (q11EdgeS004G008082Y * q11EdgeS004G008082Y) := pow_two q11EdgeS004G008082Y
  have hBridge16 : (q11EdgeS004G008082Y ^ 2) = N3.frac (120431145683926594314062500000000) (292230981846735102345675046364641) := hBridge15.trans hBridge14
  have hInt17 : (7305774546168377558641876159116025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (292230981846735102345675046364641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7305774546168377558641876159116025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((99292385082855735810775348782538079273641 : Int) * 292230981846735102345675046364641 + (120431145683926594314062500000000 : Int) * 7305774546168377558641876159116025000000) * (7305774546168377558641876159116025000000 : Int) = (102303163724953900668626911282538079273641 : Int) * 7305774546168377558641876159116025000000 * 292230981846735102345675046364641 := rfl
  have hBridge21 : ((q11EdgeS004G008082F01U ^ 2) + (q11EdgeS004G008082Y ^ 2)) = N3.frac (102303163724953900668626911282538079273641) (7305774546168377558641876159116025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G008082F01LogArgument = N3.frac (102303163724953900668626911282538079273641) (7305774546168377558641876159116025000000) := rfl
  have hInt23 : (7305774546168377558641876159116025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7305774546168377558641876159116025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (102303163724953900668626911282538079273641 : Int) * 7305774546168377558641876159116025000000 = (102303163724953900668626911282538079273641 : Int) * 7305774546168377558641876159116025000000 := rfl
  have hBridge26 : ((q11EdgeS004G008082F01U ^ 2) + (q11EdgeS004G008082Y ^ 2)) = q11EdgeS004G008082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G008082F01AtanArgument_exact : q11EdgeS004G008082F01U / q11EdgeS004G008082Y = q11EdgeS004G008082F01AtanArgument := by
  have hBridge1 : q11EdgeS004G008082F01U = N3.frac (315106942295557391629) (85473823748375605000) := rfl
  have hBridge2 : q11EdgeS004G008082Y = N3.frac (10974112523750000) (17094764749675121) := rfl
  have hInt3 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17094764749675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (54870562618750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (10974112523750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (315106942295557391629 : Int) * 17094764749675121 * (54870562618750000000 : Int) = (315106942295557391629 : Int) * 85473823748375605000 * (10974112523750000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G008082F01U / q11EdgeS004G008082Y) = N3.frac (315106942295557391629) (54870562618750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G008082F01AtanArgument = N3.frac (315106942295557391629) (54870562618750000000) := rfl
  have hInt10 : (54870562618750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (54870562618750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (315106942295557391629 : Int) * 54870562618750000000 = (315106942295557391629 : Int) * 54870562618750000000 := rfl
  have hBridge13 : (q11EdgeS004G008082F01U / q11EdgeS004G008082Y) = q11EdgeS004G008082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G008082F01LogK : Int := 4
def q11EdgeS004G008082F01LogDown : Rat := ((481141310561 : Rat) / 549755813888)
def q11EdgeS004G008082F01LogUp : Rat := ((962282621123 : Rat) / 1099511627776)
def q11EdgeS004G008082F01LogY : Rat := ((-68614503327 : Rat) / 1030897124449)
theorem q11EdgeS004G008082F01LogK_exact : logRed q11EdgeS004G008082F01LogArgument = q11EdgeS004G008082F01LogK := by
  have hBridge1 : q11EdgeS004G008082F01LogArgument = N3.frac (102303163724953900668626911282538079273641) (7305774546168377558641876159116025000000) := rfl
  have hInt2 : (7305774546168377558641876159116025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1731367751314918707258059461557801208039 : Int) * 102303163724953900668626911282538079273641 + (24244438069030056591522228159360232689978 : Int) * 7305774546168377558641876159116025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G008082F01LogArgument.num = (102303163724953900668626911282538079273641 : Int) ∧ q11EdgeS004G008082F01LogArgument.den = (7305774546168377558641876159116025000000 : Nat) := N3.canonical hInt2 (-1731367751314918707258059461557801208039) (24244438069030056591522228159360232689978) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 102303163724953900668626911282538079273641 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (102303163724953900668626911282538079273641 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 102303163724953900668626911282538079273641 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 7305774546168377558641876159116025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (7305774546168377558641876159116025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 7305774546168377558641876159116025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (7305774546168377558641876159116025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (116892392738694040938270018545856400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (102303163724953900668626911282538079273641 : Int) * 1 * (116892392738694040938270018545856400000000 : Int) = (102303163724953900668626911282538079273641 : Int) * 7305774546168377558641876159116025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS004G008082F01LogArgument / pow2z (4 : Int)) = N3.frac (102303163724953900668626911282538079273641) (116892392738694040938270018545856400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (116892392738694040938270018545856400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116892392738694040938270018545856399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (102303163724953900668626911282538079273641 : Int) * 3 ≤ (4 : Int) * 116892392738694040938270018545856400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 160660079779914461747199340335811362179077 rfl
  have hBridge42 : (q11EdgeS004G008082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (116892392738694040938270018545856400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116892392738694040938270018545856399999999 rfl
  have hInt45 : (2 : Int) * 116892392738694040938270018545856400000000 ≤ (102303163724953900668626911282538079273641 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 73124705697473620129340696755901437820923 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G008082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 132 = 4 := rfl
  have he : (Nat.log2 q11EdgeS004G008082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G008082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 102303163724953900668626911282538079273641 : Int) - (Nat.log2 7305774546168377558641876159116025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G008082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS004G008082F01LogDown_exact : rdn (q11EdgeS004G008082F01LogArgument / pow2z q11EdgeS004G008082F01LogK) = q11EdgeS004G008082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G008082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G008082F01LogK]
  have hBridge8 : pow2z q11EdgeS004G008082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082F01LogArgument = N3.frac (102303163724953900668626911282538079273641) (7305774546168377558641876159116025000000) := rfl
  have hInt10 : (7305774546168377558641876159116025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (116892392738694040938270018545856400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (102303163724953900668626911282538079273641 : Int) * 1 * (116892392738694040938270018545856400000000 : Int) = (102303163724953900668626911282538079273641 : Int) * 7305774546168377558641876159116025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082F01LogArgument / pow2z q11EdgeS004G008082F01LogK) = N3.frac (102303163724953900668626911282538079273641) (116892392738694040938270018545856400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (116892392738694040938270018545856400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (962282621122 : Int) * 116892392738694040938270018545856400000000 ≤ (102303163724953900668626911282538079273641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45957129442144352608335842646662840252416 rfl
  have hInt18 : (102303163724953900668626911282538079273641 : Int) * 1099511627776 < ((962282621122 : Int)+1) * 116892392738694040938270018545856400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70935263296549688329934175899193559747583 rfl
  have hBridge19 : (rdn (q11EdgeS004G008082F01LogArgument / pow2z q11EdgeS004G008082F01LogK)) = N3.frac (962282621122) 1099511627776 := root129_rdn_cert (962282621122 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G008082F01LogDown = N3.frac (481141310561) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (962282621122 : Int) * 549755813888 = (481141310561 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G008082F01LogArgument / pow2z q11EdgeS004G008082F01LogK)) = q11EdgeS004G008082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G008082F01LogUp_exact : rup (q11EdgeS004G008082F01LogArgument / pow2z q11EdgeS004G008082F01LogK) = q11EdgeS004G008082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G008082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G008082F01LogK]
  have hBridge8 : pow2z q11EdgeS004G008082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082F01LogArgument = N3.frac (102303163724953900668626911282538079273641) (7305774546168377558641876159116025000000) := rfl
  have hInt10 : (7305774546168377558641876159116025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (116892392738694040938270018545856400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (102303163724953900668626911282538079273641 : Int) * 1 * (116892392738694040938270018545856400000000 : Int) = (102303163724953900668626911282538079273641 : Int) * 7305774546168377558641876159116025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082F01LogArgument / pow2z q11EdgeS004G008082F01LogK) = N3.frac (102303163724953900668626911282538079273641) (116892392738694040938270018545856400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (116892392738694040938270018545856400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((962282621123 : Int)-1) * 116892392738694040938270018545856400000000 < (102303163724953900668626911282538079273641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45957129442144352608335842646662840252415 rfl
  have hInt18 : (102303163724953900668626911282538079273641 : Int) * 1099511627776 ≤ (962282621123 : Int) * 116892392738694040938270018545856400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70935263296549688329934175899193559747584 rfl
  have hBridge19 : (rup (q11EdgeS004G008082F01LogArgument / pow2z q11EdgeS004G008082F01LogK)) = N3.frac (962282621123) 1099511627776 := root129_rup_cert (962282621123 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G008082F01LogUp = N3.frac (962282621123) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (962282621123 : Int) * 1099511627776 = (962282621123 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G008082F01LogArgument / pow2z q11EdgeS004G008082F01LogK)) = q11EdgeS004G008082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G008082F01LogY_exact : logCoordinate q11EdgeS004G008082F01LogDown = q11EdgeS004G008082F01LogY := by
  have hBridge1 : q11EdgeS004G008082F01LogDown = N3.frac (481141310561) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481141310561 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-68614503327 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G008082F01LogDown - (1 : Rat)) = N3.frac (-68614503327) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((481141310561 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1030897124449 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G008082F01LogDown + (1 : Rat)) = N3.frac (1030897124449) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1030897124449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1030897124449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-68614503327 : Int) * 549755813888 * (1030897124449 : Int) = (-68614503327 : Int) * 549755813888 * (1030897124449 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G008082F01LogDown - (1 : Rat)) / (q11EdgeS004G008082F01LogDown + (1 : Rat))) = N3.frac (-68614503327) (1030897124449) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G008082F01LogDown = ((q11EdgeS004G008082F01LogDown - (1 : Rat)) / (q11EdgeS004G008082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G008082F01LogDown = N3.frac (-68614503327) (1030897124449) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G008082F01LogY = N3.frac (-68614503327) (1030897124449) := rfl
  have hInt23 : (1030897124449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1030897124449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-68614503327 : Int) * 1030897124449 = (-68614503327 : Int) * 1030897124449 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G008082F01LogDown = q11EdgeS004G008082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G008082F01LogH0 : Rat := ((522704875025379062573978453216890491509028816326866200021748838547384479220519543373445149951301599235660296443354293685772 : Rat) / 521932104728436736885658832090777837550772816546542165745436622000264645852008986033130372893239313321283498129299086680385)
def q11EdgeS004G008082F01LogH1 : Rat := ((492424698207849003508943725852541040580473065519093659132743608535355752745385864176257295133090209 : Rat) / 1473345530527772378487833915444790484104623836743749843540678119677365502188093911401080174550433155)
def q11EdgeS004G008082F01LogH2 : Rat := ((92717024513478178414306456206226839365777763418661747041773510890506566752 : Rat) / 462117801798422509269143342621827313969625720957223239817603994094383208385)
def q11EdgeS004G008082F01LogH3 : Rat := ((12466748781491026852751378541096308239077301252535 : Rat) / 86966509205417105838839025921720798576034625174477)
def q11EdgeS004G008082F01LogH4 : Rat := ((11732609243770684975709972 : Rat) / 105212139238524482361806499)
def q11EdgeS004G008082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G008082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G008082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G008082F01LogP1 : Rat := ((4707950066810894068929 : Rat) / 1062748881197216993553601)
def q11EdgeS004G008082F01LogP2 : Rat := ((22164793831584701927324137389652229803207041 : Rat) / 1129435184485936439465441895087283098390060067201)
def q11EdgeS004G008082F01LogP3 : Rat := ((104350742600258890180402119128963781232025877052995024409912129089 : Rat) / 1200305978697201322776995695121629386934092781707073350175594789855540801)
def q11EdgeS004G008082F01LogP4 : Rat := ((491278085596655251904797577846936933596825415044062678757640445908503393430328711975681 : Rat) / 1275623835954781280076046680038779639917423235275973890511409627426290478084929793420848635974401)
def q11EdgeS004G008082F01LogP5 : Rat := ((2312912695907501228389559708271065660061418151390752325367489330719902456891468272687125730672881656585715649 : Rat) / 1355667804489446069832880083352669707924085237783226404533601615585102976238984379306832137385037177457879215920257368001)
def q11EdgeS004G008082F01LogP6 : Rat := ((10889077481225485525153685219567580121919205798659818894830869342156772528036206869304966305656062119832054511953259846276999969921 : Rat) / 1440734442496246315683560671951506916732873544745840447835517852925210747129592570243546951070529376346241054772355192673918234596922040175721601)
theorem q11EdgeS004G008082F01LogH6_exact : hsum (q11EdgeS004G008082F01LogY ^ 2) 6 0 = q11EdgeS004G008082F01LogH6 := by
  have hBridge1 : q11EdgeS004G008082F01LogY = N3.frac (-68614503327) (1030897124449) := rfl
  have hInt2 : (1030897124449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1030897124449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1062748881197216993553601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68614503327 : Int) * (-68614503327 : Int) * (1062748881197216993553601 : Int) = (4707950066810894068929 : Int) * 1030897124449 * 1030897124449 := rfl
  have hBridge6 : (q11EdgeS004G008082F01LogY * q11EdgeS004G008082F01LogY) = N3.frac (4707950066810894068929) (1062748881197216993553601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082F01LogY ^ 2) = (q11EdgeS004G008082F01LogY * q11EdgeS004G008082F01LogY) := pow_two q11EdgeS004G008082F01LogY
  have hBridge8 : (q11EdgeS004G008082F01LogY ^ 2) = N3.frac (4707950066810894068929) (1062748881197216993553601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G008082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G008082F01LogH5_exact : hsum (q11EdgeS004G008082F01LogY ^ 2) 5 1 = q11EdgeS004G008082F01LogH5 := by
  have hBridge1 : q11EdgeS004G008082F01LogY = N3.frac (-68614503327) (1030897124449) := rfl
  have hInt2 : (1030897124449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1030897124449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1062748881197216993553601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68614503327 : Int) * (-68614503327 : Int) * (1062748881197216993553601 : Int) = (4707950066810894068929 : Int) * 1030897124449 * 1030897124449 := rfl
  have hBridge6 : (q11EdgeS004G008082F01LogY * q11EdgeS004G008082F01LogY) = N3.frac (4707950066810894068929) (1062748881197216993553601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082F01LogY ^ 2) = (q11EdgeS004G008082F01LogY * q11EdgeS004G008082F01LogY) := pow_two q11EdgeS004G008082F01LogY
  have hBridge8 : (q11EdgeS004G008082F01LogY ^ 2) = N3.frac (4707950066810894068929) (1062748881197216993553601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G008082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1062748881197216993553601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4707950066810894068929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1062748881197216993553601 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G008082F01LogY ^ 2) * q11EdgeS004G008082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G008082F01LogY ^ 2) * q11EdgeS004G008082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G008082F01LogY ^ 2) * q11EdgeS004G008082F01LogH6)) = q11EdgeS004G008082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G008082F01LogY ^ 2) 5 0 q11EdgeS004G008082F01LogH6 q11EdgeS004G008082F01LogH5 q11EdgeS004G008082F01LogH6_exact hBridge32
theorem q11EdgeS004G008082F01LogH4_exact : hsum (q11EdgeS004G008082F01LogY ^ 2) 4 2 = q11EdgeS004G008082F01LogH4 := by
  have hBridge1 : q11EdgeS004G008082F01LogY = N3.frac (-68614503327) (1030897124449) := rfl
  have hInt2 : (1030897124449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1030897124449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1062748881197216993553601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68614503327 : Int) * (-68614503327 : Int) * (1062748881197216993553601 : Int) = (4707950066810894068929 : Int) * 1030897124449 * 1030897124449 := rfl
  have hBridge6 : (q11EdgeS004G008082F01LogY * q11EdgeS004G008082F01LogY) = N3.frac (4707950066810894068929) (1062748881197216993553601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082F01LogY ^ 2) = (q11EdgeS004G008082F01LogY * q11EdgeS004G008082F01LogY) := pow_two q11EdgeS004G008082F01LogY
  have hBridge8 : (q11EdgeS004G008082F01LogY ^ 2) = N3.frac (4707950066810894068929) (1062748881197216993553601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082F01LogH4 = N3.frac (11732609243770684975709972) (105212139238524482361806499) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G008082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1062748881197216993553601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11690237693169386929089611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4707950066810894068929 : Int) * (1 : Int) * (11690237693169386929089611 : Int) = (4707950066810894068929 : Int) * 1062748881197216993553601 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G008082F01LogY ^ 2) * q11EdgeS004G008082F01LogH5) = N3.frac (4707950066810894068929) (11690237693169386929089611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11690237693169386929089611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (105212139238524482361806499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11690237693169386929089611 + (4707950066810894068929 : Int) * 9) * (105212139238524482361806499 : Int) = (11732609243770684975709972 : Int) * 9 * 11690237693169386929089611 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G008082F01LogY ^ 2) * q11EdgeS004G008082F01LogH5)) = N3.frac (11732609243770684975709972) (105212139238524482361806499) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (105212139238524482361806499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (105212139238524482361806499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11732609243770684975709972 : Int) * 105212139238524482361806499 = (11732609243770684975709972 : Int) * 105212139238524482361806499 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G008082F01LogY ^ 2) * q11EdgeS004G008082F01LogH5)) = q11EdgeS004G008082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G008082F01LogY ^ 2) 4 1 q11EdgeS004G008082F01LogH5 q11EdgeS004G008082F01LogH4 q11EdgeS004G008082F01LogH5_exact hBridge32
theorem q11EdgeS004G008082F01LogH3_exact : hsum (q11EdgeS004G008082F01LogY ^ 2) 3 3 = q11EdgeS004G008082F01LogH3 := by
  have hBridge1 : q11EdgeS004G008082F01LogY = N3.frac (-68614503327) (1030897124449) := rfl
  have hInt2 : (1030897124449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1030897124449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1062748881197216993553601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68614503327 : Int) * (-68614503327 : Int) * (1062748881197216993553601 : Int) = (4707950066810894068929 : Int) * 1030897124449 * 1030897124449 := rfl
  have hBridge6 : (q11EdgeS004G008082F01LogY * q11EdgeS004G008082F01LogY) = N3.frac (4707950066810894068929) (1062748881197216993553601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082F01LogY ^ 2) = (q11EdgeS004G008082F01LogY * q11EdgeS004G008082F01LogY) := pow_two q11EdgeS004G008082F01LogY
  have hBridge8 : (q11EdgeS004G008082F01LogY ^ 2) = N3.frac (4707950066810894068929) (1062748881197216993553601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082F01LogH3 = N3.frac (12466748781491026852751378541096308239077301252535) (86966509205417105838839025921720798576034625174477) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G008082F01LogH4 = N3.frac (11732609243770684975709972) (105212139238524482361806499) := rfl
  have hInt19 : (1062748881197216993553601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (105212139238524482361806499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12423787029345300834119860845960114082290660739211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4707950066810894068929 : Int) * (11732609243770684975709972 : Int) * (12423787029345300834119860845960114082290660739211 : Int) = (6137393163675145518788242162313450969520073332 : Int) * 1062748881197216993553601 * 105212139238524482361806499 := rfl
  have hBridge23 : ((q11EdgeS004G008082F01LogY ^ 2) * q11EdgeS004G008082F01LogH4) = N3.frac (6137393163675145518788242162313450969520073332) (12423787029345300834119860845960114082290660739211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12423787029345300834119860845960114082290660739211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (86966509205417105838839025921720798576034625174477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12423787029345300834119860845960114082290660739211 + (6137393163675145518788242162313450969520073332 : Int) * 7) * (86966509205417105838839025921720798576034625174477 : Int) = (12466748781491026852751378541096308239077301252535 : Int) * 7 * 12423787029345300834119860845960114082290660739211 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G008082F01LogY ^ 2) * q11EdgeS004G008082F01LogH4)) = N3.frac (12466748781491026852751378541096308239077301252535) (86966509205417105838839025921720798576034625174477) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (86966509205417105838839025921720798576034625174477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (86966509205417105838839025921720798576034625174477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12466748781491026852751378541096308239077301252535 : Int) * 86966509205417105838839025921720798576034625174477 = (12466748781491026852751378541096308239077301252535 : Int) * 86966509205417105838839025921720798576034625174477 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G008082F01LogY ^ 2) * q11EdgeS004G008082F01LogH4)) = q11EdgeS004G008082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G008082F01LogY ^ 2) 3 2 q11EdgeS004G008082F01LogH4 q11EdgeS004G008082F01LogH3 q11EdgeS004G008082F01LogH4_exact hBridge32
theorem q11EdgeS004G008082F01LogH2_exact : hsum (q11EdgeS004G008082F01LogY ^ 2) 2 4 = q11EdgeS004G008082F01LogH2 := by
  have hBridge1 : q11EdgeS004G008082F01LogY = N3.frac (-68614503327) (1030897124449) := rfl
  have hInt2 : (1030897124449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1030897124449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1062748881197216993553601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68614503327 : Int) * (-68614503327 : Int) * (1062748881197216993553601 : Int) = (4707950066810894068929 : Int) * 1030897124449 * 1030897124449 := rfl
  have hBridge6 : (q11EdgeS004G008082F01LogY * q11EdgeS004G008082F01LogY) = N3.frac (4707950066810894068929) (1062748881197216993553601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082F01LogY ^ 2) = (q11EdgeS004G008082F01LogY * q11EdgeS004G008082F01LogY) := pow_two q11EdgeS004G008082F01LogY
  have hBridge8 : (q11EdgeS004G008082F01LogY ^ 2) = N3.frac (4707950066810894068929) (1062748881197216993553601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082F01LogH2 = N3.frac (92717024513478178414306456206226839365777763418661747041773510890506566752) (462117801798422509269143342621827313969625720957223239817603994094383208385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G008082F01LogH3 = N3.frac (12466748781491026852751378541096308239077301252535) (86966509205417105838839025921720798576034625174477) := rfl
  have hInt19 : (1062748881197216993553601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (86966509205417105838839025921720798576034625174477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (92423560359684501853828668524365462793925144191444647963520798818876641677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4707950066810894068929 : Int) * (12466748781491026852751378541096308239077301252535 : Int) * (92423560359684501853828668524365462793925144191444647963520798818876641677 : Int) = (58692830758735312095557536372275314370523845443419815650542414325985015 : Int) * 1062748881197216993553601 * 86966509205417105838839025921720798576034625174477 := rfl
  have hBridge23 : ((q11EdgeS004G008082F01LogY ^ 2) * q11EdgeS004G008082F01LogH3) = N3.frac (58692830758735312095557536372275314370523845443419815650542414325985015) (92423560359684501853828668524365462793925144191444647963520798818876641677) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (92423560359684501853828668524365462793925144191444647963520798818876641677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (462117801798422509269143342621827313969625720957223239817603994094383208385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 92423560359684501853828668524365462793925144191444647963520798818876641677 + (58692830758735312095557536372275314370523845443419815650542414325985015 : Int) * 5) * (462117801798422509269143342621827313969625720957223239817603994094383208385 : Int) = (92717024513478178414306456206226839365777763418661747041773510890506566752 : Int) * 5 * 92423560359684501853828668524365462793925144191444647963520798818876641677 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G008082F01LogY ^ 2) * q11EdgeS004G008082F01LogH3)) = N3.frac (92717024513478178414306456206226839365777763418661747041773510890506566752) (462117801798422509269143342621827313969625720957223239817603994094383208385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (462117801798422509269143342621827313969625720957223239817603994094383208385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (462117801798422509269143342621827313969625720957223239817603994094383208385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (92717024513478178414306456206226839365777763418661747041773510890506566752 : Int) * 462117801798422509269143342621827313969625720957223239817603994094383208385 = (92717024513478178414306456206226839365777763418661747041773510890506566752 : Int) * 462117801798422509269143342621827313969625720957223239817603994094383208385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G008082F01LogY ^ 2) * q11EdgeS004G008082F01LogH3)) = q11EdgeS004G008082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G008082F01LogY ^ 2) 2 3 q11EdgeS004G008082F01LogH3 q11EdgeS004G008082F01LogH2 q11EdgeS004G008082F01LogH3_exact hBridge32
theorem q11EdgeS004G008082F01LogH1_exact : hsum (q11EdgeS004G008082F01LogY ^ 2) 1 5 = q11EdgeS004G008082F01LogH1 := by
  have hBridge1 : q11EdgeS004G008082F01LogY = N3.frac (-68614503327) (1030897124449) := rfl
  have hInt2 : (1030897124449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1030897124449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1062748881197216993553601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68614503327 : Int) * (-68614503327 : Int) * (1062748881197216993553601 : Int) = (4707950066810894068929 : Int) * 1030897124449 * 1030897124449 := rfl
  have hBridge6 : (q11EdgeS004G008082F01LogY * q11EdgeS004G008082F01LogY) = N3.frac (4707950066810894068929) (1062748881197216993553601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082F01LogY ^ 2) = (q11EdgeS004G008082F01LogY * q11EdgeS004G008082F01LogY) := pow_two q11EdgeS004G008082F01LogY
  have hBridge8 : (q11EdgeS004G008082F01LogY ^ 2) = N3.frac (4707950066810894068929) (1062748881197216993553601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082F01LogH1 = N3.frac (492424698207849003508943725852541040580473065519093659132743608535355752745385864176257295133090209) (1473345530527772378487833915444790484104623836743749843540678119677365502188093911401080174550433155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G008082F01LogH2 = N3.frac (92717024513478178414306456206226839365777763418661747041773510890506566752) (462117801798422509269143342621827313969625720957223239817603994094383208385) := rfl
  have hInt19 : (1062748881197216993553601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (462117801798422509269143342621827313969625720957223239817603994094383208385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (491115176842590792829277971814930161368207945581249947846892706559121834062697970467026724850144385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4707950066810894068929 : Int) * (92717024513478178414306456206226839365777763418661747041773510890506566752 : Int) * (491115176842590792829277971814930161368207945581249947846892706559121834062697970467026724850144385 : Int) = (436507121752736893221918012536959737421706645947903761950300658744639560895964569743523427648608 : Int) * 1062748881197216993553601 * 462117801798422509269143342621827313969625720957223239817603994094383208385 := rfl
  have hBridge23 : ((q11EdgeS004G008082F01LogY ^ 2) * q11EdgeS004G008082F01LogH2) = N3.frac (436507121752736893221918012536959737421706645947903761950300658744639560895964569743523427648608) (491115176842590792829277971814930161368207945581249947846892706559121834062697970467026724850144385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (491115176842590792829277971814930161368207945581249947846892706559121834062697970467026724850144385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1473345530527772378487833915444790484104623836743749843540678119677365502188093911401080174550433155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 491115176842590792829277971814930161368207945581249947846892706559121834062697970467026724850144385 + (436507121752736893221918012536959737421706645947903761950300658744639560895964569743523427648608 : Int) * 3) * (1473345530527772378487833915444790484104623836743749843540678119677365502188093911401080174550433155 : Int) = (492424698207849003508943725852541040580473065519093659132743608535355752745385864176257295133090209 : Int) * 3 * 491115176842590792829277971814930161368207945581249947846892706559121834062697970467026724850144385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G008082F01LogY ^ 2) * q11EdgeS004G008082F01LogH2)) = N3.frac (492424698207849003508943725852541040580473065519093659132743608535355752745385864176257295133090209) (1473345530527772378487833915444790484104623836743749843540678119677365502188093911401080174550433155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1473345530527772378487833915444790484104623836743749843540678119677365502188093911401080174550433155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1473345530527772378487833915444790484104623836743749843540678119677365502188093911401080174550433155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (492424698207849003508943725852541040580473065519093659132743608535355752745385864176257295133090209 : Int) * 1473345530527772378487833915444790484104623836743749843540678119677365502188093911401080174550433155 = (492424698207849003508943725852541040580473065519093659132743608535355752745385864176257295133090209 : Int) * 1473345530527772378487833915444790484104623836743749843540678119677365502188093911401080174550433155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G008082F01LogY ^ 2) * q11EdgeS004G008082F01LogH2)) = q11EdgeS004G008082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G008082F01LogY ^ 2) 1 4 q11EdgeS004G008082F01LogH2 q11EdgeS004G008082F01LogH1 q11EdgeS004G008082F01LogH2_exact hBridge32
theorem q11EdgeS004G008082F01LogH0_exact : hsum (q11EdgeS004G008082F01LogY ^ 2) 0 6 = q11EdgeS004G008082F01LogH0 := by
  have hBridge1 : q11EdgeS004G008082F01LogY = N3.frac (-68614503327) (1030897124449) := rfl
  have hInt2 : (1030897124449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1030897124449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1062748881197216993553601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68614503327 : Int) * (-68614503327 : Int) * (1062748881197216993553601 : Int) = (4707950066810894068929 : Int) * 1030897124449 * 1030897124449 := rfl
  have hBridge6 : (q11EdgeS004G008082F01LogY * q11EdgeS004G008082F01LogY) = N3.frac (4707950066810894068929) (1062748881197216993553601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082F01LogY ^ 2) = (q11EdgeS004G008082F01LogY * q11EdgeS004G008082F01LogY) := pow_two q11EdgeS004G008082F01LogY
  have hBridge8 : (q11EdgeS004G008082F01LogY ^ 2) = N3.frac (4707950066810894068929) (1062748881197216993553601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082F01LogH0 = N3.frac (522704875025379062573978453216890491509028816326866200021748838547384479220519543373445149951301599235660296443354293685772) (521932104728436736885658832090777837550772816546542165745436622000264645852008986033130372893239313321283498129299086680385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G008082F01LogH1 = N3.frac (492424698207849003508943725852541040580473065519093659132743608535355752745385864176257295133090209) (1473345530527772378487833915444790484104623836743749843540678119677365502188093911401080174550433155) := rfl
  have hInt19 : (1062748881197216993553601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1473345530527772378487833915444790484104623836743749843540678119677365502188093911401080174550433155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (521932104728436736885658832090777837550772816546542165745436622000264645852008986033130372893239313321283498129299086680385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4707950066810894068929 : Int) * (492424698207849003508943725852541040580473065519093659132743608535355752745385864176257295133090209 : Int) * (521932104728436736885658832090777837550772816546542165745436622000264645852008986033130372893239313321283498129299086680385 : Int) = (772770296942325688319621126112653958255999780324034276312216547119833368510557340314777058062285914376798314055207005387 : Int) * 1062748881197216993553601 * 1473345530527772378487833915444790484104623836743749843540678119677365502188093911401080174550433155 := rfl
  have hBridge23 : ((q11EdgeS004G008082F01LogY ^ 2) * q11EdgeS004G008082F01LogH1) = N3.frac (772770296942325688319621126112653958255999780324034276312216547119833368510557340314777058062285914376798314055207005387) (521932104728436736885658832090777837550772816546542165745436622000264645852008986033130372893239313321283498129299086680385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (521932104728436736885658832090777837550772816546542165745436622000264645852008986033130372893239313321283498129299086680385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (521932104728436736885658832090777837550772816546542165745436622000264645852008986033130372893239313321283498129299086680385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 521932104728436736885658832090777837550772816546542165745436622000264645852008986033130372893239313321283498129299086680385 + (772770296942325688319621126112653958255999780324034276312216547119833368510557340314777058062285914376798314055207005387 : Int) * 1) * (521932104728436736885658832090777837550772816546542165745436622000264645852008986033130372893239313321283498129299086680385 : Int) = (522704875025379062573978453216890491509028816326866200021748838547384479220519543373445149951301599235660296443354293685772 : Int) * 1 * 521932104728436736885658832090777837550772816546542165745436622000264645852008986033130372893239313321283498129299086680385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G008082F01LogY ^ 2) * q11EdgeS004G008082F01LogH1)) = N3.frac (522704875025379062573978453216890491509028816326866200021748838547384479220519543373445149951301599235660296443354293685772) (521932104728436736885658832090777837550772816546542165745436622000264645852008986033130372893239313321283498129299086680385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (521932104728436736885658832090777837550772816546542165745436622000264645852008986033130372893239313321283498129299086680385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (521932104728436736885658832090777837550772816546542165745436622000264645852008986033130372893239313321283498129299086680385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (522704875025379062573978453216890491509028816326866200021748838547384479220519543373445149951301599235660296443354293685772 : Int) * 521932104728436736885658832090777837550772816546542165745436622000264645852008986033130372893239313321283498129299086680385 = (522704875025379062573978453216890491509028816326866200021748838547384479220519543373445149951301599235660296443354293685772 : Int) * 521932104728436736885658832090777837550772816546542165745436622000264645852008986033130372893239313321283498129299086680385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G008082F01LogY ^ 2) * q11EdgeS004G008082F01LogH1)) = q11EdgeS004G008082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G008082F01LogY ^ 2) 0 5 q11EdgeS004G008082F01LogH1 q11EdgeS004G008082F01LogH0 q11EdgeS004G008082F01LogH1_exact hBridge32
theorem q11EdgeS004G008082F01LogP0_exact : (q11EdgeS004G008082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G008082F01LogP0 := by
  have hBridge1 : q11EdgeS004G008082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G008082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G008082F01LogP1_exact : (q11EdgeS004G008082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G008082F01LogP1 := by
  have hBridge1 : q11EdgeS004G008082F01LogP1 = N3.frac (4707950066810894068929) (1062748881197216993553601) := rfl
  have hBridge2 : q11EdgeS004G008082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G008082F01LogY = N3.frac (-68614503327) (1030897124449) := rfl
  have hInt4 : (1030897124449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1030897124449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1062748881197216993553601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68614503327 : Int) * (-68614503327 : Int) * (1062748881197216993553601 : Int) = (4707950066810894068929 : Int) * 1030897124449 * 1030897124449 := rfl
  have hBridge8 : (q11EdgeS004G008082F01LogY * q11EdgeS004G008082F01LogY) = N3.frac (4707950066810894068929) (1062748881197216993553601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082F01LogY ^ 2) = (q11EdgeS004G008082F01LogY * q11EdgeS004G008082F01LogY) := pow_two q11EdgeS004G008082F01LogY
  have hBridge10 : (q11EdgeS004G008082F01LogY ^ 2) = N3.frac (4707950066810894068929) (1062748881197216993553601) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1062748881197216993553601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1062748881197216993553601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (4707950066810894068929 : Int) * (1062748881197216993553601 : Int) = (4707950066810894068929 : Int) * 1 * 1062748881197216993553601 := rfl
  have hBridge15 : (q11EdgeS004G008082F01LogP0 * (q11EdgeS004G008082F01LogY ^ 2)) = N3.frac (4707950066810894068929) (1062748881197216993553601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1062748881197216993553601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1062748881197216993553601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4707950066810894068929 : Int) * 1062748881197216993553601 = (4707950066810894068929 : Int) * 1062748881197216993553601 := rfl
  have hBridge19 : (q11EdgeS004G008082F01LogP0 * (q11EdgeS004G008082F01LogY ^ 2)) = q11EdgeS004G008082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082F01LogY ^ 2) 0 q11EdgeS004G008082F01LogP0 q11EdgeS004G008082F01LogP1 q11EdgeS004G008082F01LogP0_exact hBridge19
theorem q11EdgeS004G008082F01LogP2_exact : (q11EdgeS004G008082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G008082F01LogP2 := by
  have hBridge1 : q11EdgeS004G008082F01LogP2 = N3.frac (22164793831584701927324137389652229803207041) (1129435184485936439465441895087283098390060067201) := rfl
  have hBridge2 : q11EdgeS004G008082F01LogP1 = N3.frac (4707950066810894068929) (1062748881197216993553601) := rfl
  have hBridge3 : q11EdgeS004G008082F01LogY = N3.frac (-68614503327) (1030897124449) := rfl
  have hInt4 : (1030897124449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1030897124449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1062748881197216993553601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68614503327 : Int) * (-68614503327 : Int) * (1062748881197216993553601 : Int) = (4707950066810894068929 : Int) * 1030897124449 * 1030897124449 := rfl
  have hBridge8 : (q11EdgeS004G008082F01LogY * q11EdgeS004G008082F01LogY) = N3.frac (4707950066810894068929) (1062748881197216993553601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082F01LogY ^ 2) = (q11EdgeS004G008082F01LogY * q11EdgeS004G008082F01LogY) := pow_two q11EdgeS004G008082F01LogY
  have hBridge10 : (q11EdgeS004G008082F01LogY ^ 2) = N3.frac (4707950066810894068929) (1062748881197216993553601) := hBridge9.trans hBridge8
  have hInt11 : (1062748881197216993553601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1062748881197216993553601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1129435184485936439465441895087283098390060067201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4707950066810894068929 : Int) * (4707950066810894068929 : Int) * (1129435184485936439465441895087283098390060067201 : Int) = (22164793831584701927324137389652229803207041 : Int) * 1062748881197216993553601 * 1062748881197216993553601 := rfl
  have hBridge15 : (q11EdgeS004G008082F01LogP1 * (q11EdgeS004G008082F01LogY ^ 2)) = N3.frac (22164793831584701927324137389652229803207041) (1129435184485936439465441895087283098390060067201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1129435184485936439465441895087283098390060067201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1129435184485936439465441895087283098390060067201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22164793831584701927324137389652229803207041 : Int) * 1129435184485936439465441895087283098390060067201 = (22164793831584701927324137389652229803207041 : Int) * 1129435184485936439465441895087283098390060067201 := rfl
  have hBridge19 : (q11EdgeS004G008082F01LogP1 * (q11EdgeS004G008082F01LogY ^ 2)) = q11EdgeS004G008082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082F01LogY ^ 2) 1 q11EdgeS004G008082F01LogP1 q11EdgeS004G008082F01LogP2 q11EdgeS004G008082F01LogP1_exact hBridge19
theorem q11EdgeS004G008082F01LogP3_exact : (q11EdgeS004G008082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G008082F01LogP3 := by
  have hBridge1 : q11EdgeS004G008082F01LogP3 = N3.frac (104350742600258890180402119128963781232025877052995024409912129089) (1200305978697201322776995695121629386934092781707073350175594789855540801) := rfl
  have hBridge2 : q11EdgeS004G008082F01LogP2 = N3.frac (22164793831584701927324137389652229803207041) (1129435184485936439465441895087283098390060067201) := rfl
  have hBridge3 : q11EdgeS004G008082F01LogY = N3.frac (-68614503327) (1030897124449) := rfl
  have hInt4 : (1030897124449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1030897124449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1062748881197216993553601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68614503327 : Int) * (-68614503327 : Int) * (1062748881197216993553601 : Int) = (4707950066810894068929 : Int) * 1030897124449 * 1030897124449 := rfl
  have hBridge8 : (q11EdgeS004G008082F01LogY * q11EdgeS004G008082F01LogY) = N3.frac (4707950066810894068929) (1062748881197216993553601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082F01LogY ^ 2) = (q11EdgeS004G008082F01LogY * q11EdgeS004G008082F01LogY) := pow_two q11EdgeS004G008082F01LogY
  have hBridge10 : (q11EdgeS004G008082F01LogY ^ 2) = N3.frac (4707950066810894068929) (1062748881197216993553601) := hBridge9.trans hBridge8
  have hInt11 : (1129435184485936439465441895087283098390060067201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1062748881197216993553601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1200305978697201322776995695121629386934092781707073350175594789855540801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22164793831584701927324137389652229803207041 : Int) * (4707950066810894068929 : Int) * (1200305978697201322776995695121629386934092781707073350175594789855540801 : Int) = (104350742600258890180402119128963781232025877052995024409912129089 : Int) * 1129435184485936439465441895087283098390060067201 * 1062748881197216993553601 := rfl
  have hBridge15 : (q11EdgeS004G008082F01LogP2 * (q11EdgeS004G008082F01LogY ^ 2)) = N3.frac (104350742600258890180402119128963781232025877052995024409912129089) (1200305978697201322776995695121629386934092781707073350175594789855540801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1200305978697201322776995695121629386934092781707073350175594789855540801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1200305978697201322776995695121629386934092781707073350175594789855540801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (104350742600258890180402119128963781232025877052995024409912129089 : Int) * 1200305978697201322776995695121629386934092781707073350175594789855540801 = (104350742600258890180402119128963781232025877052995024409912129089 : Int) * 1200305978697201322776995695121629386934092781707073350175594789855540801 := rfl
  have hBridge19 : (q11EdgeS004G008082F01LogP2 * (q11EdgeS004G008082F01LogY ^ 2)) = q11EdgeS004G008082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082F01LogY ^ 2) 2 q11EdgeS004G008082F01LogP2 q11EdgeS004G008082F01LogP3 q11EdgeS004G008082F01LogP2_exact hBridge19
theorem q11EdgeS004G008082F01LogP4_exact : (q11EdgeS004G008082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G008082F01LogP4 := by
  have hBridge1 : q11EdgeS004G008082F01LogP4 = N3.frac (491278085596655251904797577846936933596825415044062678757640445908503393430328711975681) (1275623835954781280076046680038779639917423235275973890511409627426290478084929793420848635974401) := rfl
  have hBridge2 : q11EdgeS004G008082F01LogP3 = N3.frac (104350742600258890180402119128963781232025877052995024409912129089) (1200305978697201322776995695121629386934092781707073350175594789855540801) := rfl
  have hBridge3 : q11EdgeS004G008082F01LogY = N3.frac (-68614503327) (1030897124449) := rfl
  have hInt4 : (1030897124449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1030897124449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1062748881197216993553601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68614503327 : Int) * (-68614503327 : Int) * (1062748881197216993553601 : Int) = (4707950066810894068929 : Int) * 1030897124449 * 1030897124449 := rfl
  have hBridge8 : (q11EdgeS004G008082F01LogY * q11EdgeS004G008082F01LogY) = N3.frac (4707950066810894068929) (1062748881197216993553601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082F01LogY ^ 2) = (q11EdgeS004G008082F01LogY * q11EdgeS004G008082F01LogY) := pow_two q11EdgeS004G008082F01LogY
  have hBridge10 : (q11EdgeS004G008082F01LogY ^ 2) = N3.frac (4707950066810894068929) (1062748881197216993553601) := hBridge9.trans hBridge8
  have hInt11 : (1200305978697201322776995695121629386934092781707073350175594789855540801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1062748881197216993553601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1275623835954781280076046680038779639917423235275973890511409627426290478084929793420848635974401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (104350742600258890180402119128963781232025877052995024409912129089 : Int) * (4707950066810894068929 : Int) * (1275623835954781280076046680038779639917423235275973890511409627426290478084929793420848635974401 : Int) = (491278085596655251904797577846936933596825415044062678757640445908503393430328711975681 : Int) * 1200305978697201322776995695121629386934092781707073350175594789855540801 * 1062748881197216993553601 := rfl
  have hBridge15 : (q11EdgeS004G008082F01LogP3 * (q11EdgeS004G008082F01LogY ^ 2)) = N3.frac (491278085596655251904797577846936933596825415044062678757640445908503393430328711975681) (1275623835954781280076046680038779639917423235275973890511409627426290478084929793420848635974401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1275623835954781280076046680038779639917423235275973890511409627426290478084929793420848635974401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1275623835954781280076046680038779639917423235275973890511409627426290478084929793420848635974401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (491278085596655251904797577846936933596825415044062678757640445908503393430328711975681 : Int) * 1275623835954781280076046680038779639917423235275973890511409627426290478084929793420848635974401 = (491278085596655251904797577846936933596825415044062678757640445908503393430328711975681 : Int) * 1275623835954781280076046680038779639917423235275973890511409627426290478084929793420848635974401 := rfl
  have hBridge19 : (q11EdgeS004G008082F01LogP3 * (q11EdgeS004G008082F01LogY ^ 2)) = q11EdgeS004G008082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082F01LogY ^ 2) 3 q11EdgeS004G008082F01LogP3 q11EdgeS004G008082F01LogP4 q11EdgeS004G008082F01LogP3_exact hBridge19
theorem q11EdgeS004G008082F01LogP5_exact : (q11EdgeS004G008082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G008082F01LogP5 := by
  have hBridge1 : q11EdgeS004G008082F01LogP5 = N3.frac (2312912695907501228389559708271065660061418151390752325367489330719902456891468272687125730672881656585715649) (1355667804489446069832880083352669707924085237783226404533601615585102976238984379306832137385037177457879215920257368001) := rfl
  have hBridge2 : q11EdgeS004G008082F01LogP4 = N3.frac (491278085596655251904797577846936933596825415044062678757640445908503393430328711975681) (1275623835954781280076046680038779639917423235275973890511409627426290478084929793420848635974401) := rfl
  have hBridge3 : q11EdgeS004G008082F01LogY = N3.frac (-68614503327) (1030897124449) := rfl
  have hInt4 : (1030897124449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1030897124449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1062748881197216993553601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68614503327 : Int) * (-68614503327 : Int) * (1062748881197216993553601 : Int) = (4707950066810894068929 : Int) * 1030897124449 * 1030897124449 := rfl
  have hBridge8 : (q11EdgeS004G008082F01LogY * q11EdgeS004G008082F01LogY) = N3.frac (4707950066810894068929) (1062748881197216993553601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082F01LogY ^ 2) = (q11EdgeS004G008082F01LogY * q11EdgeS004G008082F01LogY) := pow_two q11EdgeS004G008082F01LogY
  have hBridge10 : (q11EdgeS004G008082F01LogY ^ 2) = N3.frac (4707950066810894068929) (1062748881197216993553601) := hBridge9.trans hBridge8
  have hInt11 : (1275623835954781280076046680038779639917423235275973890511409627426290478084929793420848635974401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1062748881197216993553601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1355667804489446069832880083352669707924085237783226404533601615585102976238984379306832137385037177457879215920257368001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (491278085596655251904797577846936933596825415044062678757640445908503393430328711975681 : Int) * (4707950066810894068929 : Int) * (1355667804489446069832880083352669707924085237783226404533601615585102976238984379306832137385037177457879215920257368001 : Int) = (2312912695907501228389559708271065660061418151390752325367489330719902456891468272687125730672881656585715649 : Int) * 1275623835954781280076046680038779639917423235275973890511409627426290478084929793420848635974401 * 1062748881197216993553601 := rfl
  have hBridge15 : (q11EdgeS004G008082F01LogP4 * (q11EdgeS004G008082F01LogY ^ 2)) = N3.frac (2312912695907501228389559708271065660061418151390752325367489330719902456891468272687125730672881656585715649) (1355667804489446069832880083352669707924085237783226404533601615585102976238984379306832137385037177457879215920257368001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1355667804489446069832880083352669707924085237783226404533601615585102976238984379306832137385037177457879215920257368001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1355667804489446069832880083352669707924085237783226404533601615585102976238984379306832137385037177457879215920257368001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2312912695907501228389559708271065660061418151390752325367489330719902456891468272687125730672881656585715649 : Int) * 1355667804489446069832880083352669707924085237783226404533601615585102976238984379306832137385037177457879215920257368001 = (2312912695907501228389559708271065660061418151390752325367489330719902456891468272687125730672881656585715649 : Int) * 1355667804489446069832880083352669707924085237783226404533601615585102976238984379306832137385037177457879215920257368001 := rfl
  have hBridge19 : (q11EdgeS004G008082F01LogP4 * (q11EdgeS004G008082F01LogY ^ 2)) = q11EdgeS004G008082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082F01LogY ^ 2) 4 q11EdgeS004G008082F01LogP4 q11EdgeS004G008082F01LogP5 q11EdgeS004G008082F01LogP4_exact hBridge19
theorem q11EdgeS004G008082F01LogP6_exact : (q11EdgeS004G008082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G008082F01LogP6 := by
  have hBridge1 : q11EdgeS004G008082F01LogP6 = N3.frac (10889077481225485525153685219567580121919205798659818894830869342156772528036206869304966305656062119832054511953259846276999969921) (1440734442496246315683560671951506916732873544745840447835517852925210747129592570243546951070529376346241054772355192673918234596922040175721601) := rfl
  have hBridge2 : q11EdgeS004G008082F01LogP5 = N3.frac (2312912695907501228389559708271065660061418151390752325367489330719902456891468272687125730672881656585715649) (1355667804489446069832880083352669707924085237783226404533601615585102976238984379306832137385037177457879215920257368001) := rfl
  have hBridge3 : q11EdgeS004G008082F01LogY = N3.frac (-68614503327) (1030897124449) := rfl
  have hInt4 : (1030897124449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1030897124449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1062748881197216993553601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68614503327 : Int) * (-68614503327 : Int) * (1062748881197216993553601 : Int) = (4707950066810894068929 : Int) * 1030897124449 * 1030897124449 := rfl
  have hBridge8 : (q11EdgeS004G008082F01LogY * q11EdgeS004G008082F01LogY) = N3.frac (4707950066810894068929) (1062748881197216993553601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082F01LogY ^ 2) = (q11EdgeS004G008082F01LogY * q11EdgeS004G008082F01LogY) := pow_two q11EdgeS004G008082F01LogY
  have hBridge10 : (q11EdgeS004G008082F01LogY ^ 2) = N3.frac (4707950066810894068929) (1062748881197216993553601) := hBridge9.trans hBridge8
  have hInt11 : (1355667804489446069832880083352669707924085237783226404533601615585102976238984379306832137385037177457879215920257368001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1062748881197216993553601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1440734442496246315683560671951506916732873544745840447835517852925210747129592570243546951070529376346241054772355192673918234596922040175721601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2312912695907501228389559708271065660061418151390752325367489330719902456891468272687125730672881656585715649 : Int) * (4707950066810894068929 : Int) * (1440734442496246315683560671951506916732873544745840447835517852925210747129592570243546951070529376346241054772355192673918234596922040175721601 : Int) = (10889077481225485525153685219567580121919205798659818894830869342156772528036206869304966305656062119832054511953259846276999969921 : Int) * 1355667804489446069832880083352669707924085237783226404533601615585102976238984379306832137385037177457879215920257368001 * 1062748881197216993553601 := rfl
  have hBridge15 : (q11EdgeS004G008082F01LogP5 * (q11EdgeS004G008082F01LogY ^ 2)) = N3.frac (10889077481225485525153685219567580121919205798659818894830869342156772528036206869304966305656062119832054511953259846276999969921) (1440734442496246315683560671951506916732873544745840447835517852925210747129592570243546951070529376346241054772355192673918234596922040175721601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1440734442496246315683560671951506916732873544745840447835517852925210747129592570243546951070529376346241054772355192673918234596922040175721601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1440734442496246315683560671951506916732873544745840447835517852925210747129592570243546951070529376346241054772355192673918234596922040175721601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10889077481225485525153685219567580121919205798659818894830869342156772528036206869304966305656062119832054511953259846276999969921 : Int) * 1440734442496246315683560671951506916732873544745840447835517852925210747129592570243546951070529376346241054772355192673918234596922040175721601 = (10889077481225485525153685219567580121919205798659818894830869342156772528036206869304966305656062119832054511953259846276999969921 : Int) * 1440734442496246315683560671951506916732873544745840447835517852925210747129592570243546951070529376346241054772355192673918234596922040175721601 := rfl
  have hBridge19 : (q11EdgeS004G008082F01LogP5 * (q11EdgeS004G008082F01LogY ^ 2)) = q11EdgeS004G008082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082F01LogY ^ 2) 5 q11EdgeS004G008082F01LogP5 q11EdgeS004G008082F01LogP6 q11EdgeS004G008082F01LogP5_exact hBridge19
def q11EdgeS004G008082F01LogPositive : QI := ⟨((2901914133323 : Rat) / 1099511627776), ((2901914133325 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G008082F01LogPositive_exact : logPos q11EdgeS004G008082F01LogArgument q11EdgeS004G008082F01LogK = q11EdgeS004G008082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G008082F01LogArgument q11EdgeS004G008082F01LogK q11EdgeS004G008082F01LogDown q11EdgeS004G008082F01LogUp q11EdgeS004G008082F01LogY q11EdgeS004G008082F01LogH0 q11EdgeS004G008082F01LogP6 q11EdgeS004G008082F01LogPositive
    q11EdgeS004G008082F01LogDown_exact q11EdgeS004G008082F01LogUp_exact q11EdgeS004G008082F01LogY_exact q11EdgeS004G008082F01LogH0_exact q11EdgeS004G008082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082F01LogDown = N3.frac (481141310561) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G008082F01LogUp = N3.frac (962282621123) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G008082F01LogY = N3.frac (-68614503327) (1030897124449) := rfl
  have hBridge7 : q11EdgeS004G008082F01LogH0 = N3.frac (522704875025379062573978453216890491509028816326866200021748838547384479220519543373445149951301599235660296443354293685772) (521932104728436736885658832090777837550772816546542165745436622000264645852008986033130372893239313321283498129299086680385) := rfl
  have hBridge8 : q11EdgeS004G008082F01LogP6 = N3.frac (10889077481225485525153685219567580121919205798659818894830869342156772528036206869304966305656062119832054511953259846276999969921) (1440734442496246315683560671951506916732873544745840447835517852925210747129592570243546951070529376346241054772355192673918234596922040175721601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (481141310561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 481141310560 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G008082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1030897124449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1030897124448 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-68614503327 : Int) * 1 < (0 : Int) * 1030897124449 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68614503326 rfl
  have hBridge16 : q11EdgeS004G008082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G008082F01LogY) = N3.frac (68614503327) (1030897124449) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-68614503327) (1030897124449))
  have hInt18 : (1030897124449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (521932104728436736885658832090777837550772816546542165745436622000264645852008986033130372893239313321283498129299086680385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (538058305922159748094438501709242595262790149615506925441099362164048993925833419311262304861563504575710497891410099254690893632232865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-68614503327 : Int) * (522704875025379062573978453216890491509028816326866200021748838547384479220519543373445149951301599235660296443354293685772 : Int) * (538058305922159748094438501709242595262790149615506925441099362164048993925833419311262304861563504575710497891410099254690893632232865 : Int) = (-35865135386467990898418385761876646482240922968398632800876133154867898196624500575465773044785597468735634067354339451142137986563444 : Int) * 1030897124449 * 521932104728436736885658832090777837550772816546542165745436622000264645852008986033130372893239313321283498129299086680385 := rfl
  have hBridge22 : (q11EdgeS004G008082F01LogY * q11EdgeS004G008082F01LogH0) = N3.frac (-35865135386467990898418385761876646482240922968398632800876133154867898196624500575465773044785597468735634067354339451142137986563444) (538058305922159748094438501709242595262790149615506925441099362164048993925833419311262304861563504575710497891410099254690893632232865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (538058305922159748094438501709242595262790149615506925441099362164048993925833419311262304861563504575710497891410099254690893632232865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (538058305922159748094438501709242595262790149615506925441099362164048993925833419311262304861563504575710497891410099254690893632232865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-35865135386467990898418385761876646482240922968398632800876133154867898196624500575465773044785597468735634067354339451142137986563444 : Int) * (538058305922159748094438501709242595262790149615506925441099362164048993925833419311262304861563504575710497891410099254690893632232865 : Int) = (-71730270772935981796836771523753292964481845936797265601752266309735796393249001150931546089571194937471268134708678902284275973126888 : Int) * 1 * 538058305922159748094438501709242595262790149615506925441099362164048993925833419311262304861563504575710497891410099254690893632232865 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G008082F01LogY * q11EdgeS004G008082F01LogH0)) = N3.frac (-71730270772935981796836771523753292964481845936797265601752266309735796393249001150931546089571194937471268134708678902284275973126888) (538058305922159748094438501709242595262790149615506925441099362164048993925833419311262304861563504575710497891410099254690893632232865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1030897124449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1440734442496246315683560671951506916732873544745840447835517852925210747129592570243546951070529376346241054772355192673918234596922040175721601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1485248993864013472314593386536234689632253419147232450227389740709402262273207861417027595456930036263521221555009676426795659367713517803381849134474522849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (68614503327 : Int) * (10889077481225485525153685219567580121919205798659818894830869342156772528036206869304966305656062119832054511953259846276999969921 : Int) * (1485248993864013472314593386536234689632253419147232450227389740709402262273207861417027595456930036263521221555009676426795659367713517803381849134474522849 : Int) = (747148643063506856602847876684330451776764411897341835700590147579718169980522517010385864757060773238935176991662308990868722999723354427167 : Int) * 1030897124449 * 1440734442496246315683560671951506916732873544745840447835517852925210747129592570243546951070529376346241054772355192673918234596922040175721601 := rfl
  have hBridge32 : ((-q11EdgeS004G008082F01LogY) * q11EdgeS004G008082F01LogP6) = N3.frac (747148643063506856602847876684330451776764411897341835700590147579718169980522517010385864757060773238935176991662308990868722999723354427167) (1485248993864013472314593386536234689632253419147232450227389740709402262273207861417027595456930036263521221555009676426795659367713517803381849134474522849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1030897124449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1030897124449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1062748881197216993553601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-68614503327 : Int) * (-68614503327 : Int) * (1062748881197216993553601 : Int) = (4707950066810894068929 : Int) * 1030897124449 * 1030897124449 := rfl
  have hBridge37 : (q11EdgeS004G008082F01LogY * q11EdgeS004G008082F01LogY) = N3.frac (4707950066810894068929) (1062748881197216993553601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G008082F01LogY ^ 2) = (q11EdgeS004G008082F01LogY * q11EdgeS004G008082F01LogY) := pow_two q11EdgeS004G008082F01LogY
  have hBridge39 : (q11EdgeS004G008082F01LogY ^ 2) = N3.frac (4707950066810894068929) (1062748881197216993553601) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1062748881197216993553601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1062748881197216993553601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1062748881197216993553601 - (4707950066810894068929 : Int) * 1) * (1062748881197216993553601 : Int) = (1058040931130406099484672 : Int) * 1 * 1062748881197216993553601 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G008082F01LogY ^ 2)) = N3.frac (1058040931130406099484672) (1062748881197216993553601) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1485248993864013472314593386536234689632253419147232450227389740709402262273207861417027595456930036263521221555009676426795659367713517803381849134474522849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1062748881197216993553601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1478669379221638437338193334863416999554372821169087298256727247418860173822058372261085541145893494659950261480134652964469699488057648334468281513675849728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1058040931130406099484672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (747148643063506856602847876684330451776764411897341835700590147579718169980522517010385864757060773238935176991662308990868722999723354427167 : Int) * 1062748881197216993553601 * (1478669379221638437338193334863416999554372821169087298256727247418860173822058372261085541145893494659950261480134652964469699488057648334468281513675849728 : Int) = (747148643063506856602847876684330451776764411897341835700590147579718169980522517010385864757060773238935176991662308990868722999723354427167 : Int) * 1485248993864013472314593386536234689632253419147232450227389740709402262273207861417027595456930036263521221555009676426795659367713517803381849134474522849 * (1058040931130406099484672 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G008082F01LogY) * q11EdgeS004G008082F01LogP6) / ((1 : Rat) - (q11EdgeS004G008082F01LogY ^ 2))) = N3.frac (747148643063506856602847876684330451776764411897341835700590147579718169980522517010385864757060773238935176991662308990868722999723354427167) (1478669379221638437338193334863416999554372821169087298256727247418860173822058372261085541145893494659950261480134652964469699488057648334468281513675849728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1478669379221638437338193334863416999554372821169087298256727247418860173822058372261085541145893494659950261480134652964469699488057648334468281513675849728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (739334689610819218669096667431708499777186410584543649128363623709430086911029186130542770572946747329975130740067326482234849744028824167234140756837924864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (747148643063506856602847876684330451776764411897341835700590147579718169980522517010385864757060773238935176991662308990868722999723354427167 : Int) * (739334689610819218669096667431708499777186410584543649128363623709430086911029186130542770572946747329975130740067326482234849744028824167234140756837924864 : Int) = (747148643063506856602847876684330451776764411897341835700590147579718169980522517010385864757060773238935176991662308990868722999723354427167 : Int) * 1 * 1478669379221638437338193334863416999554372821169087298256727247418860173822058372261085541145893494659950261480134652964469699488057648334468281513675849728 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G008082F01LogY) * q11EdgeS004G008082F01LogP6) / ((1 : Rat) - (q11EdgeS004G008082F01LogY ^ 2)))) = N3.frac (747148643063506856602847876684330451776764411897341835700590147579718169980522517010385864757060773238935176991662308990868722999723354427167) (739334689610819218669096667431708499777186410584543649128363623709430086911029186130542770572946747329975130740067326482234849744028824167234140756837924864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS004G008082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS004G008082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G008082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G008082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((962282621123 : Int) * 549755813888 - (481141310561 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G008082F01LogUp - q11EdgeS004G008082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (962282621122 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (481141310561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (962282621122 : Int) = (1 : Int) * 1099511627776 * (481141310561 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G008082F01LogUp - q11EdgeS004G008082F01LogDown) / q11EdgeS004G008082F01LogDown) = N3.frac (1) (962282621122) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (538058305922159748094438501709242595262790149615506925441099362164048993925833419311262304861563504575710497891410099254690893632232865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (739334689610819218669096667431708499777186410584543649128363623709430086911029186130542770572946747329975130740067326482234849744028824167234140756837924864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (284643855500165399187602216961207772414216768075049304914419995128130583460746236660258966670584497722040425334925920695660417151451097304385144191382601072640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-71730270772935981796836771523753292964481845936797265601752266309735796393249001150931546089571194937471268134708678902284275973126888 : Int) * 739334689610819218669096667431708499777186410584543649128363623709430086911029186130542770572946747329975130740067326482234849744028824167234140756837924864 - (747148643063506856602847876684330451776764411897341835700590147579718169980522517010385864757060773238935176991662308990868722999723354427167 : Int) * 538058305922159748094438501709242595262790149615506925441099362164048993925833419311262304861563504575710497891410099254690893632232865) * (284643855500165399187602216961207772414216768075049304914419995128130583460746236660258966670584497722040425334925920695660417151451097304385144191382601072640 : Int) = (-37946781239416957957328669728613364489462296821939096628373740612898545380973748510358354814732843753472214340341012607201818371861022984596134343760087989663 : Int) * 538058305922159748094438501709242595262790149615506925441099362164048993925833419311262304861563504575710497891410099254690893632232865 * 739334689610819218669096667431708499777186410584543649128363623709430086911029186130542770572946747329975130740067326482234849744028824167234140756837924864 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G008082F01LogY * q11EdgeS004G008082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G008082F01LogY) * q11EdgeS004G008082F01LogP6) / ((1 : Rat) - (q11EdgeS004G008082F01LogY ^ 2))))) = N3.frac (-37946781239416957957328669728613364489462296821939096628373740612898545380973748510358354814732843753472214340341012607201818371861022984596134343760087989663) (284643855500165399187602216961207772414216768075049304914419995128130583460746236660258966670584497722040425334925920695660417151451097304385144191382601072640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G008082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (284643855500165399187602216961207772414216768075049304914419995128130583460746236660258966670584497722040425334925920695660417151451097304385144191382601072640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (27145753431335964125404569336052682153150250251297884456102370751202638956141112962747475306566667339519541295521347112241784777779683809698595446718464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-37946781239416957957328669728613364489462296821939096628373740612898545380973748510358354814732843753472214340341012607201818371861022984596134343760087989663 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 284643855500165399187602216961207772414216768075049304914419995128130583460746236660258966670584497722040425334925920695660417151451097304385144191382601072640) * (27145753431335964125404569336052682153150250251297884456102370751202638956141112962747475306566667339519541295521347112241784777779683809698595446718464000000000000000000000 : Int) = (71645122754592089932562466415037246523776711313229982450405172852816962863708560800853662976910949100147177875911965145892174649769547054031261129325226757938969412937042577 : Int) * 284643855500165399187602216961207772414216768075049304914419995128130583460746236660258966670584497722040425334925920695660417151451097304385144191382601072640 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G008082F01LogY * q11EdgeS004G008082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G008082F01LogY) * q11EdgeS004G008082F01LogP6) / ((1 : Rat) - (q11EdgeS004G008082F01LogY ^ 2))))) + ((q11EdgeS004G008082F01LogK : Rat) * L2.lo)) = N3.frac (71645122754592089932562466415037246523776711313229982450405172852816962863708560800853662976910949100147177875911965145892174649769547054031261129325226757938969412937042577) (27145753431335964125404569336052682153150250251297884456102370751202638956141112962747475306566667339519541295521347112241784777779683809698595446718464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (538058305922159748094438501709242595262790149615506925441099362164048993925833419311262304861563504575710497891410099254690893632232865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (739334689610819218669096667431708499777186410584543649128363623709430086911029186130542770572946747329975130740067326482234849744028824167234140756837924864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (284643855500165399187602216961207772414216768075049304914419995128130583460746236660258966670584497722040425334925920695660417151451097304385144191382601072640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-71730270772935981796836771523753292964481845936797265601752266309735796393249001150931546089571194937471268134708678902284275973126888 : Int) * 739334689610819218669096667431708499777186410584543649128363623709430086911029186130542770572946747329975130740067326482234849744028824167234140756837924864 + (747148643063506856602847876684330451776764411897341835700590147579718169980522517010385864757060773238935176991662308990868722999723354427167 : Int) * 538058305922159748094438501709242595262790149615506925441099362164048993925833419311262304861563504575710497891410099254690893632232865) * (284643855500165399187602216961207772414216768075049304914419995128130583460746236660258966670584497722040425334925920695660417151451097304385144191382601072640 : Int) = (-37946781239416382652873510828333780296597249887491228519776579659685055926560112127367469812394745756356351403545618627115534791883100015679424556777179071073 : Int) * 538058305922159748094438501709242595262790149615506925441099362164048993925833419311262304861563504575710497891410099254690893632232865 * 739334689610819218669096667431708499777186410584543649128363623709430086911029186130542770572946747329975130740067326482234849744028824167234140756837924864 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G008082F01LogY * q11EdgeS004G008082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G008082F01LogY) * q11EdgeS004G008082F01LogP6) / ((1 : Rat) - (q11EdgeS004G008082F01LogY ^ 2))))) = N3.frac (-37946781239416382652873510828333780296597249887491228519776579659685055926560112127367469812394745756356351403545618627115534791883100015679424556777179071073) (284643855500165399187602216961207772414216768075049304914419995128130583460746236660258966670584497722040425334925920695660417151451097304385144191382601072640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (284643855500165399187602216961207772414216768075049304914419995128130583460746236660258966670584497722040425334925920695660417151451097304385144191382601072640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (962282621122 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (284643855500165399187602216961207772414216768075049304914419995128130583460746236660258966670584497722040425334925920695660417151451097304385144191382601072640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-37946781239416382652873510828333780296597249887491228519776579659685055926560112127367469812394745756356351403545618627115534791883100015679424556777179071073 : Int) * 962282621122 + (1 : Int) * 284643855500165399187602216961207772414216768075049304914419995128130583460746236660258966670584497722040425334925920695660417151451097304385144191382601072640) * (284643855500165399187602216961207772414216768075049304914419995128130583460746236660258966670584497722040425334925920695660417151451097304385144191382601072640 : Int) = (-37946781239120581970982075405645369201003721945400495947832957359623483813308137699738265692652572771542527779919401290231376924923354561248774341528362041953 : Int) * 284643855500165399187602216961207772414216768075049304914419995128130583460746236660258966670584497722040425334925920695660417151451097304385144191382601072640 * 962282621122 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G008082F01LogY * q11EdgeS004G008082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G008082F01LogY) * q11EdgeS004G008082F01LogP6) / ((1 : Rat) - (q11EdgeS004G008082F01LogY ^ 2))))) + ((q11EdgeS004G008082F01LogUp - q11EdgeS004G008082F01LogDown) / q11EdgeS004G008082F01LogDown)) = N3.frac (-37946781239120581970982075405645369201003721945400495947832957359623483813308137699738265692652572771542527779919401290231376924923354561248774341528362041953) (284643855500165399187602216961207772414216768075049304914419995128130583460746236660258966670584497722040425334925920695660417151451097304385144191382601072640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G008082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (284643855500165399187602216961207772414216768075049304914419995128130583460746236660258966670584497722040425334925920695660417151451097304385144191382601072640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (27145753431335964125404569336052682153150250251297884456102370751202638956141112962747475306566667339519541295521347112241784777779683809698595446718464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-37946781239120581970982075405645369201003721945400495947832957359623483813308137699738265692652572771542527779919401290231376924923354561248774341528362041953 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 284643855500165399187602216961207772414216768075049304914419995128130583460746236660258966670584497722040425334925920695660417151451097304385144191382601072640) * (27145753431335964125404569336052682153150250251297884456102370751202638956141112962747475306566667339519541295521347112241784777779683809698595446718464000000000000000000000 : Int) = (71645122754620354549288881071196519374310099808139596228538341104386258631237408570698920874852848965161323004839572616200345268616189749089130246188241964936606262985635183 : Int) * 284643855500165399187602216961207772414216768075049304914419995128130583460746236660258966670584497722040425334925920695660417151451097304385144191382601072640 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G008082F01LogY * q11EdgeS004G008082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G008082F01LogY) * q11EdgeS004G008082F01LogP6) / ((1 : Rat) - (q11EdgeS004G008082F01LogY ^ 2))))) + ((q11EdgeS004G008082F01LogUp - q11EdgeS004G008082F01LogDown) / q11EdgeS004G008082F01LogDown)) + ((q11EdgeS004G008082F01LogK : Rat) * L2.hi)) = N3.frac (71645122754620354549288881071196519374310099808139596228538341104386258631237408570698920874852848965161323004839572616200345268616189749089130246188241964936606262985635183) (27145753431335964125404569336052682153150250251297884456102370751202638956141112962747475306566667339519541295521347112241784777779683809698595446718464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (27145753431335964125404569336052682153150250251297884456102370751202638956141112962747475306566667339519541295521347112241784777779683809698595446718464000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2901914133323 : Int) * 27145753431335964125404569336052682153150250251297884456102370751202638956141112962747475306566667339519541295521347112241784777779683809698595446718464000000000000000000000 ≤ (71645122754592089932562466415037246523776711313229982450405172852816962863708560800853662976910949100147177875911965145892174649769547054031261129325226757938969412937042577 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17728055631519003223553460698131330973869280959200337089594018900026890432896560953709366017606121701240311368314591911372093793662879480090638180011518082282796844687818752 rfl
  have hInt115 : (71645122754592089932562466415037246523776711313229982450405172852816962863708560800853662976910949100147177875911965145892174649769547054031261129325226757938969412937042577 : Int) * 1099511627776 < ((2901914133323 : Int)+1) * 27145753431335964125404569336052682153150250251297884456102370751202638956141112962747475306566667339519541295521347112241784777779683809698595446718464000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9417697799816960901851108637921351179280969292097547366508351851175748523244552009038109288960545638279229927206755200869690984116804329607957266706945917717203155312181247 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G008082F01LogY * q11EdgeS004G008082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G008082F01LogY) * q11EdgeS004G008082F01LogP6) / ((1 : Rat) - (q11EdgeS004G008082F01LogY ^ 2))))) + ((q11EdgeS004G008082F01LogK : Rat) * L2.lo))) = N3.frac (2901914133323) 1099511627776 := root129_rdn_cert (2901914133323 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (27145753431335964125404569336052682153150250251297884456102370751202638956141112962747475306566667339519541295521347112241784777779683809698595446718464000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2901914133325 : Int)-1) * 27145753431335964125404569336052682153150250251297884456102370751202638956141112962747475306566667339519541295521347112241784777779683809698595446718464000000000000000000000 < (71645122754620354549288881071196519374310099808139596228538341104386258631237408570698920874852848965161323004839572616200345268616189749089130246188241964936606262985635183 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21659576945507974148174327568568182695779165894579591412531903966454947937022366991580291566736838334015845016507510279939682371620458870405463790706332864532077765625643007 rfl
  have hInt119 : (71645122754620354549288881071196519374310099808139596228538341104386258631237408570698920874852848965161323004839572616200345268616189749089130246188241964936606262985635183 : Int) * 1099511627776 ≤ (2901914133325 : Int) * 27145753431335964125404569336052682153150250251297884456102370751202638956141112962747475306566667339519541295521347112241784777779683809698595446718464000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5486176485827989977230241767484499457371084356718293043570466784747691019118745971167183739829829005503696279013836832302102406159224939293131656012131135467922234374356992 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G008082F01LogY * q11EdgeS004G008082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G008082F01LogY) * q11EdgeS004G008082F01LogP6) / ((1 : Rat) - (q11EdgeS004G008082F01LogY ^ 2))))) + ((q11EdgeS004G008082F01LogUp - q11EdgeS004G008082F01LogDown) / q11EdgeS004G008082F01LogDown)) + ((q11EdgeS004G008082F01LogK : Rat) * L2.hi))) = N3.frac (2901914133325) 1099511627776 := root129_rup_cert (2901914133325 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G008082F01LogPositive.lo = N3.frac (2901914133323) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G008082F01LogPositive.hi = N3.frac (2901914133325) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2901914133323 : Int) * 1099511627776 = (2901914133323 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G008082F01LogY * q11EdgeS004G008082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G008082F01LogY) * q11EdgeS004G008082F01LogP6) / ((1 : Rat) - (q11EdgeS004G008082F01LogY ^ 2))))) + ((q11EdgeS004G008082F01LogK : Rat) * L2.lo))) = q11EdgeS004G008082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2901914133325 : Int) * 1099511627776 = (2901914133325 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G008082F01LogY * q11EdgeS004G008082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G008082F01LogY) * q11EdgeS004G008082F01LogP6) / ((1 : Rat) - (q11EdgeS004G008082F01LogY ^ 2))))) + ((q11EdgeS004G008082F01LogUp - q11EdgeS004G008082F01LogDown) / q11EdgeS004G008082F01LogDown)) + ((q11EdgeS004G008082F01LogK : Rat) * L2.hi))) = q11EdgeS004G008082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G008082F01LogValue : QI := ⟨((2901914133323 : Rat) / 1099511627776), ((2901914133325 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G008082F01LogValue_exact : logI q11EdgeS004G008082F01LogArgument = q11EdgeS004G008082F01LogValue := by
  refine q11LogI082_exact q11EdgeS004G008082F01LogArgument q11EdgeS004G008082F01LogK q11EdgeS004G008082F01LogPositive q11EdgeS004G008082F01LogValue q11EdgeS004G008082F01LogK_exact q11EdgeS004G008082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082F01LogArgument = N3.frac (102303163724953900668626911282538079273641) (7305774546168377558641876159116025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7305774546168377558641876159116025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7305774546168377558641876159116024999999 rfl
  have hInt7 : (0 : Int) * 7305774546168377558641876159116025000000 < (102303163724953900668626911282538079273641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102303163724953900668626911282538079273640 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G008082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G008082F01LogPositive.lo = N3.frac (2901914133323) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G008082F01LogPositive.hi = N3.frac (2901914133325) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G008082F01LogValue.lo = N3.frac (2901914133323) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G008082F01LogValue.hi = N3.frac (2901914133325) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2901914133323 : Int) * 1099511627776 = (2901914133323 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G008082F01LogPositive.lo = q11EdgeS004G008082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2901914133325 : Int) * 1099511627776 = (2901914133325 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G008082F01LogPositive.hi = q11EdgeS004G008082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G008082F01AtanMagnitude : Rat := ((315106942295557391629 : Rat) / 54870562618750000000)
def q11EdgeS004G008082F01AtanReduced : Rat := ((54870562618750000000 : Rat) / 315106942295557391629)
def q11EdgeS004G008082F01AtanRatio : Rat := ((-95624691820557391629 : Rat) / 1315298331800979566516)
def q11EdgeS004G008082F01AtanDown : Rat := ((-39968293891 : Rat) / 549755813888)
def q11EdgeS004G008082F01AtanUp : Rat := ((-79936587781 : Rat) / 1099511627776)
def q11EdgeS004G008082F01AtanIndex : Nat := 1
theorem q11EdgeS004G008082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G008082F01AtanArgument = q11EdgeS004G008082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS004G008082F01AtanArgument = N3.frac (315106942295557391629) (54870562618750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (54870562618750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54870562618749999999 rfl
  have hInt5 : (0 : Int) * 54870562618750000000 ≤ (315106942295557391629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 315106942295557391629 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G008082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G008082F01AtanMagnitude = N3.frac (315106942295557391629) (54870562618750000000) := rfl
  have hInt8 : (54870562618750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (54870562618750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (315106942295557391629 : Int) * 54870562618750000000 = (315106942295557391629 : Int) * 54870562618750000000 := rfl
  have hBridge11 : q11EdgeS004G008082F01AtanArgument = q11EdgeS004G008082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G008082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS004G008082F01AtanMagnitude = q11EdgeS004G008082F01AtanReduced := by
  have hBridge1 : q11EdgeS004G008082F01AtanMagnitude = N3.frac (315106942295557391629) (54870562618750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (54870562618750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54870562618749999999 rfl
  have hInt5 : (1 : Int) * 54870562618750000000 < (315106942295557391629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260236379676807391628 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G008082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (54870562618750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (315106942295557391629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (315106942295557391629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 54870562618750000000 * (315106942295557391629 : Int) = (54870562618750000000 : Int) * 1 * (315106942295557391629 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G008082F01AtanMagnitude) = N3.frac (54870562618750000000) (315106942295557391629) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G008082F01AtanReduced = N3.frac (54870562618750000000) (315106942295557391629) := rfl
  have hInt14 : (315106942295557391629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (315106942295557391629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (54870562618750000000 : Int) * 315106942295557391629 = (54870562618750000000 : Int) * 315106942295557391629 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G008082F01AtanMagnitude) = q11EdgeS004G008082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G008082F01AtanIndex_exact : atIdx q11EdgeS004G008082F01AtanReduced = q11EdgeS004G008082F01AtanIndex := by
  have hBridge1 : q11EdgeS004G008082F01AtanReduced = N3.frac (54870562618750000000) (315106942295557391629) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (315106942295557391629 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 315106942295557391628 rfl
  have hInt12 : (1 : Int) * 315106942295557391629 ≤ (54870562618750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 123857558654442608371 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G008082F01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (315106942295557391629 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 315106942295557391628 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (54870562618750000000 : Int) * 8 < (3 : Int) * 315106942295557391629 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 506356325936672174886 rfl
  have hBridge25 : q11EdgeS004G008082F01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G008082F01AtanIndex]
theorem q11EdgeS004G008082F01AtanRatio_exact : (q11EdgeS004G008082F01AtanReduced - (q11EdgeS004G008082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS004G008082F01AtanReduced * ((q11EdgeS004G008082F01AtanIndex : Rat) / 4)) = q11EdgeS004G008082F01AtanRatio := by
  have hBridge1 : q11EdgeS004G008082F01AtanReduced = N3.frac (54870562618750000000) (315106942295557391629) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G008082F01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G008082F01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G008082F01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G008082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (315106942295557391629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1260427769182229566516 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((54870562618750000000 : Int) * 4 - (1 : Int) * 315106942295557391629) * (1260427769182229566516 : Int) = (-95624691820557391629 : Int) * 315106942295557391629 * 4 := rfl
  have hBridge16 : (q11EdgeS004G008082F01AtanReduced - ((q11EdgeS004G008082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-95624691820557391629) (1260427769182229566516) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (315106942295557391629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (315106942295557391629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54870562618750000000 : Int) * (1 : Int) * (315106942295557391629 : Int) = (13717640654687500000 : Int) * 315106942295557391629 * 4 := rfl
  have hBridge22 : (q11EdgeS004G008082F01AtanReduced * ((q11EdgeS004G008082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (13717640654687500000) (315106942295557391629) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (315106942295557391629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (315106942295557391629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 315106942295557391629 + (13717640654687500000 : Int) * 1) * (315106942295557391629 : Int) = (328824582950244891629 : Int) * 1 * 315106942295557391629 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G008082F01AtanReduced * ((q11EdgeS004G008082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (328824582950244891629) (315106942295557391629) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1260427769182229566516 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (315106942295557391629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1315298331800979566516 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (328824582950244891629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-95624691820557391629 : Int) * 315106942295557391629 * (1315298331800979566516 : Int) = (-95624691820557391629 : Int) * 1260427769182229566516 * (328824582950244891629 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G008082F01AtanReduced - ((q11EdgeS004G008082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G008082F01AtanReduced * ((q11EdgeS004G008082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-95624691820557391629) (1315298331800979566516) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G008082F01AtanRatio = N3.frac (-95624691820557391629) (1315298331800979566516) := rfl
  have hInt35 : (1315298331800979566516 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1315298331800979566516 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-95624691820557391629 : Int) * 1315298331800979566516 = (-95624691820557391629 : Int) * 1315298331800979566516 := rfl
  have hBridge38 : ((q11EdgeS004G008082F01AtanReduced - ((q11EdgeS004G008082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G008082F01AtanReduced * ((q11EdgeS004G008082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G008082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G008082F01AtanDown_exact : rdn q11EdgeS004G008082F01AtanRatio = q11EdgeS004G008082F01AtanDown := by
  have hBridge1 : q11EdgeS004G008082F01AtanRatio = N3.frac (-95624691820557391629) (1315298331800979566516) := rfl
  have hInt2 : 0 < (1315298331800979566516 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-79936587782 : Int) * 1315298331800979566516 ≤ (-95624691820557391629 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 327754702764035620408 rfl
  have hInt4 : (-95624691820557391629 : Int) * 1099511627776 < ((-79936587782 : Int)+1) * 1315298331800979566516 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 987543629036943946107 rfl
  have hBridge5 : (rdn q11EdgeS004G008082F01AtanRatio) = N3.frac (-79936587782) 1099511627776 := root129_rdn_cert (-79936587782 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G008082F01AtanDown = N3.frac (-39968293891) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-79936587782 : Int) * 549755813888 = (-39968293891 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G008082F01AtanRatio) = q11EdgeS004G008082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G008082F01AtanUp_exact : rup q11EdgeS004G008082F01AtanRatio = q11EdgeS004G008082F01AtanUp := by
  have hBridge1 : q11EdgeS004G008082F01AtanRatio = N3.frac (-95624691820557391629) (1315298331800979566516) := rfl
  have hInt2 : 0 < (1315298331800979566516 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-79936587781 : Int)-1) * 1315298331800979566516 < (-95624691820557391629 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 327754702764035620407 rfl
  have hInt4 : (-95624691820557391629 : Int) * 1099511627776 ≤ (-79936587781 : Int) * 1315298331800979566516 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 987543629036943946108 rfl
  have hBridge5 : (rup q11EdgeS004G008082F01AtanRatio) = N3.frac (-79936587781) 1099511627776 := root129_rup_cert (-79936587781 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G008082F01AtanUp = N3.frac (-79936587781) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-79936587781 : Int) * 1099511627776 = (-79936587781 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G008082F01AtanRatio) = q11EdgeS004G008082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G008082F01AtanH0 : Rat := ((8722442810411957874210733399472339126272605082663541014424355774718083432924804077941886824941041534517925606886522095117 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS004G008082F01AtanH1 : Rat := ((9606525554353946519375263944899886413841700671195750093738781838290927209970676837712569312389403 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS004G008082F01AtanH2 : Rat := ((19059706836533030365925845773261834575264533488808200103657999893362763517 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS004G008082F01AtanH3 : Rat := ((9006026240311807074422682633310105688350016234479 : Rat) / (693 * 2 ^ 156))
def q11EdgeS004G008082F01AtanH4 : Rat := ((3310168823291214099163055 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G008082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G008082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G008082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G008082F01AtanP1 : Rat := ((1597464516557347919881 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G008082F01AtanP2 : Rat := ((2551892881659801306463253588987677595054161 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G008082F01AtanP3 : Rat := ((4076558328506811960037710219170523908132929131795581286883674841 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G008082F01AtanP4 : Rat := ((6512157279465964675111490007681325185344946208612995261436141306931307237448523413921 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G008082F01AtanP5 : Rat := ((10402940180187511311848341037369899346989378092169536061446669332890971295451347386482032997799794108063401 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G008082F01AtanP6 : Rat := ((16618327805718252617100319938857874559825906019355481433815973103922836893560496441979874128420764029440870471598132276616375281 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G008082F01AtanH6_exact : hsum (-q11EdgeS004G008082F01AtanDown ^ 2) 6 0 = q11EdgeS004G008082F01AtanH6 := by
  have hBridge1 : q11EdgeS004G008082F01AtanDown = N3.frac (-39968293891) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-39968293891 : Int) * (-39968293891 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1597464516557347919881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G008082F01AtanDown * q11EdgeS004G008082F01AtanDown) = N3.frac (1597464516557347919881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082F01AtanDown ^ 2) = (q11EdgeS004G008082F01AtanDown * q11EdgeS004G008082F01AtanDown) := pow_two q11EdgeS004G008082F01AtanDown
  have hBridge8 : (q11EdgeS004G008082F01AtanDown ^ 2) = N3.frac (1597464516557347919881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082F01AtanDown ^ 2)) = N3.frac (-1597464516557347919881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1597464516557347919881) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G008082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G008082F01AtanH5_exact : hsum (-q11EdgeS004G008082F01AtanDown ^ 2) 5 1 = q11EdgeS004G008082F01AtanH5 := by
  have hBridge1 : q11EdgeS004G008082F01AtanDown = N3.frac (-39968293891) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-39968293891 : Int) * (-39968293891 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1597464516557347919881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G008082F01AtanDown * q11EdgeS004G008082F01AtanDown) = N3.frac (1597464516557347919881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082F01AtanDown ^ 2) = (q11EdgeS004G008082F01AtanDown * q11EdgeS004G008082F01AtanDown) := pow_two q11EdgeS004G008082F01AtanDown
  have hBridge8 : (q11EdgeS004G008082F01AtanDown ^ 2) = N3.frac (1597464516557347919881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082F01AtanDown ^ 2)) = N3.frac (-1597464516557347919881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1597464516557347919881) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G008082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1597464516557347919881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G008082F01AtanDown ^ 2)) * q11EdgeS004G008082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G008082F01AtanDown ^ 2)) * q11EdgeS004G008082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G008082F01AtanDown ^ 2)) * q11EdgeS004G008082F01AtanH6)) = q11EdgeS004G008082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G008082F01AtanDown ^ 2) 5 0 q11EdgeS004G008082F01AtanH6 q11EdgeS004G008082F01AtanH5 q11EdgeS004G008082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a45e4ab7d9c49c5a : q11EdgeS004G008082F01AtanH4 = N3.frac (3310168823291214099163055) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G008082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082F01AtanH4_exact : hsum (-q11EdgeS004G008082F01AtanDown ^ 2) 4 2 = q11EdgeS004G008082F01AtanH4 := by
  have hBridge1 : q11EdgeS004G008082F01AtanDown = N3.frac (-39968293891) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-39968293891 : Int) * (-39968293891 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1597464516557347919881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G008082F01AtanDown * q11EdgeS004G008082F01AtanDown) = N3.frac (1597464516557347919881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082F01AtanDown ^ 2) = (q11EdgeS004G008082F01AtanDown * q11EdgeS004G008082F01AtanDown) := pow_two q11EdgeS004G008082F01AtanDown
  have hBridge8 : (q11EdgeS004G008082F01AtanDown ^ 2) = N3.frac (1597464516557347919881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082F01AtanDown ^ 2)) = N3.frac (-1597464516557347919881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1597464516557347919881) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082F01AtanH4 = N3.frac (3310168823291214099163055) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a45e4ab7d9c49c5a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G008082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1597464516557347919881 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1597464516557347919881 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G008082F01AtanDown ^ 2)) * q11EdgeS004G008082F01AtanH5) = N3.frac (-1597464516557347919881) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1597464516557347919881 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3310168823291214099163055 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G008082F01AtanDown ^ 2)) * q11EdgeS004G008082F01AtanH5)) = N3.frac (3310168823291214099163055) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3310168823291214099163055 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3310168823291214099163055 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G008082F01AtanDown ^ 2)) * q11EdgeS004G008082F01AtanH5)) = q11EdgeS004G008082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G008082F01AtanDown ^ 2) 4 1 q11EdgeS004G008082F01AtanH5 q11EdgeS004G008082F01AtanH4 q11EdgeS004G008082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2ecd8dc8995ce95e : q11EdgeS004G008082F01AtanH3 = N3.frac (9006026240311807074422682633310105688350016234479) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G008082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082F01AtanH3_exact : hsum (-q11EdgeS004G008082F01AtanDown ^ 2) 3 3 = q11EdgeS004G008082F01AtanH3 := by
  have hBridge1 : q11EdgeS004G008082F01AtanDown = N3.frac (-39968293891) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-39968293891 : Int) * (-39968293891 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1597464516557347919881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G008082F01AtanDown * q11EdgeS004G008082F01AtanDown) = N3.frac (1597464516557347919881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082F01AtanDown ^ 2) = (q11EdgeS004G008082F01AtanDown * q11EdgeS004G008082F01AtanDown) := pow_two q11EdgeS004G008082F01AtanDown
  have hBridge8 : (q11EdgeS004G008082F01AtanDown ^ 2) = N3.frac (1597464516557347919881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082F01AtanDown ^ 2)) = N3.frac (-1597464516557347919881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1597464516557347919881) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082F01AtanH3 = N3.frac (9006026240311807074422682633310105688350016234479) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2ecd8dc8995ce95e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G008082F01AtanH4 = N3.frac (3310168823291214099163055) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a45e4ab7d9c49c5a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1597464516557347919881 : Int) * (3310168823291214099163055 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-5287877239022104566088181303127927967295196455 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G008082F01AtanDown ^ 2)) * q11EdgeS004G008082F01AtanH4) = N3.frac (-5287877239022104566088181303127927967295196455) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-5287877239022104566088181303127927967295196455 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9006026240311807074422682633310105688350016234479 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G008082F01AtanDown ^ 2)) * q11EdgeS004G008082F01AtanH4)) = N3.frac (9006026240311807074422682633310105688350016234479) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9006026240311807074422682633310105688350016234479 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9006026240311807074422682633310105688350016234479 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G008082F01AtanDown ^ 2)) * q11EdgeS004G008082F01AtanH4)) = q11EdgeS004G008082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G008082F01AtanDown ^ 2) 3 2 q11EdgeS004G008082F01AtanH4 q11EdgeS004G008082F01AtanH3 q11EdgeS004G008082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_721fb495e9f3d2b8 : q11EdgeS004G008082F01AtanH2 = N3.frac (19059706836533030365925845773261834575264533488808200103657999893362763517) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G008082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082F01AtanH2_exact : hsum (-q11EdgeS004G008082F01AtanDown ^ 2) 2 4 = q11EdgeS004G008082F01AtanH2 := by
  have hBridge1 : q11EdgeS004G008082F01AtanDown = N3.frac (-39968293891) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-39968293891 : Int) * (-39968293891 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1597464516557347919881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G008082F01AtanDown * q11EdgeS004G008082F01AtanDown) = N3.frac (1597464516557347919881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082F01AtanDown ^ 2) = (q11EdgeS004G008082F01AtanDown * q11EdgeS004G008082F01AtanDown) := pow_two q11EdgeS004G008082F01AtanDown
  have hBridge8 : (q11EdgeS004G008082F01AtanDown ^ 2) = N3.frac (1597464516557347919881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082F01AtanDown ^ 2)) = N3.frac (-1597464516557347919881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1597464516557347919881) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082F01AtanH2 = N3.frac (19059706836533030365925845773261834575264533488808200103657999893362763517) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_721fb495e9f3d2b8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G008082F01AtanH3 = N3.frac (9006026240311807074422682633310105688350016234479) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2ecd8dc8995ce95e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1597464516557347919881 : Int) * (9006026240311807074422682633310105688350016234479 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-14386807354082490568659495394015995785988116409622285450503451001776999 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G008082F01AtanDown ^ 2)) * q11EdgeS004G008082F01AtanH3) = N3.frac (-14386807354082490568659495394015995785988116409622285450503451001776999) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-14386807354082490568659495394015995785988116409622285450503451001776999 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19059706836533030365925845773261834575264533488808200103657999893362763517 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G008082F01AtanDown ^ 2)) * q11EdgeS004G008082F01AtanH3)) = N3.frac (19059706836533030365925845773261834575264533488808200103657999893362763517) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19059706836533030365925845773261834575264533488808200103657999893362763517 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19059706836533030365925845773261834575264533488808200103657999893362763517 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G008082F01AtanDown ^ 2)) * q11EdgeS004G008082F01AtanH3)) = q11EdgeS004G008082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G008082F01AtanDown ^ 2) 2 3 q11EdgeS004G008082F01AtanH3 q11EdgeS004G008082F01AtanH2 q11EdgeS004G008082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_cd7fa8369c0ea897 : q11EdgeS004G008082F01AtanH1 = N3.frac (9606525554353946519375263944899886413841700671195750093738781838290927209970676837712569312389403) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G008082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082F01AtanH1_exact : hsum (-q11EdgeS004G008082F01AtanDown ^ 2) 1 5 = q11EdgeS004G008082F01AtanH1 := by
  have hBridge1 : q11EdgeS004G008082F01AtanDown = N3.frac (-39968293891) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-39968293891 : Int) * (-39968293891 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1597464516557347919881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G008082F01AtanDown * q11EdgeS004G008082F01AtanDown) = N3.frac (1597464516557347919881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082F01AtanDown ^ 2) = (q11EdgeS004G008082F01AtanDown * q11EdgeS004G008082F01AtanDown) := pow_two q11EdgeS004G008082F01AtanDown
  have hBridge8 : (q11EdgeS004G008082F01AtanDown ^ 2) = N3.frac (1597464516557347919881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082F01AtanDown ^ 2)) = N3.frac (-1597464516557347919881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1597464516557347919881) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082F01AtanH1 = N3.frac (9606525554353946519375263944899886413841700671195750093738781838290927209970676837712569312389403) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_cd7fa8369c0ea897
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G008082F01AtanH2 = N3.frac (19059706836533030365925845773261834575264533488808200103657999893362763517) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_721fb495e9f3d2b8
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1597464516557347919881 : Int) * (19059706836533030365925845773261834575264533488808200103657999893362763517 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-30447205367347016430400393482272540713470123030554395670722290750728193453697518836341665781477 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G008082F01AtanDown ^ 2)) * q11EdgeS004G008082F01AtanH2) = N3.frac (-30447205367347016430400393482272540713470123030554395670722290750728193453697518836341665781477) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-30447205367347016430400393482272540713470123030554395670722290750728193453697518836341665781477 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9606525554353946519375263944899886413841700671195750093738781838290927209970676837712569312389403 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G008082F01AtanDown ^ 2)) * q11EdgeS004G008082F01AtanH2)) = N3.frac (9606525554353946519375263944899886413841700671195750093738781838290927209970676837712569312389403) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9606525554353946519375263944899886413841700671195750093738781838290927209970676837712569312389403 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9606525554353946519375263944899886413841700671195750093738781838290927209970676837712569312389403 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G008082F01AtanDown ^ 2)) * q11EdgeS004G008082F01AtanH2)) = q11EdgeS004G008082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G008082F01AtanDown ^ 2) 1 4 q11EdgeS004G008082F01AtanH2 q11EdgeS004G008082F01AtanH1 q11EdgeS004G008082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_08cfa5d39c082821 : q11EdgeS004G008082F01AtanH0 = N3.frac (8722442810411957874210733399472339126272605082663541014424355774718083432924804077941886824941041534517925606886522095117) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G008082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082F01AtanH0_exact : hsum (-q11EdgeS004G008082F01AtanDown ^ 2) 0 6 = q11EdgeS004G008082F01AtanH0 := by
  have hBridge1 : q11EdgeS004G008082F01AtanDown = N3.frac (-39968293891) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-39968293891 : Int) * (-39968293891 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1597464516557347919881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G008082F01AtanDown * q11EdgeS004G008082F01AtanDown) = N3.frac (1597464516557347919881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082F01AtanDown ^ 2) = (q11EdgeS004G008082F01AtanDown * q11EdgeS004G008082F01AtanDown) := pow_two q11EdgeS004G008082F01AtanDown
  have hBridge8 : (q11EdgeS004G008082F01AtanDown ^ 2) = N3.frac (1597464516557347919881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082F01AtanDown ^ 2)) = N3.frac (-1597464516557347919881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1597464516557347919881) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082F01AtanH0 = N3.frac (8722442810411957874210733399472339126272605082663541014424355774718083432924804077941886824941041534517925606886522095117) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_08cfa5d39c082821
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G008082F01AtanH1 = N3.frac (9606525554353946519375263944899886413841700671195750093738781838290927209970676837712569312389403) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_cd7fa8369c0ea897
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1597464516557347919881 : Int) * (9606525554353946519375263944899886413841700671195750093738781838290927209970676837712569312389403 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-15346083700481835904266533135508671141877897954876438659857770607447827122417347245340859742237357987352216243917421043 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G008082F01AtanDown ^ 2)) * q11EdgeS004G008082F01AtanH1) = N3.frac (-15346083700481835904266533135508671141877897954876438659857770607447827122417347245340859742237357987352216243917421043) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-15346083700481835904266533135508671141877897954876438659857770607447827122417347245340859742237357987352216243917421043 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8722442810411957874210733399472339126272605082663541014424355774718083432924804077941886824941041534517925606886522095117 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G008082F01AtanDown ^ 2)) * q11EdgeS004G008082F01AtanH1)) = N3.frac (8722442810411957874210733399472339126272605082663541014424355774718083432924804077941886824941041534517925606886522095117) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8722442810411957874210733399472339126272605082663541014424355774718083432924804077941886824941041534517925606886522095117 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8722442810411957874210733399472339126272605082663541014424355774718083432924804077941886824941041534517925606886522095117 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G008082F01AtanDown ^ 2)) * q11EdgeS004G008082F01AtanH1)) = q11EdgeS004G008082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G008082F01AtanDown ^ 2) 0 5 q11EdgeS004G008082F01AtanH1 q11EdgeS004G008082F01AtanH0 q11EdgeS004G008082F01AtanH1_exact hBridge33
theorem q11EdgeS004G008082F01AtanP0_exact : (q11EdgeS004G008082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G008082F01AtanP0 := by
  have hBridge1 : q11EdgeS004G008082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G008082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_cb4ce4b8286342b0 : q11EdgeS004G008082F01AtanP1 = N3.frac (1597464516557347919881) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G008082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082F01AtanP1_exact : (q11EdgeS004G008082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G008082F01AtanP1 := by
  have hBridge1 : q11EdgeS004G008082F01AtanP1 = N3.frac (1597464516557347919881) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_cb4ce4b8286342b0
  have hBridge2 : q11EdgeS004G008082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G008082F01AtanDown = N3.frac (-39968293891) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-39968293891 : Int) * (-39968293891 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1597464516557347919881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G008082F01AtanDown * q11EdgeS004G008082F01AtanDown) = N3.frac (1597464516557347919881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082F01AtanDown ^ 2) = (q11EdgeS004G008082F01AtanDown * q11EdgeS004G008082F01AtanDown) := pow_two q11EdgeS004G008082F01AtanDown
  have hBridge10 : (q11EdgeS004G008082F01AtanDown ^ 2) = N3.frac (1597464516557347919881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1597464516557347919881 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1597464516557347919881 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082F01AtanP0 * (q11EdgeS004G008082F01AtanDown ^ 2)) = N3.frac (1597464516557347919881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1597464516557347919881 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1597464516557347919881 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G008082F01AtanP0 * (q11EdgeS004G008082F01AtanDown ^ 2)) = q11EdgeS004G008082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082F01AtanDown ^ 2) 0 q11EdgeS004G008082F01AtanP0 q11EdgeS004G008082F01AtanP1 q11EdgeS004G008082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_47c2d37ab95285ee : q11EdgeS004G008082F01AtanP2 = N3.frac (2551892881659801306463253588987677595054161) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G008082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082F01AtanP2_exact : (q11EdgeS004G008082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G008082F01AtanP2 := by
  have hBridge1 : q11EdgeS004G008082F01AtanP2 = N3.frac (2551892881659801306463253588987677595054161) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_47c2d37ab95285ee
  have hBridge2 : q11EdgeS004G008082F01AtanP1 = N3.frac (1597464516557347919881) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_cb4ce4b8286342b0
  have hBridge3 : q11EdgeS004G008082F01AtanDown = N3.frac (-39968293891) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-39968293891 : Int) * (-39968293891 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1597464516557347919881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G008082F01AtanDown * q11EdgeS004G008082F01AtanDown) = N3.frac (1597464516557347919881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082F01AtanDown ^ 2) = (q11EdgeS004G008082F01AtanDown * q11EdgeS004G008082F01AtanDown) := pow_two q11EdgeS004G008082F01AtanDown
  have hBridge10 : (q11EdgeS004G008082F01AtanDown ^ 2) = N3.frac (1597464516557347919881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1597464516557347919881 : Int) * (1597464516557347919881 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (2551892881659801306463253588987677595054161 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082F01AtanP1 * (q11EdgeS004G008082F01AtanDown ^ 2)) = N3.frac (2551892881659801306463253588987677595054161) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2551892881659801306463253588987677595054161 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (2551892881659801306463253588987677595054161 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G008082F01AtanP1 * (q11EdgeS004G008082F01AtanDown ^ 2)) = q11EdgeS004G008082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082F01AtanDown ^ 2) 1 q11EdgeS004G008082F01AtanP1 q11EdgeS004G008082F01AtanP2 q11EdgeS004G008082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_99ccec7b338b02da : q11EdgeS004G008082F01AtanP3 = N3.frac (4076558328506811960037710219170523908132929131795581286883674841) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G008082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082F01AtanP3_exact : (q11EdgeS004G008082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G008082F01AtanP3 := by
  have hBridge1 : q11EdgeS004G008082F01AtanP3 = N3.frac (4076558328506811960037710219170523908132929131795581286883674841) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_99ccec7b338b02da
  have hBridge2 : q11EdgeS004G008082F01AtanP2 = N3.frac (2551892881659801306463253588987677595054161) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_47c2d37ab95285ee
  have hBridge3 : q11EdgeS004G008082F01AtanDown = N3.frac (-39968293891) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-39968293891 : Int) * (-39968293891 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1597464516557347919881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G008082F01AtanDown * q11EdgeS004G008082F01AtanDown) = N3.frac (1597464516557347919881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082F01AtanDown ^ 2) = (q11EdgeS004G008082F01AtanDown * q11EdgeS004G008082F01AtanDown) := pow_two q11EdgeS004G008082F01AtanDown
  have hBridge10 : (q11EdgeS004G008082F01AtanDown ^ 2) = N3.frac (1597464516557347919881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2551892881659801306463253588987677595054161 : Int) * (1597464516557347919881 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (4076558328506811960037710219170523908132929131795581286883674841 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082F01AtanP2 * (q11EdgeS004G008082F01AtanDown ^ 2)) = N3.frac (4076558328506811960037710219170523908132929131795581286883674841) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4076558328506811960037710219170523908132929131795581286883674841 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (4076558328506811960037710219170523908132929131795581286883674841 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G008082F01AtanP2 * (q11EdgeS004G008082F01AtanDown ^ 2)) = q11EdgeS004G008082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082F01AtanDown ^ 2) 2 q11EdgeS004G008082F01AtanP2 q11EdgeS004G008082F01AtanP3 q11EdgeS004G008082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_cb3a78e80703c98d : q11EdgeS004G008082F01AtanP4 = N3.frac (6512157279465964675111490007681325185344946208612995261436141306931307237448523413921) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G008082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082F01AtanP4_exact : (q11EdgeS004G008082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G008082F01AtanP4 := by
  have hBridge1 : q11EdgeS004G008082F01AtanP4 = N3.frac (6512157279465964675111490007681325185344946208612995261436141306931307237448523413921) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_cb3a78e80703c98d
  have hBridge2 : q11EdgeS004G008082F01AtanP3 = N3.frac (4076558328506811960037710219170523908132929131795581286883674841) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_99ccec7b338b02da
  have hBridge3 : q11EdgeS004G008082F01AtanDown = N3.frac (-39968293891) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-39968293891 : Int) * (-39968293891 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1597464516557347919881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G008082F01AtanDown * q11EdgeS004G008082F01AtanDown) = N3.frac (1597464516557347919881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082F01AtanDown ^ 2) = (q11EdgeS004G008082F01AtanDown * q11EdgeS004G008082F01AtanDown) := pow_two q11EdgeS004G008082F01AtanDown
  have hBridge10 : (q11EdgeS004G008082F01AtanDown ^ 2) = N3.frac (1597464516557347919881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4076558328506811960037710219170523908132929131795581286883674841 : Int) * (1597464516557347919881 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (6512157279465964675111490007681325185344946208612995261436141306931307237448523413921 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082F01AtanP3 * (q11EdgeS004G008082F01AtanDown ^ 2)) = N3.frac (6512157279465964675111490007681325185344946208612995261436141306931307237448523413921) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6512157279465964675111490007681325185344946208612995261436141306931307237448523413921 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (6512157279465964675111490007681325185344946208612995261436141306931307237448523413921 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G008082F01AtanP3 * (q11EdgeS004G008082F01AtanDown ^ 2)) = q11EdgeS004G008082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082F01AtanDown ^ 2) 3 q11EdgeS004G008082F01AtanP3 q11EdgeS004G008082F01AtanP4 q11EdgeS004G008082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6fcba2e0ae0ab7fa : q11EdgeS004G008082F01AtanP5 = N3.frac (10402940180187511311848341037369899346989378092169536061446669332890971295451347386482032997799794108063401) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G008082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082F01AtanP5_exact : (q11EdgeS004G008082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G008082F01AtanP5 := by
  have hBridge1 : q11EdgeS004G008082F01AtanP5 = N3.frac (10402940180187511311848341037369899346989378092169536061446669332890971295451347386482032997799794108063401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6fcba2e0ae0ab7fa
  have hBridge2 : q11EdgeS004G008082F01AtanP4 = N3.frac (6512157279465964675111490007681325185344946208612995261436141306931307237448523413921) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_cb3a78e80703c98d
  have hBridge3 : q11EdgeS004G008082F01AtanDown = N3.frac (-39968293891) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-39968293891 : Int) * (-39968293891 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1597464516557347919881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G008082F01AtanDown * q11EdgeS004G008082F01AtanDown) = N3.frac (1597464516557347919881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082F01AtanDown ^ 2) = (q11EdgeS004G008082F01AtanDown * q11EdgeS004G008082F01AtanDown) := pow_two q11EdgeS004G008082F01AtanDown
  have hBridge10 : (q11EdgeS004G008082F01AtanDown ^ 2) = N3.frac (1597464516557347919881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6512157279465964675111490007681325185344946208612995261436141306931307237448523413921 : Int) * (1597464516557347919881 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (10402940180187511311848341037369899346989378092169536061446669332890971295451347386482032997799794108063401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082F01AtanP4 * (q11EdgeS004G008082F01AtanDown ^ 2)) = N3.frac (10402940180187511311848341037369899346989378092169536061446669332890971295451347386482032997799794108063401) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10402940180187511311848341037369899346989378092169536061446669332890971295451347386482032997799794108063401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (10402940180187511311848341037369899346989378092169536061446669332890971295451347386482032997799794108063401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G008082F01AtanP4 * (q11EdgeS004G008082F01AtanDown ^ 2)) = q11EdgeS004G008082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082F01AtanDown ^ 2) 4 q11EdgeS004G008082F01AtanP4 q11EdgeS004G008082F01AtanP5 q11EdgeS004G008082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_75c5f17687814789 : q11EdgeS004G008082F01AtanP6 = N3.frac (16618327805718252617100319938857874559825906019355481433815973103922836893560496441979874128420764029440870471598132276616375281) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G008082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082F01AtanP6_exact : (q11EdgeS004G008082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G008082F01AtanP6 := by
  have hBridge1 : q11EdgeS004G008082F01AtanP6 = N3.frac (16618327805718252617100319938857874559825906019355481433815973103922836893560496441979874128420764029440870471598132276616375281) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_75c5f17687814789
  have hBridge2 : q11EdgeS004G008082F01AtanP5 = N3.frac (10402940180187511311848341037369899346989378092169536061446669332890971295451347386482032997799794108063401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6fcba2e0ae0ab7fa
  have hBridge3 : q11EdgeS004G008082F01AtanDown = N3.frac (-39968293891) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-39968293891 : Int) * (-39968293891 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1597464516557347919881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G008082F01AtanDown * q11EdgeS004G008082F01AtanDown) = N3.frac (1597464516557347919881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082F01AtanDown ^ 2) = (q11EdgeS004G008082F01AtanDown * q11EdgeS004G008082F01AtanDown) := pow_two q11EdgeS004G008082F01AtanDown
  have hBridge10 : (q11EdgeS004G008082F01AtanDown ^ 2) = N3.frac (1597464516557347919881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10402940180187511311848341037369899346989378092169536061446669332890971295451347386482032997799794108063401 : Int) * (1597464516557347919881 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (16618327805718252617100319938857874559825906019355481433815973103922836893560496441979874128420764029440870471598132276616375281 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082F01AtanP5 * (q11EdgeS004G008082F01AtanDown ^ 2)) = N3.frac (16618327805718252617100319938857874559825906019355481433815973103922836893560496441979874128420764029440870471598132276616375281) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16618327805718252617100319938857874559825906019355481433815973103922836893560496441979874128420764029440870471598132276616375281 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (16618327805718252617100319938857874559825906019355481433815973103922836893560496441979874128420764029440870471598132276616375281 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G008082F01AtanP5 * (q11EdgeS004G008082F01AtanDown ^ 2)) = q11EdgeS004G008082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082F01AtanDown ^ 2) 5 q11EdgeS004G008082F01AtanP5 q11EdgeS004G008082F01AtanP6 q11EdgeS004G008082F01AtanP5_exact hBridge19
def q11EdgeS004G008082F01AtanSeries : QI := ⟨((-1369735636100658332136577665999093673928387210877951369223314147161938172492227676889237183214950646839341702023186543261648688532385282026911748487841048299 : Rat) / (45045 * 2 ^ 507)), ((-1369735636083488303961838295817897008036038029500807141592665749956428591237968270300600881069151872818809290649795385375325368286780578768930609713925855509 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS004G008082F01AtanShifted : QI := ⟨((310315122156843341454592779290756857146703823478116088526625021699676162547146694029700134116958696380837831483156590891767262637443301756583040690551327073414248201345797 : Rat) / (4295825958251953125 * 2 ^ 507)), ((310315122158480802946414692003231983774553753157024019263778804476727716629586285500958701063151934328650859638335535307106914990859300670159676790568798493483210201474299 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G008082F01AtanPositive : QI := ⟨((2517000915251247826200676204952993413799839900887400609384632124072175744574600927952240267161931970882125120097730516256641768536940027382465295374789471055282038789266181 : Rat) / (4295825958251953125 * 2 ^ 507)), ((2517000915252885287701497744126203508111695209588134663401302425462753290688429365839263625786533934740870576311309140405798662753547307021054760534933249087294798611981563 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G008082F01AtanValue : QI := ⟨((768774066767 : Rat) / 549755813888), ((48048379173 : Rat) / 34359738368)⟩
private theorem root158SharedFracBridge_cbe65f138196905e : q11EdgeS004G008082F01AtanSeries.lo = N3.frac (-1369735636100658332136577665999093673928387210877951369223314147161938172492227676889237183214950646839341702023186543261648688532385282026911748487841048299) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G008082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_531850efd7a4e508 : q11EdgeS004G008082F01AtanSeries.hi = N3.frac (-1369735636083488303961838295817897008036038029500807141592665749956428591237968270300600881069151872818809290649795385375325368286780578768930609713925855509) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G008082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082F01AtanSeries_exact : atser q11EdgeS004G008082F01AtanRatio = q11EdgeS004G008082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G008082F01AtanRatio q11EdgeS004G008082F01AtanDown q11EdgeS004G008082F01AtanUp q11EdgeS004G008082F01AtanH0 q11EdgeS004G008082F01AtanP6 q11EdgeS004G008082F01AtanSeries
    q11EdgeS004G008082F01AtanDown_exact q11EdgeS004G008082F01AtanUp_exact q11EdgeS004G008082F01AtanH0_exact q11EdgeS004G008082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082F01AtanDown = N3.frac (-39968293891) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G008082F01AtanUp = N3.frac (-79936587781) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G008082F01AtanH0 = N3.frac (8722442810411957874210733399472339126272605082663541014424355774718083432924804077941886824941041534517925606886522095117) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_08cfa5d39c082821
  have hBridge7 : q11EdgeS004G008082F01AtanP6 = N3.frac (16618327805718252617100319938857874559825906019355481433815973103922836893560496441979874128420764029440870471598132276616375281) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_75c5f17687814789
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-39968293891 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39968293890 rfl
  have hBridge11 : q11EdgeS004G008082F01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-39968293891 : Int) * (8722442810411957874210733399472339126272605082663541014424355774718083432924804077941886824941041534517925606886522095117 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (-348621157693985127097166202176759954524081639326076756335244921792275346319396755090776603038304416799250071663715048584501312030247 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G008082F01AtanDown * q11EdgeS004G008082F01AtanH0) = N3.frac (-348621157693985127097166202176759954524081639326076756335244921792275346319396755090776603038304416799250071663715048584501312030247) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G008082F01AtanDown) = N3.frac (39968293891) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-39968293891) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (39968293891 : Int) * (16618327805718252617100319938857874559825906019355481433815973103922836893560496441979874128420764029440870471598132276616375281 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (664206209715924270943245479546398681286734073576945816348550878627739429948283407180911439071908572435454087415697919278496194294155708371 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G008082F01AtanDown) * q11EdgeS004G008082F01AtanP6) = N3.frac (664206209715924270943245479546398681286734073576945816348550878627739429948283407180911439071908572435454087415697919278496194294155708371) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (664206209715924270943245479546398681286734073576945816348550878627739429948283407180911439071908572435454087415697919278496194294155708371 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (664206209715924270943245479546398681286734073576945816348550878627739429948283407180911439071908572435454087415697919278496194294155708371 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G008082F01AtanDown) * q11EdgeS004G008082F01AtanP6) / (13 : Rat)) = N3.frac (664206209715924270943245479546398681286734073576945816348550878627739429948283407180911439071908572435454087415697919278496194294155708371) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-348621157693985127097166202176759954524081639326076756335244921792275346319396755090776603038304416799250071663715048584501312030247 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (664206209715924270943245479546398681286734073576945816348550878627739429948283407180911439071908572435454087415697919278496194294155708371 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1369735636100658332136577665999093673928387210877951369223314147161938172492227676889237183214950646839341702023186543261648688532385282026911748487841048299 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G008082F01AtanDown * q11EdgeS004G008082F01AtanH0) - (((-q11EdgeS004G008082F01AtanDown) * q11EdgeS004G008082F01AtanP6) / (13 : Rat))) = N3.frac (-1369735636100658332136577665999093673928387210877951369223314147161938172492227676889237183214950646839341702023186543261648688532385282026911748487841048299) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-348621157693985127097166202176759954524081639326076756335244921792275346319396755090776603038304416799250071663715048584501312030247 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (664206209715924270943245479546398681286734073576945816348550878627739429948283407180911439071908572435454087415697919278496194294155708371 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1369735636100653729187544334643896037237213954335090052156184258927430877034638786654987641610938883123068933696779565564822897745804682048285289988782037269 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G008082F01AtanDown * q11EdgeS004G008082F01AtanH0) + (((-q11EdgeS004G008082F01AtanDown) * q11EdgeS004G008082F01AtanP6) / (13 : Rat))) = N3.frac (-1369735636100653729187544334643896037237213954335090052156184258927430877034638786654987641610938883123068933696779565564822897745804682048285289988782037269) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-79936587781 : Int) * 549755813888 - (-39968293891 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS004G008082F01AtanUp - q11EdgeS004G008082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-1369735636100653729187544334643896037237213954335090052156184258927430877034638786654987641610938883123068933696779565564822897745804682048285289988782037269 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1369735636083488303961838295817897008036038029500807141592665749956428591237968270300600881069151872818809290649795385375325368286780578768930609713925855509 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G008082F01AtanDown * q11EdgeS004G008082F01AtanH0) + (((-q11EdgeS004G008082F01AtanDown) * q11EdgeS004G008082F01AtanP6) / (13 : Rat))) + (q11EdgeS004G008082F01AtanUp - q11EdgeS004G008082F01AtanDown)) = N3.frac (-1369735636083488303961838295817897008036038029500807141592665749956428591237968270300600881069151872818809290649795385375325368286780578768930609713925855509) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G008082F01AtanSeries.lo = N3.frac (-1369735636100658332136577665999093673928387210877951369223314147161938172492227676889237183214950646839341702023186543261648688532385282026911748487841048299) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cbe65f138196905e
  have hBridge53 : q11EdgeS004G008082F01AtanSeries.hi = N3.frac (-1369735636083488303961838295817897008036038029500807141592665749956428591237968270300600881069151872818809290649795385375325368286780578768930609713925855509) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_531850efd7a4e508
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-1369735636100658332136577665999093673928387210877951369223314147161938172492227676889237183214950646839341702023186543261648688532385282026911748487841048299 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-1369735636100658332136577665999093673928387210877951369223314147161938172492227676889237183214950646839341702023186543261648688532385282026911748487841048299 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G008082F01AtanDown * q11EdgeS004G008082F01AtanH0) - (((-q11EdgeS004G008082F01AtanDown) * q11EdgeS004G008082F01AtanP6) / (13 : Rat))) = q11EdgeS004G008082F01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-1369735636083488303961838295817897008036038029500807141592665749956428591237968270300600881069151872818809290649795385375325368286780578768930609713925855509 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-1369735636083488303961838295817897008036038029500807141592665749956428591237968270300600881069151872818809290649795385375325368286780578768930609713925855509 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G008082F01AtanDown * q11EdgeS004G008082F01AtanH0) + (((-q11EdgeS004G008082F01AtanDown) * q11EdgeS004G008082F01AtanP6) / (13 : Rat))) + (q11EdgeS004G008082F01AtanUp - q11EdgeS004G008082F01AtanDown)) = q11EdgeS004G008082F01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_2cbef812d45b7436 : q11EdgeS004G008082F01AtanShifted.lo = N3.frac (310315122156843341454592779290756857146703823478116088526625021699676162547146694029700134116958696380837831483156590891767262637443301756583040690551327073414248201345797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G008082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ef407f6653fc3192 : q11EdgeS004G008082F01AtanShifted.hi = N3.frac (310315122158480802946414692003231983774553753157024019263778804476727716629586285500958701063151934328650859638335535307106914990859300670159676790568798493483210201474299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G008082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082F01AtanShifted_exact : atanS q11EdgeS004G008082F01AtanReduced = q11EdgeS004G008082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G008082F01AtanReduced q11EdgeS004G008082F01AtanRatio q11EdgeS004G008082F01AtanIndex q11EdgeS004G008082F01AtanSeries q11EdgeS004G008082F01AtanShifted
    q11EdgeS004G008082F01AtanIndex_exact q11EdgeS004G008082F01AtanRatio_exact q11EdgeS004G008082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G008082F01AtanSeries.lo = N3.frac (-1369735636100658332136577665999093673928387210877951369223314147161938172492227676889237183214950646839341702023186543261648688532385282026911748487841048299) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cbe65f138196905e
  have hBridge9 : q11EdgeS004G008082F01AtanSeries.hi = N3.frac (-1369735636083488303961838295817897008036038029500807141592665749956428591237968270300600881069151872818809290649795385375325368286780578768930609713925855509) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_531850efd7a4e508
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-1369735636100658332136577665999093673928387210877951369223314147161938172492227676889237183214950646839341702023186543261648688532385282026911748487841048299 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (310315122156843341454592779290756857146703823478116088526625021699676162547146694029700134116958696380837831483156590891767262637443301756583040690551327073414248201345797 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G008082F01AtanSeries.lo) = N3.frac (310315122156843341454592779290756857146703823478116088526625021699676162547146694029700134116958696380837831483156590891767262637443301756583040690551327073414248201345797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-1369735636083488303961838295817897008036038029500807141592665749956428591237968270300600881069151872818809290649795385375325368286780578768930609713925855509 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (310315122158480802946414692003231983774553753157024019263778804476727716629586285500958701063151934328650859638335535307106914990859300670159676790568798493483210201474299 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G008082F01AtanSeries.hi) = N3.frac (310315122158480802946414692003231983774553753157024019263778804476727716629586285500958701063151934328650859638335535307106914990859300670159676790568798493483210201474299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G008082F01AtanShifted.lo = N3.frac (310315122156843341454592779290756857146703823478116088526625021699676162547146694029700134116958696380837831483156590891767262637443301756583040690551327073414248201345797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2cbef812d45b7436
  have hBridge21 : q11EdgeS004G008082F01AtanShifted.hi = N3.frac (310315122158480802946414692003231983774553753157024019263778804476727716629586285500958701063151934328650859638335535307106914990859300670159676790568798493483210201474299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ef407f6653fc3192
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (310315122156843341454592779290756857146703823478116088526625021699676162547146694029700134116958696380837831483156590891767262637443301756583040690551327073414248201345797 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (310315122156843341454592779290756857146703823478116088526625021699676162547146694029700134116958696380837831483156590891767262637443301756583040690551327073414248201345797 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G008082F01AtanSeries.lo) = q11EdgeS004G008082F01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (310315122158480802946414692003231983774553753157024019263778804476727716629586285500958701063151934328650859638335535307106914990859300670159676790568798493483210201474299 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (310315122158480802946414692003231983774553753157024019263778804476727716629586285500958701063151934328650859638335535307106914990859300670159676790568798493483210201474299 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G008082F01AtanSeries.hi) = q11EdgeS004G008082F01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G008082F01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_f778d8f9f11c04ea : q11EdgeS004G008082F01AtanPositive.lo = N3.frac (2517000915251247826200676204952993413799839900887400609384632124072175744574600927952240267161931970882125120097730516256641768536940027382465295374789471055282038789266181) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G008082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_96bbb2bc0d486684 : q11EdgeS004G008082F01AtanPositive.hi = N3.frac (2517000915252885287701497744126203508111695209588134663401302425462753290688429365839263625786533934740870576311309140405798662753547307021054760534933249087294798611981563) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G008082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082F01AtanPositive_exact : atanP q11EdgeS004G008082F01AtanMagnitude = q11EdgeS004G008082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G008082F01AtanMagnitude q11EdgeS004G008082F01AtanReduced q11EdgeS004G008082F01AtanShifted q11EdgeS004G008082F01AtanPositive
    q11EdgeS004G008082F01AtanReduced_exact q11EdgeS004G008082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082F01AtanMagnitude = N3.frac (315106942295557391629) (54870562618750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (54870562618750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54870562618749999999 rfl
  have hInt7 : (1 : Int) * 54870562618750000000 < (315106942295557391629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260236379676807391628 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G008082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G008082F01AtanShifted.lo = N3.frac (310315122156843341454592779290756857146703823478116088526625021699676162547146694029700134116958696380837831483156590891767262637443301756583040690551327073414248201345797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2cbef812d45b7436
  have hBridge24 : q11EdgeS004G008082F01AtanShifted.hi = N3.frac (310315122158480802946414692003231983774553753157024019263778804476727716629586285500958701063151934328650859638335535307106914990859300670159676790568798493483210201474299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ef407f6653fc3192
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (310315122158480802946414692003231983774553753157024019263778804476727716629586285500958701063151934328650859638335535307106914990859300670159676790568798493483210201474299 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2517000915251247826200676204952993413799839900887400609384632124072175744574600927952240267161931970882125120097730516256641768536940027382465295374789471055282038789266181 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G008082F01AtanShifted.hi) = N3.frac (2517000915251247826200676204952993413799839900887400609384632124072175744574600927952240267161931970882125120097730516256641768536940027382465295374789471055282038789266181) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (310315122156843341454592779290756857146703823478116088526625021699676162547146694029700134116958696380837831483156590891767262637443301756583040690551327073414248201345797 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2517000915252885287701497744126203508111695209588134663401302425462753290688429365839263625786533934740870576311309140405798662753547307021054760534933249087294798611981563 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G008082F01AtanShifted.lo) = N3.frac (2517000915252885287701497744126203508111695209588134663401302425462753290688429365839263625786533934740870576311309140405798662753547307021054760534933249087294798611981563) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G008082F01AtanPositive.lo = N3.frac (2517000915251247826200676204952993413799839900887400609384632124072175744574600927952240267161931970882125120097730516256641768536940027382465295374789471055282038789266181) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f778d8f9f11c04ea
  have hBridge46 : q11EdgeS004G008082F01AtanPositive.hi = N3.frac (2517000915252885287701497744126203508111695209588134663401302425462753290688429365839263625786533934740870576311309140405798662753547307021054760534933249087294798611981563) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_96bbb2bc0d486684
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (2517000915251247826200676204952993413799839900887400609384632124072175744574600927952240267161931970882125120097730516256641768536940027382465295374789471055282038789266181 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2517000915251247826200676204952993413799839900887400609384632124072175744574600927952240267161931970882125120097730516256641768536940027382465295374789471055282038789266181 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G008082F01AtanShifted.hi) = q11EdgeS004G008082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2517000915252885287701497744126203508111695209588134663401302425462753290688429365839263625786533934740870576311309140405798662753547307021054760534933249087294798611981563 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2517000915252885287701497744126203508111695209588134663401302425462753290688429365839263625786533934740870576311309140405798662753547307021054760534933249087294798611981563 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G008082F01AtanShifted.lo) = q11EdgeS004G008082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G008082F01AtanValue_exact : atanI q11EdgeS004G008082F01AtanArgument = q11EdgeS004G008082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G008082F01AtanArgument q11EdgeS004G008082F01AtanMagnitude q11EdgeS004G008082F01AtanPositive q11EdgeS004G008082F01AtanValue
    q11EdgeS004G008082F01AtanMagnitude_exact q11EdgeS004G008082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082F01AtanArgument = N3.frac (315106942295557391629) (54870562618750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (54870562618750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54870562618749999999 rfl
  have hInt7 : (0 : Int) * 54870562618750000000 ≤ (315106942295557391629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 315106942295557391629 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G008082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G008082F01AtanPositive.lo = N3.frac (2517000915251247826200676204952993413799839900887400609384632124072175744574600927952240267161931970882125120097730516256641768536940027382465295374789471055282038789266181) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f778d8f9f11c04ea
  have hBridge10 : q11EdgeS004G008082F01AtanPositive.hi = N3.frac (2517000915252885287701497744126203508111695209588134663401302425462753290688429365839263625786533934740870576311309140405798662753547307021054760534933249087294798611981563) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_96bbb2bc0d486684
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1537548133534 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (2517000915251247826200676204952993413799839900887400609384632124072175744574600927952240267161931970882125120097730516256641768536940027382465295374789471055282038789266181 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 331741323031591694777082630147077243208644022375618748630106969229928651740057175637115942767991857234721019427895174922712795946514672181293002012406951962030907857043456 rfl
  have hInt13 : (2517000915251247826200676204952993413799839900887400609384632124072175744574600927952240267161931970882125120097730516256641768536940027382465295374789471055282038789266181 : Int) * 1099511627776 < ((1537548133534 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1468183969115401842023993174218147412694659700329579657647662313923029683941688006549369668911944089528727353210360970079853016078746650207466562504969048037969092142956543 rfl
  have hBridge14 : (rdn q11EdgeS004G008082F01AtanPositive.lo) = N3.frac (1537548133534) 1099511627776 := root129_rdn_cert (1537548133534 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1537548133536 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2517000915252885287701497744126203508111695209588134663401302425462753290688429365839263625786533934740870576311309140405798662753547307021054760534933249087294798611981563 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 332223991073420655593986833844361631436415677615094463822771762448179040418675022121344133503594605106839199187638808034657351477977172627459339671810342237953751030693887 rfl
  have hInt17 : (2517000915252885287701497744126203508111695209588134663401302425462753290688429365839263625786533934740870576311309140405798662753547307021054760534933249087294798611981563 : Int) * 1099511627776 ≤ (1537548133536 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1467701301073572881207088970520863024466888045090103942454997520704779295263070160065141478176341341656609173450617336967908460547284149761300224845565657762046248969306112 rfl
  have hBridge18 : (rup q11EdgeS004G008082F01AtanPositive.hi) = N3.frac (1537548133536) 1099511627776 := root129_rup_cert (1537548133536 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G008082F01AtanValue.lo = N3.frac (768774066767) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G008082F01AtanValue.hi = N3.frac (48048379173) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1537548133534 : Int) * 549755813888 = (768774066767 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G008082F01AtanPositive.lo) = q11EdgeS004G008082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1537548133536 : Int) * 34359738368 = (48048379173 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G008082F01AtanPositive.hi) = q11EdgeS004G008082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G008082F01 : EV := ⟨⟨((2282675797279 : Rat) / 1099511627776), ((2282675797285 : Rat) / 1099511627776)⟩, ⟨((2901914133323 : Rat) / 2199023255552), ((2901914133325 : Rat) / 2199023255552)⟩, ⟨((768774066767 : Rat) / 549755813888), ((48048379173 : Rat) / 34359738368)⟩⟩
theorem q11EdgeS004G008082F01AtU_exact : edge q11EdgeS004G008082F01U q11EdgeS004G008082Y = q11EdgeS004G008082F01 := by
  refine q11Edge082_exact q11EdgeS004G008082F01U q11EdgeS004G008082Y q11EdgeS004G008082F01LogArgument q11EdgeS004G008082F01AtanArgument q11EdgeS004G008082F01LogValue q11EdgeS004G008082F01AtanValue q11EdgeS004G008082F01
    q11EdgeS004G008082F01LogArgument_exact q11EdgeS004G008082F01AtanArgument_exact q11EdgeS004G008082F01LogValue_exact q11EdgeS004G008082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082F01U = N3.frac (315106942295557391629) (85473823748375605000) := rfl
  have hBridge5 : q11EdgeS004G008082Y = N3.frac (10974112523750000) (17094764749675121) := rfl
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
  have hInt17 : 0 < (85473823748375605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85473823748375604999 rfl
  have hInt18 : (0 : Int) * 85473823748375605000 ≤ (315106942295557391629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 315106942295557391629 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G008082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (17094764749675121 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17094764749675120 rfl
  have hInt22 : (0 : Int) * 17094764749675121 ≤ (10974112523750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10974112523750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G008082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G008082F01LogValue.lo = N3.frac (2901914133323) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G008082F01LogValue.hi = N3.frac (2901914133325) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2901914133323 : Int) * (2199023255552 : Int) = (2901914133323 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082F01LogValue.lo) = N3.frac (2901914133323) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2901914133325 : Int) * (2199023255552 : Int) = (2901914133325 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082F01LogValue.hi) = N3.frac (2901914133325) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G008082F01AtanValue.lo = N3.frac (768774066767) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G008082F01AtanValue.hi = N3.frac (48048379173) (34359738368) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2901914133323 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (702890877771 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082F01LogValue.lo) - (1 : Rat)) = N3.frac (702890877771) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (187958926163630774578797608960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (315106942295557391629 : Int) * (702890877771 : Int) * (187958926163630774578797608960000 : Int) = (221485795261860180715815017578959 : Int) * 85473823748375605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G008082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082F01LogValue.lo) - (1 : Rat))) = N3.frac (221485795261860180715815017578959) (187958926163630774578797608960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (17094764749675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (587371644261346170558742528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (10974112523750000 : Int) * (768774066767 : Int) * (587371644261346170558742528 : Int) = (527288319627622085826015625 : Int) * 17094764749675121 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G008082Y * q11EdgeS004G008082F01AtanValue.lo) = N3.frac (527288319627622085826015625) (587371644261346170558742528) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (187958926163630774578797608960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (587371644261346170558742528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (187958926163630774578797608960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((221485795261860180715815017578959 : Int) * 587371644261346170558742528 + (527288319627622085826015625 : Int) * 187958926163630774578797608960000) * (187958926163630774578797608960000 : Int) = (390218057542699248180140017578959 : Int) * 187958926163630774578797608960000 * 587371644261346170558742528 := rfl
  have hBridge57 : ((q11EdgeS004G008082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G008082Y * q11EdgeS004G008082F01AtanValue.lo)) = N3.frac (390218057542699248180140017578959) (187958926163630774578797608960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2901914133325 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (702890877773 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082F01LogValue.hi) - (1 : Rat)) = N3.frac (702890877773) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (187958926163630774578797608960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (315106942295557391629 : Int) * (702890877773 : Int) * (187958926163630774578797608960000 : Int) = (221485795262490394600406132362217 : Int) * 85473823748375605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G008082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082F01LogValue.hi) - (1 : Rat))) = N3.frac (221485795262490394600406132362217) (187958926163630774578797608960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (17094764749675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (36710727766334135659921408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (10974112523750000 : Int) * (48048379173 : Int) * (36710727766334135659921408 : Int) = (32955519976769247991171875 : Int) * 17094764749675121 * 34359738368 := rfl
  have hBridge72 : (q11EdgeS004G008082Y * q11EdgeS004G008082F01AtanValue.hi) = N3.frac (32955519976769247991171875) (36710727766334135659921408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (187958926163630774578797608960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (36710727766334135659921408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (187958926163630774578797608960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((221485795262490394600406132362217 : Int) * 36710727766334135659921408 + (32955519976769247991171875 : Int) * 187958926163630774578797608960000) * (187958926163630774578797608960000 : Int) = (390218057543548944315206132362217 : Int) * 187958926163630774578797608960000 * 36710727766334135659921408 := rfl
  have hBridge77 : ((q11EdgeS004G008082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G008082Y * q11EdgeS004G008082F01AtanValue.hi)) = N3.frac (390218057543548944315206132362217) (187958926163630774578797608960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (187958926163630774578797608960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (2282675797279 : Int) * 187958926163630774578797608960000 ≤ (390218057542699248180140017578959 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 91513816319998961891590677725184 rfl
  have hInt80 : (390218057542699248180140017578959 : Int) * 1099511627776 < ((2282675797279 : Int)+1) * 187958926163630774578797608960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 96445109843631812687206931234815 rfl
  have hBridge81 : (rdn ((q11EdgeS004G008082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G008082Y * q11EdgeS004G008082F01AtanValue.lo))) = N3.frac (2282675797279) 1099511627776 := root129_rdn_cert (2282675797279 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (187958926163630774578797608960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((2282675797285 : Int)-1) * 187958926163630774578797608960000 < (390218057543548944315206132362217 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85969966083364907717663645499391 rfl
  have hInt84 : (390218057543548944315206132362217 : Int) * 1099511627776 ≤ (2282675797285 : Int) * 187958926163630774578797608960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 101988960080265866861133963460608 rfl
  have hBridge85 : (rup ((q11EdgeS004G008082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G008082Y * q11EdgeS004G008082F01AtanValue.hi))) = N3.frac (2282675797285) 1099511627776 := root129_rup_cert (2282675797285 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G008082F01.g.lo = N3.frac (2282675797279) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2282675797279 : Int) * 1099511627776 = (2282675797279 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G008082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G008082Y * q11EdgeS004G008082F01AtanValue.lo))) = q11EdgeS004G008082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G008082F01.g.hi = N3.frac (2282675797285) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2282675797285 : Int) * 1099511627776 = (2282675797285 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G008082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G008082Y * q11EdgeS004G008082F01AtanValue.hi))) = q11EdgeS004G008082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G008082F01.l.lo = N3.frac (2901914133323) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2901914133323 : Int) * 2199023255552 = (2901914133323 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082F01LogValue.lo) = q11EdgeS004G008082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G008082F01.l.hi = N3.frac (2901914133325) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2901914133325 : Int) * 2199023255552 = (2901914133325 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082F01LogValue.hi) = q11EdgeS004G008082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G008082F01.a.lo = N3.frac (768774066767) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (768774066767 : Int) * 549755813888 = (768774066767 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G008082F01AtanValue.lo = q11EdgeS004G008082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G008082F01.a.hi = N3.frac (48048379173) (34359738368) := rfl
  have hInt112 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (48048379173 : Int) * 34359738368 = (48048379173 : Int) * 34359738368 := rfl
  have hBridge115 : q11EdgeS004G008082F01AtanValue.hi = q11EdgeS004G008082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G008082F01_exact : edge (q11EdgeS004G008082X + frequencyEdge 1) q11EdgeS004G008082Y = q11EdgeS004G008082F01 := by
  rw [q11EdgeS004G008082F01U_exact]
  exact q11EdgeS004G008082F01AtU_exact

end Li2Lean.P0.Q11Data
end
