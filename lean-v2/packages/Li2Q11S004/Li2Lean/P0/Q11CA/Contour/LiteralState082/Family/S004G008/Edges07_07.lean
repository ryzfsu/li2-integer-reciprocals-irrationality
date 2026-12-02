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
def q11EdgeS004G008082P07U : Rat := ((11342269369508928563 : Rat) / 10684227968546950625)
def q11EdgeS004G008082P07LogArgument : Rat := ((175690490733284293767437845838737244969 : Rat) / 114152727283880899353779314986187890625)
def q11EdgeS004G008082P07AtanArgument : Rat := ((11342269369508928563 : Rat) / 6858820327343750000)
theorem q11EdgeS004G008082P07U_exact : q11EdgeS004G008082X - pinnedEdge 7 = q11EdgeS004G008082P07U := by
  have hBridge1 : q11EdgeS004G008082X = N3.frac (186896206672993984129) (85473823748375605000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10684227968546950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((186896206672993984129 : Int) * 32 - (36 : Int) * 85473823748375605000) * (10684227968546950625 : Int) = (11342269369508928563 : Int) * 85473823748375605000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G008082X - pinnedEdge 7) = N3.frac (11342269369508928563) (10684227968546950625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G008082P07U = N3.frac (11342269369508928563) (10684227968546950625) := rfl
  have hInt9 : (10684227968546950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10684227968546950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (11342269369508928563 : Int) * 10684227968546950625 = (11342269369508928563 : Int) * 10684227968546950625 := rfl
  have hBridge12 : (q11EdgeS004G008082X - pinnedEdge 7) = q11EdgeS004G008082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G008082P07LogArgument_exact : q11EdgeS004G008082P07U ^ 2 + q11EdgeS004G008082Y ^ 2 = q11EdgeS004G008082P07LogArgument := by
  have hBridge1 : q11EdgeS004G008082P07U = N3.frac (11342269369508928563) (10684227968546950625) := rfl
  have hInt2 : (10684227968546950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (10684227968546950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (114152727283880899353779314986187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11342269369508928563 : Int) * (11342269369508928563 : Int) * (114152727283880899353779314986187890625 : Int) = (128647074450500467863507181776237244969 : Int) * 10684227968546950625 * 10684227968546950625 := rfl
  have hBridge6 : (q11EdgeS004G008082P07U * q11EdgeS004G008082P07U) = N3.frac (128647074450500467863507181776237244969) (114152727283880899353779314986187890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P07U ^ 2) = (q11EdgeS004G008082P07U * q11EdgeS004G008082P07U) := pow_two q11EdgeS004G008082P07U
  have hBridge8 : (q11EdgeS004G008082P07U ^ 2) = N3.frac (128647074450500467863507181776237244969) (114152727283880899353779314986187890625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082Y = N3.frac (10974112523750000) (17094764749675121) := rfl
  have hInt10 : (17094764749675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (17094764749675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (292230981846735102345675046364641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10974112523750000 : Int) * (10974112523750000 : Int) * (292230981846735102345675046364641 : Int) = (120431145683926594314062500000000 : Int) * 17094764749675121 * 17094764749675121 := rfl
  have hBridge14 : (q11EdgeS004G008082Y * q11EdgeS004G008082Y) = N3.frac (120431145683926594314062500000000) (292230981846735102345675046364641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G008082Y ^ 2) = (q11EdgeS004G008082Y * q11EdgeS004G008082Y) := pow_two q11EdgeS004G008082Y
  have hBridge16 : (q11EdgeS004G008082Y ^ 2) = N3.frac (120431145683926594314062500000000) (292230981846735102345675046364641) := hBridge15.trans hBridge14
  have hInt17 : (114152727283880899353779314986187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (292230981846735102345675046364641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (114152727283880899353779314986187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((128647074450500467863507181776237244969 : Int) * 292230981846735102345675046364641 + (120431145683926594314062500000000 : Int) * 114152727283880899353779314986187890625) * (114152727283880899353779314986187890625 : Int) = (175690490733284293767437845838737244969 : Int) * 114152727283880899353779314986187890625 * 292230981846735102345675046364641 := rfl
  have hBridge21 : ((q11EdgeS004G008082P07U ^ 2) + (q11EdgeS004G008082Y ^ 2)) = N3.frac (175690490733284293767437845838737244969) (114152727283880899353779314986187890625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G008082P07LogArgument = N3.frac (175690490733284293767437845838737244969) (114152727283880899353779314986187890625) := rfl
  have hInt23 : (114152727283880899353779314986187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (114152727283880899353779314986187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (175690490733284293767437845838737244969 : Int) * 114152727283880899353779314986187890625 = (175690490733284293767437845838737244969 : Int) * 114152727283880899353779314986187890625 := rfl
  have hBridge26 : ((q11EdgeS004G008082P07U ^ 2) + (q11EdgeS004G008082Y ^ 2)) = q11EdgeS004G008082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G008082P07AtanArgument_exact : q11EdgeS004G008082P07U / q11EdgeS004G008082Y = q11EdgeS004G008082P07AtanArgument := by
  have hBridge1 : q11EdgeS004G008082P07U = N3.frac (11342269369508928563) (10684227968546950625) := rfl
  have hBridge2 : q11EdgeS004G008082Y = N3.frac (10974112523750000) (17094764749675121) := rfl
  have hInt3 : (10684227968546950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17094764749675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6858820327343750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (10974112523750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (11342269369508928563 : Int) * 17094764749675121 * (6858820327343750000 : Int) = (11342269369508928563 : Int) * 10684227968546950625 * (10974112523750000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G008082P07U / q11EdgeS004G008082Y) = N3.frac (11342269369508928563) (6858820327343750000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G008082P07AtanArgument = N3.frac (11342269369508928563) (6858820327343750000) := rfl
  have hInt10 : (6858820327343750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6858820327343750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (11342269369508928563 : Int) * 6858820327343750000 = (11342269369508928563 : Int) * 6858820327343750000 := rfl
  have hBridge13 : (q11EdgeS004G008082P07U / q11EdgeS004G008082Y) = q11EdgeS004G008082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G008082P07LogK : Int := 1
def q11EdgeS004G008082P07LogDown : Rat := ((846119676889 : Rat) / 1099511627776)
def q11EdgeS004G008082P07LogUp : Rat := ((423059838445 : Rat) / 549755813888)
def q11EdgeS004G008082P07LogY : Rat := ((-253391950887 : Rat) / 1945631304665)
theorem q11EdgeS004G008082P07LogK_exact : logRed q11EdgeS004G008082P07LogArgument = q11EdgeS004G008082P07LogK := by
  have hBridge1 : q11EdgeS004G008082P07LogArgument = N3.frac (175690490733284293767437845838737244969) (114152727283880899353779314986187890625) := rfl
  have hInt2 : (114152727283880899353779314986187890625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (561060385635933503667277342374143004 : Int) * 175690490733284293767437845838737244969 + (-863518347995720875517389625657396027 : Int) * 114152727283880899353779314986187890625 = 1 := rfl
  have hBridge4 : q11EdgeS004G008082P07LogArgument.num = (175690490733284293767437845838737244969 : Int) ∧ q11EdgeS004G008082P07LogArgument.den = (114152727283880899353779314986187890625 : Nat) := N3.canonical hInt2 (561060385635933503667277342374143004) (-863518347995720875517389625657396027) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 127 ≤ 175690490733284293767437845838737244969 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (175690490733284293767437845838737244969 : Nat) < 2 ^ (127 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 175690490733284293767437845838737244969 = 127 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 126 ≤ 114152727283880899353779314986187890625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (114152727283880899353779314986187890625 : Nat) < 2 ^ (126 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 114152727283880899353779314986187890625 = 126 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (114152727283880899353779314986187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (228305454567761798707558629972375781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (175690490733284293767437845838737244969 : Int) * 1 * (228305454567761798707558629972375781250 : Int) = (175690490733284293767437845838737244969 : Int) * 114152727283880899353779314986187890625 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G008082P07LogArgument / pow2z (1 : Int)) = N3.frac (175690490733284293767437845838737244969) (228305454567761798707558629972375781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (228305454567761798707558629972375781250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 228305454567761798707558629972375781249 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (175690490733284293767437845838737244969 : Int) * 3 ≤ (4 : Int) * 228305454567761798707558629972375781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 386150346071194313527920982373291390093 rfl
  have hBridge42 : (q11EdgeS004G008082P07LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (228305454567761798707558629972375781250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 228305454567761798707558629972375781249 rfl
  have hInt45 : (2 : Int) * 228305454567761798707558629972375781250 ≤ (175690490733284293767437845838737244969 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70460563064329283887196277571460172407 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G008082P07LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (127 : Int) - 126 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G008082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G008082P07LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 175690490733284293767437845838737244969 : Int) - (Nat.log2 114152727283880899353779314986187890625 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G008082P07LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G008082P07LogDown_exact : rdn (q11EdgeS004G008082P07LogArgument / pow2z q11EdgeS004G008082P07LogK) = q11EdgeS004G008082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G008082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G008082P07LogK]
  have hBridge8 : pow2z q11EdgeS004G008082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082P07LogArgument = N3.frac (175690490733284293767437845838737244969) (114152727283880899353779314986187890625) := rfl
  have hInt10 : (114152727283880899353779314986187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (228305454567761798707558629972375781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (175690490733284293767437845838737244969 : Int) * 1 * (228305454567761798707558629972375781250 : Int) = (175690490733284293767437845838737244969 : Int) * 114152727283880899353779314986187890625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082P07LogArgument / pow2z q11EdgeS004G008082P07LogK) = N3.frac (175690490733284293767437845838737244969) (228305454567761798707558629972375781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (228305454567761798707558629972375781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (846119676889 : Int) * 228305454567761798707558629972375781250 ≤ (175690490733284293767437845838737244969 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46775424453191668806829185283912127694 rfl
  have hInt18 : (175690490733284293767437845838737244969 : Int) * 1099511627776 < ((846119676889 : Int)+1) * 228305454567761798707558629972375781250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 181530030114570129900729444688463653555 rfl
  have hBridge19 : (rdn (q11EdgeS004G008082P07LogArgument / pow2z q11EdgeS004G008082P07LogK)) = N3.frac (846119676889) 1099511627776 := root129_rdn_cert (846119676889 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G008082P07LogDown = N3.frac (846119676889) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (846119676889 : Int) * 1099511627776 = (846119676889 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G008082P07LogArgument / pow2z q11EdgeS004G008082P07LogK)) = q11EdgeS004G008082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G008082P07LogUp_exact : rup (q11EdgeS004G008082P07LogArgument / pow2z q11EdgeS004G008082P07LogK) = q11EdgeS004G008082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G008082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G008082P07LogK]
  have hBridge8 : pow2z q11EdgeS004G008082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082P07LogArgument = N3.frac (175690490733284293767437845838737244969) (114152727283880899353779314986187890625) := rfl
  have hInt10 : (114152727283880899353779314986187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (228305454567761798707558629972375781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (175690490733284293767437845838737244969 : Int) * 1 * (228305454567761798707558629972375781250 : Int) = (175690490733284293767437845838737244969 : Int) * 114152727283880899353779314986187890625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082P07LogArgument / pow2z q11EdgeS004G008082P07LogK) = N3.frac (175690490733284293767437845838737244969) (228305454567761798707558629972375781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (228305454567761798707558629972375781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((846119676890 : Int)-1) * 228305454567761798707558629972375781250 < (175690490733284293767437845838737244969 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46775424453191668806829185283912127693 rfl
  have hInt18 : (175690490733284293767437845838737244969 : Int) * 1099511627776 ≤ (846119676890 : Int) * 228305454567761798707558629972375781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 181530030114570129900729444688463653556 rfl
  have hBridge19 : (rup (q11EdgeS004G008082P07LogArgument / pow2z q11EdgeS004G008082P07LogK)) = N3.frac (846119676890) 1099511627776 := root129_rup_cert (846119676890 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G008082P07LogUp = N3.frac (423059838445) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (846119676890 : Int) * 549755813888 = (423059838445 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G008082P07LogArgument / pow2z q11EdgeS004G008082P07LogK)) = q11EdgeS004G008082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G008082P07LogY_exact : logCoordinate q11EdgeS004G008082P07LogDown = q11EdgeS004G008082P07LogY := by
  have hBridge1 : q11EdgeS004G008082P07LogDown = N3.frac (846119676889) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((846119676889 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-253391950887 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G008082P07LogDown - (1 : Rat)) = N3.frac (-253391950887) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((846119676889 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1945631304665 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G008082P07LogDown + (1 : Rat)) = N3.frac (1945631304665) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1945631304665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1945631304665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-253391950887 : Int) * 1099511627776 * (1945631304665 : Int) = (-253391950887 : Int) * 1099511627776 * (1945631304665 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G008082P07LogDown - (1 : Rat)) / (q11EdgeS004G008082P07LogDown + (1 : Rat))) = N3.frac (-253391950887) (1945631304665) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G008082P07LogDown = ((q11EdgeS004G008082P07LogDown - (1 : Rat)) / (q11EdgeS004G008082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G008082P07LogDown = N3.frac (-253391950887) (1945631304665) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G008082P07LogY = N3.frac (-253391950887) (1945631304665) := rfl
  have hInt23 : (1945631304665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1945631304665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-253391950887 : Int) * 1945631304665 = (-253391950887 : Int) * 1945631304665 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G008082P07LogDown = q11EdgeS004G008082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G008082P07LogH0 : Rat := ((60196306656221497856008213580631763737134595796708750704171380436408039772358862875775751275950682514849467782379960126907868 : Rat) / 59854413338309117426595640428988862923945175141464826882476717456648380226295008482905530676821074394197025936641030986328125)
def q11EdgeS004G008082P07LogH1 : Rat := ((15974461875279933786344061368218871199317961664493296282193587961679099965305913919469296434624679341 : Rat) / 47434720125626187235380986698809543865994872678313107300661836296197923826517447078782621734402734375)
def q11EdgeS004G008082P07LogH2 : Rat := ((845636147620319931732921596733708043634637180047450794758346725428738430688 : Rat) / 4176899223563122588817539929841759527067176922134164213021423754908640828125)
def q11EdgeS004G008082P07LogH3 : Rat := ((159736883989341719961061212178793213791220371536727 : Rat) / 1103399814161245968370013275602138916753368495198125)
def q11EdgeS004G008082P07LogH4 : Rat := ((42218160237585608939165396 : Rat) / 374762636195550575025460275)
def q11EdgeS004G008082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G008082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G008082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G008082P07LogP1 : Rat := ((64207480774319820086769 : Rat) / 3785481173692430050762225)
def q11EdgeS004G008082P07LogP2 : Rat := ((4122600587384649323220821443446312930688859361 : Rat) / 14329867716379817771039133449378427490303486950625)
def q11EdgeS004G008082P07LogP3 : Rat := ((264701797954699468841004293499897186038982987625283463097776657894609 : Rat) / 54245444461858734919708310777165708143729570417326807961317191622190140625)
def q11EdgeS004G008082P07LogP4 : Rat := ((16995835603104255620546577528602149948586940053195034347669466254340234426006202679237328321 : Rat) / 205345108768944533486497777916924432320324124148541590046155135481376293621287649691699661187890625)
def q11EdgeS004G008082P07LogP5 : Rat := ((1091259787729816797091122278517539340283364567108847729207009923593143979972841195328851151804739083072365961084849 : Rat) / 777330043354663862683060265311543674336950326512530219252944382553875067873961149128643255543130836288273064112221181640625)
def q11EdgeS004G008082P07LogP6 : Rat := ((70067041840450539905769763353572136806947842571171970011252659739356595621646645459160813006364070931314603541541083930973404484551262881 : Rat) / 2942568244864600495309254358828066775166049781974795502181652672943644315460051439893772134691383613007475852463828876199106644160539840957275390625)
theorem q11EdgeS004G008082P07LogH6_exact : hsum (q11EdgeS004G008082P07LogY ^ 2) 6 0 = q11EdgeS004G008082P07LogH6 := by
  have hBridge1 : q11EdgeS004G008082P07LogY = N3.frac (-253391950887) (1945631304665) := rfl
  have hInt2 : (1945631304665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1945631304665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3785481173692430050762225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-253391950887 : Int) * (-253391950887 : Int) * (3785481173692430050762225 : Int) = (64207480774319820086769 : Int) * 1945631304665 * 1945631304665 := rfl
  have hBridge6 : (q11EdgeS004G008082P07LogY * q11EdgeS004G008082P07LogY) = N3.frac (64207480774319820086769) (3785481173692430050762225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P07LogY ^ 2) = (q11EdgeS004G008082P07LogY * q11EdgeS004G008082P07LogY) := pow_two q11EdgeS004G008082P07LogY
  have hBridge8 : (q11EdgeS004G008082P07LogY ^ 2) = N3.frac (64207480774319820086769) (3785481173692430050762225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G008082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G008082P07LogH5_exact : hsum (q11EdgeS004G008082P07LogY ^ 2) 5 1 = q11EdgeS004G008082P07LogH5 := by
  have hBridge1 : q11EdgeS004G008082P07LogY = N3.frac (-253391950887) (1945631304665) := rfl
  have hInt2 : (1945631304665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1945631304665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3785481173692430050762225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-253391950887 : Int) * (-253391950887 : Int) * (3785481173692430050762225 : Int) = (64207480774319820086769 : Int) * 1945631304665 * 1945631304665 := rfl
  have hBridge6 : (q11EdgeS004G008082P07LogY * q11EdgeS004G008082P07LogY) = N3.frac (64207480774319820086769) (3785481173692430050762225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P07LogY ^ 2) = (q11EdgeS004G008082P07LogY * q11EdgeS004G008082P07LogY) := pow_two q11EdgeS004G008082P07LogY
  have hBridge8 : (q11EdgeS004G008082P07LogY ^ 2) = N3.frac (64207480774319820086769) (3785481173692430050762225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G008082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3785481173692430050762225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (64207480774319820086769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3785481173692430050762225 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G008082P07LogY ^ 2) * q11EdgeS004G008082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G008082P07LogY ^ 2) * q11EdgeS004G008082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G008082P07LogY ^ 2) * q11EdgeS004G008082P07LogH6)) = q11EdgeS004G008082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G008082P07LogY ^ 2) 5 0 q11EdgeS004G008082P07LogH6 q11EdgeS004G008082P07LogH5 q11EdgeS004G008082P07LogH6_exact hBridge32
theorem q11EdgeS004G008082P07LogH4_exact : hsum (q11EdgeS004G008082P07LogY ^ 2) 4 2 = q11EdgeS004G008082P07LogH4 := by
  have hBridge1 : q11EdgeS004G008082P07LogY = N3.frac (-253391950887) (1945631304665) := rfl
  have hInt2 : (1945631304665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1945631304665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3785481173692430050762225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-253391950887 : Int) * (-253391950887 : Int) * (3785481173692430050762225 : Int) = (64207480774319820086769 : Int) * 1945631304665 * 1945631304665 := rfl
  have hBridge6 : (q11EdgeS004G008082P07LogY * q11EdgeS004G008082P07LogY) = N3.frac (64207480774319820086769) (3785481173692430050762225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P07LogY ^ 2) = (q11EdgeS004G008082P07LogY * q11EdgeS004G008082P07LogY) := pow_two q11EdgeS004G008082P07LogY
  have hBridge8 : (q11EdgeS004G008082P07LogY ^ 2) = N3.frac (64207480774319820086769) (3785481173692430050762225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082P07LogH4 = N3.frac (42218160237585608939165396) (374762636195550575025460275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G008082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3785481173692430050762225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (41640292910616730558384475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (64207480774319820086769 : Int) * (1 : Int) * (41640292910616730558384475 : Int) = (64207480774319820086769 : Int) * 3785481173692430050762225 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G008082P07LogY ^ 2) * q11EdgeS004G008082P07LogH5) = N3.frac (64207480774319820086769) (41640292910616730558384475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (41640292910616730558384475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (374762636195550575025460275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 41640292910616730558384475 + (64207480774319820086769 : Int) * 9) * (374762636195550575025460275 : Int) = (42218160237585608939165396 : Int) * 9 * 41640292910616730558384475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G008082P07LogY ^ 2) * q11EdgeS004G008082P07LogH5)) = N3.frac (42218160237585608939165396) (374762636195550575025460275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (374762636195550575025460275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (374762636195550575025460275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (42218160237585608939165396 : Int) * 374762636195550575025460275 = (42218160237585608939165396 : Int) * 374762636195550575025460275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G008082P07LogY ^ 2) * q11EdgeS004G008082P07LogH5)) = q11EdgeS004G008082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G008082P07LogY ^ 2) 4 1 q11EdgeS004G008082P07LogH5 q11EdgeS004G008082P07LogH4 q11EdgeS004G008082P07LogH5_exact hBridge32
theorem q11EdgeS004G008082P07LogH3_exact : hsum (q11EdgeS004G008082P07LogY ^ 2) 3 3 = q11EdgeS004G008082P07LogH3 := by
  have hBridge1 : q11EdgeS004G008082P07LogY = N3.frac (-253391950887) (1945631304665) := rfl
  have hInt2 : (1945631304665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1945631304665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3785481173692430050762225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-253391950887 : Int) * (-253391950887 : Int) * (3785481173692430050762225 : Int) = (64207480774319820086769 : Int) * 1945631304665 * 1945631304665 := rfl
  have hBridge6 : (q11EdgeS004G008082P07LogY * q11EdgeS004G008082P07LogY) = N3.frac (64207480774319820086769) (3785481173692430050762225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P07LogY ^ 2) = (q11EdgeS004G008082P07LogY * q11EdgeS004G008082P07LogY) := pow_two q11EdgeS004G008082P07LogY
  have hBridge8 : (q11EdgeS004G008082P07LogY ^ 2) = N3.frac (64207480774319820086769) (3785481173692430050762225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082P07LogH3 = N3.frac (159736883989341719961061212178793213791220371536727) (1103399814161245968370013275602138916753368495198125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G008082P07LogH4 = N3.frac (42218160237585608939165396) (374762636195550575025460275) := rfl
  have hInt19 : (3785481173692430050762225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (374762636195550575025460275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (157628544880177995481430467943162702393338356456875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (64207480774319820086769 : Int) * (42218160237585608939165396 : Int) * (157628544880177995481430467943162702393338356456875 : Int) = (301191301309103497090106319375787342554573582836 : Int) * 3785481173692430050762225 * 374762636195550575025460275 := rfl
  have hBridge23 : ((q11EdgeS004G008082P07LogY ^ 2) * q11EdgeS004G008082P07LogH4) = N3.frac (301191301309103497090106319375787342554573582836) (157628544880177995481430467943162702393338356456875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (157628544880177995481430467943162702393338356456875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1103399814161245968370013275602138916753368495198125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 157628544880177995481430467943162702393338356456875 + (301191301309103497090106319375787342554573582836 : Int) * 7) * (1103399814161245968370013275602138916753368495198125 : Int) = (159736883989341719961061212178793213791220371536727 : Int) * 7 * 157628544880177995481430467943162702393338356456875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G008082P07LogY ^ 2) * q11EdgeS004G008082P07LogH4)) = N3.frac (159736883989341719961061212178793213791220371536727) (1103399814161245968370013275602138916753368495198125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1103399814161245968370013275602138916753368495198125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1103399814161245968370013275602138916753368495198125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (159736883989341719961061212178793213791220371536727 : Int) * 1103399814161245968370013275602138916753368495198125 = (159736883989341719961061212178793213791220371536727 : Int) * 1103399814161245968370013275602138916753368495198125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G008082P07LogY ^ 2) * q11EdgeS004G008082P07LogH4)) = q11EdgeS004G008082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G008082P07LogY ^ 2) 3 2 q11EdgeS004G008082P07LogH4 q11EdgeS004G008082P07LogH3 q11EdgeS004G008082P07LogH4_exact hBridge32
theorem q11EdgeS004G008082P07LogH2_exact : hsum (q11EdgeS004G008082P07LogY ^ 2) 2 4 = q11EdgeS004G008082P07LogH2 := by
  have hBridge1 : q11EdgeS004G008082P07LogY = N3.frac (-253391950887) (1945631304665) := rfl
  have hInt2 : (1945631304665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1945631304665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3785481173692430050762225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-253391950887 : Int) * (-253391950887 : Int) * (3785481173692430050762225 : Int) = (64207480774319820086769 : Int) * 1945631304665 * 1945631304665 := rfl
  have hBridge6 : (q11EdgeS004G008082P07LogY * q11EdgeS004G008082P07LogY) = N3.frac (64207480774319820086769) (3785481173692430050762225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P07LogY ^ 2) = (q11EdgeS004G008082P07LogY * q11EdgeS004G008082P07LogY) := pow_two q11EdgeS004G008082P07LogY
  have hBridge8 : (q11EdgeS004G008082P07LogY ^ 2) = N3.frac (64207480774319820086769) (3785481173692430050762225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082P07LogH2 = N3.frac (845636147620319931732921596733708043634637180047450794758346725428738430688) (4176899223563122588817539929841759527067176922134164213021423754908640828125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G008082P07LogH3 = N3.frac (159736883989341719961061212178793213791220371536727) (1103399814161245968370013275602138916753368495198125) := rfl
  have hInt19 : (3785481173692430050762225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1103399814161245968370013275602138916753368495198125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4176899223563122588817539929841759527067176922134164213021423754908640828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (64207480774319820086769 : Int) * (159736883989341719961061212178793213791220371536727 : Int) * (4176899223563122588817539929841759527067176922134164213021423754908640828125 : Int) = (10256302907695413969413610765356138221201795620617952154061974447010265063 : Int) * 3785481173692430050762225 * 1103399814161245968370013275602138916753368495198125 := rfl
  have hBridge23 : ((q11EdgeS004G008082P07LogY ^ 2) * q11EdgeS004G008082P07LogH3) = N3.frac (10256302907695413969413610765356138221201795620617952154061974447010265063) (4176899223563122588817539929841759527067176922134164213021423754908640828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4176899223563122588817539929841759527067176922134164213021423754908640828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4176899223563122588817539929841759527067176922134164213021423754908640828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4176899223563122588817539929841759527067176922134164213021423754908640828125 + (10256302907695413969413610765356138221201795620617952154061974447010265063 : Int) * 5) * (4176899223563122588817539929841759527067176922134164213021423754908640828125 : Int) = (845636147620319931732921596733708043634637180047450794758346725428738430688 : Int) * 5 * 4176899223563122588817539929841759527067176922134164213021423754908640828125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G008082P07LogY ^ 2) * q11EdgeS004G008082P07LogH3)) = N3.frac (845636147620319931732921596733708043634637180047450794758346725428738430688) (4176899223563122588817539929841759527067176922134164213021423754908640828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4176899223563122588817539929841759527067176922134164213021423754908640828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4176899223563122588817539929841759527067176922134164213021423754908640828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (845636147620319931732921596733708043634637180047450794758346725428738430688 : Int) * 4176899223563122588817539929841759527067176922134164213021423754908640828125 = (845636147620319931732921596733708043634637180047450794758346725428738430688 : Int) * 4176899223563122588817539929841759527067176922134164213021423754908640828125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G008082P07LogY ^ 2) * q11EdgeS004G008082P07LogH3)) = q11EdgeS004G008082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G008082P07LogY ^ 2) 2 3 q11EdgeS004G008082P07LogH3 q11EdgeS004G008082P07LogH2 q11EdgeS004G008082P07LogH3_exact hBridge32
theorem q11EdgeS004G008082P07LogH1_exact : hsum (q11EdgeS004G008082P07LogY ^ 2) 1 5 = q11EdgeS004G008082P07LogH1 := by
  have hBridge1 : q11EdgeS004G008082P07LogY = N3.frac (-253391950887) (1945631304665) := rfl
  have hInt2 : (1945631304665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1945631304665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3785481173692430050762225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-253391950887 : Int) * (-253391950887 : Int) * (3785481173692430050762225 : Int) = (64207480774319820086769 : Int) * 1945631304665 * 1945631304665 := rfl
  have hBridge6 : (q11EdgeS004G008082P07LogY * q11EdgeS004G008082P07LogY) = N3.frac (64207480774319820086769) (3785481173692430050762225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P07LogY ^ 2) = (q11EdgeS004G008082P07LogY * q11EdgeS004G008082P07LogY) := pow_two q11EdgeS004G008082P07LogY
  have hBridge8 : (q11EdgeS004G008082P07LogY ^ 2) = N3.frac (64207480774319820086769) (3785481173692430050762225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082P07LogH1 = N3.frac (15974461875279933786344061368218871199317961664493296282193587961679099965305913919469296434624679341) (47434720125626187235380986698809543865994872678313107300661836296197923826517447078782621734402734375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G008082P07LogH2 = N3.frac (845636147620319931732921596733708043634637180047450794758346725428738430688) (4176899223563122588817539929841759527067176922134164213021423754908640828125) := rfl
  have hInt19 : (3785481173692430050762225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4176899223563122588817539929841759527067176922134164213021423754908640828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15811573375208729078460328899603181288664957559437702433553945432065974608839149026260873911467578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (64207480774319820086769 : Int) * (845636147620319931732921596733708043634637180047450794758346725428738430688 : Int) * (15811573375208729078460328899603181288664957559437702433553945432065974608839149026260873911467578125 : Int) = (54296166690401569294577489538563303551001368351864616213214176537708452155588297736140841052367072 : Int) * 3785481173692430050762225 * 4176899223563122588817539929841759527067176922134164213021423754908640828125 := rfl
  have hBridge23 : ((q11EdgeS004G008082P07LogY ^ 2) * q11EdgeS004G008082P07LogH2) = N3.frac (54296166690401569294577489538563303551001368351864616213214176537708452155588297736140841052367072) (15811573375208729078460328899603181288664957559437702433553945432065974608839149026260873911467578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15811573375208729078460328899603181288664957559437702433553945432065974608839149026260873911467578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (47434720125626187235380986698809543865994872678313107300661836296197923826517447078782621734402734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15811573375208729078460328899603181288664957559437702433553945432065974608839149026260873911467578125 + (54296166690401569294577489538563303551001368351864616213214176537708452155588297736140841052367072 : Int) * 3) * (47434720125626187235380986698809543865994872678313107300661836296197923826517447078782621734402734375 : Int) = (15974461875279933786344061368218871199317961664493296282193587961679099965305913919469296434624679341 : Int) * 3 * 15811573375208729078460328899603181288664957559437702433553945432065974608839149026260873911467578125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G008082P07LogY ^ 2) * q11EdgeS004G008082P07LogH2)) = N3.frac (15974461875279933786344061368218871199317961664493296282193587961679099965305913919469296434624679341) (47434720125626187235380986698809543865994872678313107300661836296197923826517447078782621734402734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (47434720125626187235380986698809543865994872678313107300661836296197923826517447078782621734402734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (47434720125626187235380986698809543865994872678313107300661836296197923826517447078782621734402734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15974461875279933786344061368218871199317961664493296282193587961679099965305913919469296434624679341 : Int) * 47434720125626187235380986698809543865994872678313107300661836296197923826517447078782621734402734375 = (15974461875279933786344061368218871199317961664493296282193587961679099965305913919469296434624679341 : Int) * 47434720125626187235380986698809543865994872678313107300661836296197923826517447078782621734402734375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G008082P07LogY ^ 2) * q11EdgeS004G008082P07LogH2)) = q11EdgeS004G008082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G008082P07LogY ^ 2) 1 4 q11EdgeS004G008082P07LogH2 q11EdgeS004G008082P07LogH1 q11EdgeS004G008082P07LogH2_exact hBridge32
theorem q11EdgeS004G008082P07LogH0_exact : hsum (q11EdgeS004G008082P07LogY ^ 2) 0 6 = q11EdgeS004G008082P07LogH0 := by
  have hBridge1 : q11EdgeS004G008082P07LogY = N3.frac (-253391950887) (1945631304665) := rfl
  have hInt2 : (1945631304665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1945631304665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3785481173692430050762225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-253391950887 : Int) * (-253391950887 : Int) * (3785481173692430050762225 : Int) = (64207480774319820086769 : Int) * 1945631304665 * 1945631304665 := rfl
  have hBridge6 : (q11EdgeS004G008082P07LogY * q11EdgeS004G008082P07LogY) = N3.frac (64207480774319820086769) (3785481173692430050762225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P07LogY ^ 2) = (q11EdgeS004G008082P07LogY * q11EdgeS004G008082P07LogY) := pow_two q11EdgeS004G008082P07LogY
  have hBridge8 : (q11EdgeS004G008082P07LogY ^ 2) = N3.frac (64207480774319820086769) (3785481173692430050762225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082P07LogH0 = N3.frac (60196306656221497856008213580631763737134595796708750704171380436408039772358862875775751275950682514849467782379960126907868) (59854413338309117426595640428988862923945175141464826882476717456648380226295008482905530676821074394197025936641030986328125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G008082P07LogH1 = N3.frac (15974461875279933786344061368218871199317961664493296282193587961679099965305913919469296434624679341) (47434720125626187235380986698809543865994872678313107300661836296197923826517447078782621734402734375) := rfl
  have hInt19 : (3785481173692430050762225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (47434720125626187235380986698809543865994872678313107300661836296197923826517447078782621734402734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (59854413338309117426595640428988862923945175141464826882476717456648380226295008482905530676821074394197025936641030986328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (64207480774319820086769 : Int) * (15974461875279933786344061368218871199317961664493296282193587961679099965305913919469296434624679341 : Int) * (59854413338309117426595640428988862923945175141464826882476717456648380226295008482905530676821074394197025936641030986328125 : Int) = (341893317912380429412573151642900813189420655243923821694662979759659546063854392870220599129608120652441845738929140579743 : Int) * 3785481173692430050762225 * 47434720125626187235380986698809543865994872678313107300661836296197923826517447078782621734402734375 := rfl
  have hBridge23 : ((q11EdgeS004G008082P07LogY ^ 2) * q11EdgeS004G008082P07LogH1) = N3.frac (341893317912380429412573151642900813189420655243923821694662979759659546063854392870220599129608120652441845738929140579743) (59854413338309117426595640428988862923945175141464826882476717456648380226295008482905530676821074394197025936641030986328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (59854413338309117426595640428988862923945175141464826882476717456648380226295008482905530676821074394197025936641030986328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (59854413338309117426595640428988862923945175141464826882476717456648380226295008482905530676821074394197025936641030986328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 59854413338309117426595640428988862923945175141464826882476717456648380226295008482905530676821074394197025936641030986328125 + (341893317912380429412573151642900813189420655243923821694662979759659546063854392870220599129608120652441845738929140579743 : Int) * 1) * (59854413338309117426595640428988862923945175141464826882476717456648380226295008482905530676821074394197025936641030986328125 : Int) = (60196306656221497856008213580631763737134595796708750704171380436408039772358862875775751275950682514849467782379960126907868 : Int) * 1 * 59854413338309117426595640428988862923945175141464826882476717456648380226295008482905530676821074394197025936641030986328125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G008082P07LogY ^ 2) * q11EdgeS004G008082P07LogH1)) = N3.frac (60196306656221497856008213580631763737134595796708750704171380436408039772358862875775751275950682514849467782379960126907868) (59854413338309117426595640428988862923945175141464826882476717456648380226295008482905530676821074394197025936641030986328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (59854413338309117426595640428988862923945175141464826882476717456648380226295008482905530676821074394197025936641030986328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (59854413338309117426595640428988862923945175141464826882476717456648380226295008482905530676821074394197025936641030986328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (60196306656221497856008213580631763737134595796708750704171380436408039772358862875775751275950682514849467782379960126907868 : Int) * 59854413338309117426595640428988862923945175141464826882476717456648380226295008482905530676821074394197025936641030986328125 = (60196306656221497856008213580631763737134595796708750704171380436408039772358862875775751275950682514849467782379960126907868 : Int) * 59854413338309117426595640428988862923945175141464826882476717456648380226295008482905530676821074394197025936641030986328125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G008082P07LogY ^ 2) * q11EdgeS004G008082P07LogH1)) = q11EdgeS004G008082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G008082P07LogY ^ 2) 0 5 q11EdgeS004G008082P07LogH1 q11EdgeS004G008082P07LogH0 q11EdgeS004G008082P07LogH1_exact hBridge32
theorem q11EdgeS004G008082P07LogP0_exact : (q11EdgeS004G008082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G008082P07LogP0 := by
  have hBridge1 : q11EdgeS004G008082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G008082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G008082P07LogP1_exact : (q11EdgeS004G008082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G008082P07LogP1 := by
  have hBridge1 : q11EdgeS004G008082P07LogP1 = N3.frac (64207480774319820086769) (3785481173692430050762225) := rfl
  have hBridge2 : q11EdgeS004G008082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G008082P07LogY = N3.frac (-253391950887) (1945631304665) := rfl
  have hInt4 : (1945631304665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1945631304665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3785481173692430050762225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-253391950887 : Int) * (-253391950887 : Int) * (3785481173692430050762225 : Int) = (64207480774319820086769 : Int) * 1945631304665 * 1945631304665 := rfl
  have hBridge8 : (q11EdgeS004G008082P07LogY * q11EdgeS004G008082P07LogY) = N3.frac (64207480774319820086769) (3785481173692430050762225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P07LogY ^ 2) = (q11EdgeS004G008082P07LogY * q11EdgeS004G008082P07LogY) := pow_two q11EdgeS004G008082P07LogY
  have hBridge10 : (q11EdgeS004G008082P07LogY ^ 2) = N3.frac (64207480774319820086769) (3785481173692430050762225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3785481173692430050762225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3785481173692430050762225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (64207480774319820086769 : Int) * (3785481173692430050762225 : Int) = (64207480774319820086769 : Int) * 1 * 3785481173692430050762225 := rfl
  have hBridge15 : (q11EdgeS004G008082P07LogP0 * (q11EdgeS004G008082P07LogY ^ 2)) = N3.frac (64207480774319820086769) (3785481173692430050762225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3785481173692430050762225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3785481173692430050762225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (64207480774319820086769 : Int) * 3785481173692430050762225 = (64207480774319820086769 : Int) * 3785481173692430050762225 := rfl
  have hBridge19 : (q11EdgeS004G008082P07LogP0 * (q11EdgeS004G008082P07LogY ^ 2)) = q11EdgeS004G008082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P07LogY ^ 2) 0 q11EdgeS004G008082P07LogP0 q11EdgeS004G008082P07LogP1 q11EdgeS004G008082P07LogP0_exact hBridge19
theorem q11EdgeS004G008082P07LogP2_exact : (q11EdgeS004G008082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G008082P07LogP2 := by
  have hBridge1 : q11EdgeS004G008082P07LogP2 = N3.frac (4122600587384649323220821443446312930688859361) (14329867716379817771039133449378427490303486950625) := rfl
  have hBridge2 : q11EdgeS004G008082P07LogP1 = N3.frac (64207480774319820086769) (3785481173692430050762225) := rfl
  have hBridge3 : q11EdgeS004G008082P07LogY = N3.frac (-253391950887) (1945631304665) := rfl
  have hInt4 : (1945631304665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1945631304665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3785481173692430050762225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-253391950887 : Int) * (-253391950887 : Int) * (3785481173692430050762225 : Int) = (64207480774319820086769 : Int) * 1945631304665 * 1945631304665 := rfl
  have hBridge8 : (q11EdgeS004G008082P07LogY * q11EdgeS004G008082P07LogY) = N3.frac (64207480774319820086769) (3785481173692430050762225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P07LogY ^ 2) = (q11EdgeS004G008082P07LogY * q11EdgeS004G008082P07LogY) := pow_two q11EdgeS004G008082P07LogY
  have hBridge10 : (q11EdgeS004G008082P07LogY ^ 2) = N3.frac (64207480774319820086769) (3785481173692430050762225) := hBridge9.trans hBridge8
  have hInt11 : (3785481173692430050762225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3785481173692430050762225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14329867716379817771039133449378427490303486950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (64207480774319820086769 : Int) * (64207480774319820086769 : Int) * (14329867716379817771039133449378427490303486950625 : Int) = (4122600587384649323220821443446312930688859361 : Int) * 3785481173692430050762225 * 3785481173692430050762225 := rfl
  have hBridge15 : (q11EdgeS004G008082P07LogP1 * (q11EdgeS004G008082P07LogY ^ 2)) = N3.frac (4122600587384649323220821443446312930688859361) (14329867716379817771039133449378427490303486950625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14329867716379817771039133449378427490303486950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14329867716379817771039133449378427490303486950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4122600587384649323220821443446312930688859361 : Int) * 14329867716379817771039133449378427490303486950625 = (4122600587384649323220821443446312930688859361 : Int) * 14329867716379817771039133449378427490303486950625 := rfl
  have hBridge19 : (q11EdgeS004G008082P07LogP1 * (q11EdgeS004G008082P07LogY ^ 2)) = q11EdgeS004G008082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P07LogY ^ 2) 1 q11EdgeS004G008082P07LogP1 q11EdgeS004G008082P07LogP2 q11EdgeS004G008082P07LogP1_exact hBridge19
theorem q11EdgeS004G008082P07LogP3_exact : (q11EdgeS004G008082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G008082P07LogP3 := by
  have hBridge1 : q11EdgeS004G008082P07LogP3 = N3.frac (264701797954699468841004293499897186038982987625283463097776657894609) (54245444461858734919708310777165708143729570417326807961317191622190140625) := rfl
  have hBridge2 : q11EdgeS004G008082P07LogP2 = N3.frac (4122600587384649323220821443446312930688859361) (14329867716379817771039133449378427490303486950625) := rfl
  have hBridge3 : q11EdgeS004G008082P07LogY = N3.frac (-253391950887) (1945631304665) := rfl
  have hInt4 : (1945631304665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1945631304665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3785481173692430050762225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-253391950887 : Int) * (-253391950887 : Int) * (3785481173692430050762225 : Int) = (64207480774319820086769 : Int) * 1945631304665 * 1945631304665 := rfl
  have hBridge8 : (q11EdgeS004G008082P07LogY * q11EdgeS004G008082P07LogY) = N3.frac (64207480774319820086769) (3785481173692430050762225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P07LogY ^ 2) = (q11EdgeS004G008082P07LogY * q11EdgeS004G008082P07LogY) := pow_two q11EdgeS004G008082P07LogY
  have hBridge10 : (q11EdgeS004G008082P07LogY ^ 2) = N3.frac (64207480774319820086769) (3785481173692430050762225) := hBridge9.trans hBridge8
  have hInt11 : (14329867716379817771039133449378427490303486950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3785481173692430050762225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (54245444461858734919708310777165708143729570417326807961317191622190140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4122600587384649323220821443446312930688859361 : Int) * (64207480774319820086769 : Int) * (54245444461858734919708310777165708143729570417326807961317191622190140625 : Int) = (264701797954699468841004293499897186038982987625283463097776657894609 : Int) * 14329867716379817771039133449378427490303486950625 * 3785481173692430050762225 := rfl
  have hBridge15 : (q11EdgeS004G008082P07LogP2 * (q11EdgeS004G008082P07LogY ^ 2)) = N3.frac (264701797954699468841004293499897186038982987625283463097776657894609) (54245444461858734919708310777165708143729570417326807961317191622190140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (54245444461858734919708310777165708143729570417326807961317191622190140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (54245444461858734919708310777165708143729570417326807961317191622190140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (264701797954699468841004293499897186038982987625283463097776657894609 : Int) * 54245444461858734919708310777165708143729570417326807961317191622190140625 = (264701797954699468841004293499897186038982987625283463097776657894609 : Int) * 54245444461858734919708310777165708143729570417326807961317191622190140625 := rfl
  have hBridge19 : (q11EdgeS004G008082P07LogP2 * (q11EdgeS004G008082P07LogY ^ 2)) = q11EdgeS004G008082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P07LogY ^ 2) 2 q11EdgeS004G008082P07LogP2 q11EdgeS004G008082P07LogP3 q11EdgeS004G008082P07LogP2_exact hBridge19
theorem q11EdgeS004G008082P07LogP4_exact : (q11EdgeS004G008082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G008082P07LogP4 := by
  have hBridge1 : q11EdgeS004G008082P07LogP4 = N3.frac (16995835603104255620546577528602149948586940053195034347669466254340234426006202679237328321) (205345108768944533486497777916924432320324124148541590046155135481376293621287649691699661187890625) := rfl
  have hBridge2 : q11EdgeS004G008082P07LogP3 = N3.frac (264701797954699468841004293499897186038982987625283463097776657894609) (54245444461858734919708310777165708143729570417326807961317191622190140625) := rfl
  have hBridge3 : q11EdgeS004G008082P07LogY = N3.frac (-253391950887) (1945631304665) := rfl
  have hInt4 : (1945631304665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1945631304665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3785481173692430050762225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-253391950887 : Int) * (-253391950887 : Int) * (3785481173692430050762225 : Int) = (64207480774319820086769 : Int) * 1945631304665 * 1945631304665 := rfl
  have hBridge8 : (q11EdgeS004G008082P07LogY * q11EdgeS004G008082P07LogY) = N3.frac (64207480774319820086769) (3785481173692430050762225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P07LogY ^ 2) = (q11EdgeS004G008082P07LogY * q11EdgeS004G008082P07LogY) := pow_two q11EdgeS004G008082P07LogY
  have hBridge10 : (q11EdgeS004G008082P07LogY ^ 2) = N3.frac (64207480774319820086769) (3785481173692430050762225) := hBridge9.trans hBridge8
  have hInt11 : (54245444461858734919708310777165708143729570417326807961317191622190140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3785481173692430050762225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (205345108768944533486497777916924432320324124148541590046155135481376293621287649691699661187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (264701797954699468841004293499897186038982987625283463097776657894609 : Int) * (64207480774319820086769 : Int) * (205345108768944533486497777916924432320324124148541590046155135481376293621287649691699661187890625 : Int) = (16995835603104255620546577528602149948586940053195034347669466254340234426006202679237328321 : Int) * 54245444461858734919708310777165708143729570417326807961317191622190140625 * 3785481173692430050762225 := rfl
  have hBridge15 : (q11EdgeS004G008082P07LogP3 * (q11EdgeS004G008082P07LogY ^ 2)) = N3.frac (16995835603104255620546577528602149948586940053195034347669466254340234426006202679237328321) (205345108768944533486497777916924432320324124148541590046155135481376293621287649691699661187890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (205345108768944533486497777916924432320324124148541590046155135481376293621287649691699661187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (205345108768944533486497777916924432320324124148541590046155135481376293621287649691699661187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16995835603104255620546577528602149948586940053195034347669466254340234426006202679237328321 : Int) * 205345108768944533486497777916924432320324124148541590046155135481376293621287649691699661187890625 = (16995835603104255620546577528602149948586940053195034347669466254340234426006202679237328321 : Int) * 205345108768944533486497777916924432320324124148541590046155135481376293621287649691699661187890625 := rfl
  have hBridge19 : (q11EdgeS004G008082P07LogP3 * (q11EdgeS004G008082P07LogY ^ 2)) = q11EdgeS004G008082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P07LogY ^ 2) 3 q11EdgeS004G008082P07LogP3 q11EdgeS004G008082P07LogP4 q11EdgeS004G008082P07LogP3_exact hBridge19
theorem q11EdgeS004G008082P07LogP5_exact : (q11EdgeS004G008082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G008082P07LogP5 := by
  have hBridge1 : q11EdgeS004G008082P07LogP5 = N3.frac (1091259787729816797091122278517539340283364567108847729207009923593143979972841195328851151804739083072365961084849) (777330043354663862683060265311543674336950326512530219252944382553875067873961149128643255543130836288273064112221181640625) := rfl
  have hBridge2 : q11EdgeS004G008082P07LogP4 = N3.frac (16995835603104255620546577528602149948586940053195034347669466254340234426006202679237328321) (205345108768944533486497777916924432320324124148541590046155135481376293621287649691699661187890625) := rfl
  have hBridge3 : q11EdgeS004G008082P07LogY = N3.frac (-253391950887) (1945631304665) := rfl
  have hInt4 : (1945631304665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1945631304665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3785481173692430050762225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-253391950887 : Int) * (-253391950887 : Int) * (3785481173692430050762225 : Int) = (64207480774319820086769 : Int) * 1945631304665 * 1945631304665 := rfl
  have hBridge8 : (q11EdgeS004G008082P07LogY * q11EdgeS004G008082P07LogY) = N3.frac (64207480774319820086769) (3785481173692430050762225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P07LogY ^ 2) = (q11EdgeS004G008082P07LogY * q11EdgeS004G008082P07LogY) := pow_two q11EdgeS004G008082P07LogY
  have hBridge10 : (q11EdgeS004G008082P07LogY ^ 2) = N3.frac (64207480774319820086769) (3785481173692430050762225) := hBridge9.trans hBridge8
  have hInt11 : (205345108768944533486497777916924432320324124148541590046155135481376293621287649691699661187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3785481173692430050762225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (777330043354663862683060265311543674336950326512530219252944382553875067873961149128643255543130836288273064112221181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16995835603104255620546577528602149948586940053195034347669466254340234426006202679237328321 : Int) * (64207480774319820086769 : Int) * (777330043354663862683060265311543674336950326512530219252944382553875067873961149128643255543130836288273064112221181640625 : Int) = (1091259787729816797091122278517539340283364567108847729207009923593143979972841195328851151804739083072365961084849 : Int) * 205345108768944533486497777916924432320324124148541590046155135481376293621287649691699661187890625 * 3785481173692430050762225 := rfl
  have hBridge15 : (q11EdgeS004G008082P07LogP4 * (q11EdgeS004G008082P07LogY ^ 2)) = N3.frac (1091259787729816797091122278517539340283364567108847729207009923593143979972841195328851151804739083072365961084849) (777330043354663862683060265311543674336950326512530219252944382553875067873961149128643255543130836288273064112221181640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (777330043354663862683060265311543674336950326512530219252944382553875067873961149128643255543130836288273064112221181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (777330043354663862683060265311543674336950326512530219252944382553875067873961149128643255543130836288273064112221181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1091259787729816797091122278517539340283364567108847729207009923593143979972841195328851151804739083072365961084849 : Int) * 777330043354663862683060265311543674336950326512530219252944382553875067873961149128643255543130836288273064112221181640625 = (1091259787729816797091122278517539340283364567108847729207009923593143979972841195328851151804739083072365961084849 : Int) * 777330043354663862683060265311543674336950326512530219252944382553875067873961149128643255543130836288273064112221181640625 := rfl
  have hBridge19 : (q11EdgeS004G008082P07LogP4 * (q11EdgeS004G008082P07LogY ^ 2)) = q11EdgeS004G008082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P07LogY ^ 2) 4 q11EdgeS004G008082P07LogP4 q11EdgeS004G008082P07LogP5 q11EdgeS004G008082P07LogP4_exact hBridge19
theorem q11EdgeS004G008082P07LogP6_exact : (q11EdgeS004G008082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G008082P07LogP6 := by
  have hBridge1 : q11EdgeS004G008082P07LogP6 = N3.frac (70067041840450539905769763353572136806947842571171970011252659739356595621646645459160813006364070931314603541541083930973404484551262881) (2942568244864600495309254358828066775166049781974795502181652672943644315460051439893772134691383613007475852463828876199106644160539840957275390625) := rfl
  have hBridge2 : q11EdgeS004G008082P07LogP5 = N3.frac (1091259787729816797091122278517539340283364567108847729207009923593143979972841195328851151804739083072365961084849) (777330043354663862683060265311543674336950326512530219252944382553875067873961149128643255543130836288273064112221181640625) := rfl
  have hBridge3 : q11EdgeS004G008082P07LogY = N3.frac (-253391950887) (1945631304665) := rfl
  have hInt4 : (1945631304665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1945631304665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3785481173692430050762225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-253391950887 : Int) * (-253391950887 : Int) * (3785481173692430050762225 : Int) = (64207480774319820086769 : Int) * 1945631304665 * 1945631304665 := rfl
  have hBridge8 : (q11EdgeS004G008082P07LogY * q11EdgeS004G008082P07LogY) = N3.frac (64207480774319820086769) (3785481173692430050762225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P07LogY ^ 2) = (q11EdgeS004G008082P07LogY * q11EdgeS004G008082P07LogY) := pow_two q11EdgeS004G008082P07LogY
  have hBridge10 : (q11EdgeS004G008082P07LogY ^ 2) = N3.frac (64207480774319820086769) (3785481173692430050762225) := hBridge9.trans hBridge8
  have hInt11 : (777330043354663862683060265311543674336950326512530219252944382553875067873961149128643255543130836288273064112221181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3785481173692430050762225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2942568244864600495309254358828066775166049781974795502181652672943644315460051439893772134691383613007475852463828876199106644160539840957275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1091259787729816797091122278517539340283364567108847729207009923593143979972841195328851151804739083072365961084849 : Int) * (64207480774319820086769 : Int) * (2942568244864600495309254358828066775166049781974795502181652672943644315460051439893772134691383613007475852463828876199106644160539840957275390625 : Int) = (70067041840450539905769763353572136806947842571171970011252659739356595621646645459160813006364070931314603541541083930973404484551262881 : Int) * 777330043354663862683060265311543674336950326512530219252944382553875067873961149128643255543130836288273064112221181640625 * 3785481173692430050762225 := rfl
  have hBridge15 : (q11EdgeS004G008082P07LogP5 * (q11EdgeS004G008082P07LogY ^ 2)) = N3.frac (70067041840450539905769763353572136806947842571171970011252659739356595621646645459160813006364070931314603541541083930973404484551262881) (2942568244864600495309254358828066775166049781974795502181652672943644315460051439893772134691383613007475852463828876199106644160539840957275390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2942568244864600495309254358828066775166049781974795502181652672943644315460051439893772134691383613007475852463828876199106644160539840957275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2942568244864600495309254358828066775166049781974795502181652672943644315460051439893772134691383613007475852463828876199106644160539840957275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (70067041840450539905769763353572136806947842571171970011252659739356595621646645459160813006364070931314603541541083930973404484551262881 : Int) * 2942568244864600495309254358828066775166049781974795502181652672943644315460051439893772134691383613007475852463828876199106644160539840957275390625 = (70067041840450539905769763353572136806947842571171970011252659739356595621646645459160813006364070931314603541541083930973404484551262881 : Int) * 2942568244864600495309254358828066775166049781974795502181652672943644315460051439893772134691383613007475852463828876199106644160539840957275390625 := rfl
  have hBridge19 : (q11EdgeS004G008082P07LogP5 * (q11EdgeS004G008082P07LogY ^ 2)) = q11EdgeS004G008082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P07LogY ^ 2) 5 q11EdgeS004G008082P07LogP5 q11EdgeS004G008082P07LogP6 q11EdgeS004G008082P07LogP5_exact hBridge19
def q11EdgeS004G008082P07LogPositive : QI := ⟨((118523671965 : Rat) / 274877906944), ((118523671969 : Rat) / 274877906944)⟩
theorem q11EdgeS004G008082P07LogPositive_exact : logPos q11EdgeS004G008082P07LogArgument q11EdgeS004G008082P07LogK = q11EdgeS004G008082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G008082P07LogArgument q11EdgeS004G008082P07LogK q11EdgeS004G008082P07LogDown q11EdgeS004G008082P07LogUp q11EdgeS004G008082P07LogY q11EdgeS004G008082P07LogH0 q11EdgeS004G008082P07LogP6 q11EdgeS004G008082P07LogPositive
    q11EdgeS004G008082P07LogDown_exact q11EdgeS004G008082P07LogUp_exact q11EdgeS004G008082P07LogY_exact q11EdgeS004G008082P07LogH0_exact q11EdgeS004G008082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082P07LogDown = N3.frac (846119676889) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G008082P07LogUp = N3.frac (423059838445) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G008082P07LogY = N3.frac (-253391950887) (1945631304665) := rfl
  have hBridge7 : q11EdgeS004G008082P07LogH0 = N3.frac (60196306656221497856008213580631763737134595796708750704171380436408039772358862875775751275950682514849467782379960126907868) (59854413338309117426595640428988862923945175141464826882476717456648380226295008482905530676821074394197025936641030986328125) := rfl
  have hBridge8 : q11EdgeS004G008082P07LogP6 = N3.frac (70067041840450539905769763353572136806947842571171970011252659739356595621646645459160813006364070931314603541541083930973404484551262881) (2942568244864600495309254358828066775166049781974795502181652672943644315460051439893772134691383613007475852463828876199106644160539840957275390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (846119676889 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 846119676888 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G008082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1945631304665 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1945631304664 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-253391950887 : Int) * 1 < (0 : Int) * 1945631304665 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 253391950886 rfl
  have hBridge16 : q11EdgeS004G008082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G008082P07LogY) = N3.frac (253391950887) (1945631304665) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-253391950887) (1945631304665))
  have hInt18 : (1945631304665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (59854413338309117426595640428988862923945175141464826882476717456648380226295008482905530676821074394197025936641030986328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (116454620313372546163771963257254821657470297779420137066561540411665368597845345293772730000687567448348584078169732745700281621533203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-253391950887 : Int) * (60196306656221497856008213580631763737134595796708750704171380436408039772358862875775751275950682514849467782379960126907868 : Int) * (116454620313372546163771963257254821657470297779420137066561540411665368597845345293772730000687567448348584078169732745700281621533203125 : Int) = (-15253259579812068977723209053492050291312197076228220394674521097573298640689499641957736749341222928036865988510911660450456775429878916 : Int) * 1945631304665 * 59854413338309117426595640428988862923945175141464826882476717456648380226295008482905530676821074394197025936641030986328125 := rfl
  have hBridge22 : (q11EdgeS004G008082P07LogY * q11EdgeS004G008082P07LogH0) = N3.frac (-15253259579812068977723209053492050291312197076228220394674521097573298640689499641957736749341222928036865988510911660450456775429878916) (116454620313372546163771963257254821657470297779420137066561540411665368597845345293772730000687567448348584078169732745700281621533203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (116454620313372546163771963257254821657470297779420137066561540411665368597845345293772730000687567448348584078169732745700281621533203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (116454620313372546163771963257254821657470297779420137066561540411665368597845345293772730000687567448348584078169732745700281621533203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-15253259579812068977723209053492050291312197076228220394674521097573298640689499641957736749341222928036865988510911660450456775429878916 : Int) * (116454620313372546163771963257254821657470297779420137066561540411665368597845345293772730000687567448348584078169732745700281621533203125 : Int) = (-30506519159624137955446418106984100582624394152456440789349042195146597281378999283915473498682445856073731977021823320900913550859757832 : Int) * 1 * 116454620313372546163771963257254821657470297779420137066561540411665368597845345293772730000687567448348584078169732745700281621533203125 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G008082P07LogY * q11EdgeS004G008082P07LogH0)) = N3.frac (-30506519159624137955446418106984100582624394152456440789349042195146597281378999283915473498682445856073731977021823320900913550859757832) (116454620313372546163771963257254821657470297779420137066561540411665368597845345293772730000687567448348584078169732745700281621533203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1945631304665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2942568244864600495309254358828066775166049781974795502181652672943644315460051439893772134691383613007475852463828876199106644160539840957275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5725152893321711847962549770814989620186060659317960173056262743885227235508250712688531707427818806109736707227682431120568626385541034472415320785416259765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (253391950887 : Int) * (70067041840450539905769763353572136806947842571171970011252659739356595621646645459160813006364070931314603541541083930973404484551262881 : Int) * (5725152893321711847962549770814989620186060659317960173056262743885227235508250712688531707427818806109736707227682431120568626385541034472415320785416259765625 : Int) = (17754424424832817297755445483617963305797772725165015627122370794023168698739806020255978293543595479869054370944054603729957807252599154176178125447 : Int) * 1945631304665 * 2942568244864600495309254358828066775166049781974795502181652672943644315460051439893772134691383613007475852463828876199106644160539840957275390625 := rfl
  have hBridge32 : ((-q11EdgeS004G008082P07LogY) * q11EdgeS004G008082P07LogP6) = N3.frac (17754424424832817297755445483617963305797772725165015627122370794023168698739806020255978293543595479869054370944054603729957807252599154176178125447) (5725152893321711847962549770814989620186060659317960173056262743885227235508250712688531707427818806109736707227682431120568626385541034472415320785416259765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1945631304665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1945631304665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3785481173692430050762225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-253391950887 : Int) * (-253391950887 : Int) * (3785481173692430050762225 : Int) = (64207480774319820086769 : Int) * 1945631304665 * 1945631304665 := rfl
  have hBridge37 : (q11EdgeS004G008082P07LogY * q11EdgeS004G008082P07LogY) = N3.frac (64207480774319820086769) (3785481173692430050762225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G008082P07LogY ^ 2) = (q11EdgeS004G008082P07LogY * q11EdgeS004G008082P07LogY) := pow_two q11EdgeS004G008082P07LogY
  have hBridge39 : (q11EdgeS004G008082P07LogY ^ 2) = N3.frac (64207480774319820086769) (3785481173692430050762225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3785481173692430050762225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3785481173692430050762225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3785481173692430050762225 - (64207480774319820086769 : Int) * 1) * (3785481173692430050762225 : Int) = (3721273692918110230675456 : Int) * 1 * 3785481173692430050762225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G008082P07LogY ^ 2)) = N3.frac (3721273692918110230675456) (3785481173692430050762225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (5725152893321711847962549770814989620186060659317960173056262743885227235508250712688531707427818806109736707227682431120568626385541034472415320785416259765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3785481173692430050762225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5628045649232730261732899257258553991809903676524721093645840025956279679864734927442556912497391050862660657130277288101556839383120020333052454502400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3721273692918110230675456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (17754424424832817297755445483617963305797772725165015627122370794023168698739806020255978293543595479869054370944054603729957807252599154176178125447 : Int) * 3785481173692430050762225 * (5628045649232730261732899257258553991809903676524721093645840025956279679864734927442556912497391050862660657130277288101556839383120020333052454502400000000000 : Int) = (17754424424832817297755445483617963305797772725165015627122370794023168698739806020255978293543595479869054370944054603729957807252599154176178125447 : Int) * 5725152893321711847962549770814989620186060659317960173056262743885227235508250712688531707427818806109736707227682431120568626385541034472415320785416259765625 * (3721273692918110230675456 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G008082P07LogY) * q11EdgeS004G008082P07LogP6) / ((1 : Rat) - (q11EdgeS004G008082P07LogY ^ 2))) = N3.frac (17754424424832817297755445483617963305797772725165015627122370794023168698739806020255978293543595479869054370944054603729957807252599154176178125447) (5628045649232730261732899257258553991809903676524721093645840025956279679864734927442556912497391050862660657130277288101556839383120020333052454502400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (5628045649232730261732899257258553991809903676524721093645840025956279679864734927442556912497391050862660657130277288101556839383120020333052454502400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2814022824616365130866449628629276995904951838262360546822920012978139839932367463721278456248695525431330328565138644050778419691560010166526227251200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (17754424424832817297755445483617963305797772725165015627122370794023168698739806020255978293543595479869054370944054603729957807252599154176178125447 : Int) * (2814022824616365130866449628629276995904951838262360546822920012978139839932367463721278456248695525431330328565138644050778419691560010166526227251200000000000 : Int) = (17754424424832817297755445483617963305797772725165015627122370794023168698739806020255978293543595479869054370944054603729957807252599154176178125447 : Int) * 1 * 5628045649232730261732899257258553991809903676524721093645840025956279679864734927442556912497391050862660657130277288101556839383120020333052454502400000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G008082P07LogY) * q11EdgeS004G008082P07LogP6) / ((1 : Rat) - (q11EdgeS004G008082P07LogY ^ 2)))) = N3.frac (17754424424832817297755445483617963305797772725165015627122370794023168698739806020255978293543595479869054370944054603729957807252599154176178125447) (2814022824616365130866449628629276995904951838262360546822920012978139839932367463721278456248695525431330328565138644050778419691560010166526227251200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G008082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G008082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G008082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G008082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((423059838445 : Int) * 1099511627776 - (846119676889 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G008082P07LogUp - q11EdgeS004G008082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (846119676889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (846119676889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (846119676889 : Int) = (1 : Int) * 1099511627776 * (846119676889 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G008082P07LogUp - q11EdgeS004G008082P07LogDown) / q11EdgeS004G008082P07LogDown) = N3.frac (1) (846119676889) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (116454620313372546163771963257254821657470297779420137066561540411665368597845345293772730000687567448348584078169732745700281621533203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2814022824616365130866449628629276995904951838262360546822920012978139839932367463721278456248695525431330328565138644050778419691560010166526227251200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (43335951499092023015343324280890865736936258309240352421072968199863353534958458941307688226229911091642487059903135118381987663250024156564503899668480000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-30506519159624137955446418106984100582624394152456440789349042195146597281378999283915473498682445856073731977021823320900913550859757832 : Int) * 2814022824616365130866449628629276995904951838262360546822920012978139839932367463721278456248695525431330328565138644050778419691560010166526227251200000000000 - (17754424424832817297755445483617963305797772725165015627122370794023168698739806020255978293543595479869054370944054603729957807252599154176178125447 : Int) * 116454620313372546163771963257254821657470297779420137066561540411665368597845345293772730000687567448348584078169732745700281621533203125) * (43335951499092023015343324280890865736936258309240352421072968199863353534958458941307688226229911091642487059903135118381987663250024156564503899668480000000000 : Int) = (-11352310721394578188595341309831643597259254960719511644709529762750605599867025345481660817250620709837796605165874511760802737499808854446187243803448137749023 : Int) * 116454620313372546163771963257254821657470297779420137066561540411665368597845345293772730000687567448348584078169732745700281621533203125 * 2814022824616365130866449628629276995904951838262360546822920012978139839932367463721278456248695525431330328565138644050778419691560010166526227251200000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G008082P07LogY * q11EdgeS004G008082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G008082P07LogY) * q11EdgeS004G008082P07LogP6) / ((1 : Rat) - (q11EdgeS004G008082P07LogY ^ 2))))) = N3.frac (-11352310721394578188595341309831643597259254960719511644709529762750605599867025345481660817250620709837796605165874511760802737499808854446187243803448137749023) (43335951499092023015343324280890865736936258309240352421072968199863353534958458941307688226229911091642487059903135118381987663250024156564503899668480000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G008082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (43335951499092023015343324280890865736936258309240352421072968199863353534958458941307688226229911091642487059903135118381987663250024156564503899668480000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2116013256791602686296060755902874303561340737755876583060203525383952809324143502993539464171382377521605813471832769452245491369630085769751166976000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-11352310721394578188595341309831643597259254960719511644709529762750605599867025345481660817250620709837796605165874511760802737499808854446187243803448137749023 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 43335951499092023015343324280890865736936258309240352421072968199863353534958458941307688226229911091642487059903135118381987663250024156564503899668480000000000) * (2116013256791602686296060755902874303561340737755876583060203525383952809324143502993539464171382377521605813471832769452245491369630085769751166976000000000000000000000 : Int) = (912396576029472309376180101033998580517848591873036301891464703410848756740212347611480654649016988350692887215948600010035047948608204643866635670458852390446638541117 : Int) * 43335951499092023015343324280890865736936258309240352421072968199863353534958458941307688226229911091642487059903135118381987663250024156564503899668480000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G008082P07LogY * q11EdgeS004G008082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G008082P07LogY) * q11EdgeS004G008082P07LogP6) / ((1 : Rat) - (q11EdgeS004G008082P07LogY ^ 2))))) + ((q11EdgeS004G008082P07LogK : Rat) * L2.lo)) = N3.frac (912396576029472309376180101033998580517848591873036301891464703410848756740212347611480654649016988350692887215948600010035047948608204643866635670458852390446638541117) (2116013256791602686296060755902874303561340737755876583060203525383952809324143502993539464171382377521605813471832769452245491369630085769751166976000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (116454620313372546163771963257254821657470297779420137066561540411665368597845345293772730000687567448348584078169732745700281621533203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2814022824616365130866449628629276995904951838262360546822920012978139839932367463721278456248695525431330328565138644050778419691560010166526227251200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (216679757495460115076716621404454328684681291546201762105364840999316767674792294706538441131149555458212435299515675591909938316250120782822519498342400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-30506519159624137955446418106984100582624394152456440789349042195146597281378999283915473498682445856073731977021823320900913550859757832 : Int) * 2814022824616365130866449628629276995904951838262360546822920012978139839932367463721278456248695525431330328565138644050778419691560010166526227251200000000000 + (17754424424832817297755445483617963305797772725165015627122370794023168698739806020255978293543595479869054370944054603729957807252599154176178125447 : Int) * 116454620313372546163771963257254821657470297779420137066561540411665368597845345293772730000687567448348584078169732745700281621533203125) * (216679757495460115076716621404454328684681291546201762105364840999316767674792294706538441131149555458212435299515675591909938316250120782822519498342400000000000 : Int) = (-56761553604238709581552452685303879381819108454504701223872236407176182897055558747802373959133682891983269321929538185678629278524630769914035949274109257426277 : Int) * 116454620313372546163771963257254821657470297779420137066561540411665368597845345293772730000687567448348584078169732745700281621533203125 * 2814022824616365130866449628629276995904951838262360546822920012978139839932367463721278456248695525431330328565138644050778419691560010166526227251200000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G008082P07LogY * q11EdgeS004G008082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G008082P07LogY) * q11EdgeS004G008082P07LogP6) / ((1 : Rat) - (q11EdgeS004G008082P07LogY ^ 2))))) = N3.frac (-56761553604238709581552452685303879381819108454504701223872236407176182897055558747802373959133682891983269321929538185678629278524630769914035949274109257426277) (216679757495460115076716621404454328684681291546201762105364840999316767674792294706538441131149555458212435299515675591909938316250120782822519498342400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (216679757495460115076716621404454328684681291546201762105364840999316767674792294706538441131149555458212435299515675591909938316250120782822519498342400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (846119676889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (216679757495460115076716621404454328684681291546201762105364840999316767674792294706538441131149555458212435299515675591909938316250120782822519498342400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-56761553604238709581552452685303879381819108454504701223872236407176182897055558747802373959133682891983269321929538185678629278524630769914035949274109257426277 : Int) * 846119676889 + (1 : Int) * 216679757495460115076716621404454328684681291546201762105364840999316767674792294706538441131149555458212435299515675591909938316250120782822519498342400000000000) * (216679757495460115076716621404454328684681291546201762105364840999316767674792294706538441131149555458212435299515675591909938316250120782822519498342400000000000 : Int) = (-56761553603982623163266868118398202150616997430501041733028593060977286671140942358670326018473161221424758648160859100712922879968551156892608771392509257426277 : Int) * 216679757495460115076716621404454328684681291546201762105364840999316767674792294706538441131149555458212435299515675591909938316250120782822519498342400000000000 * 846119676889 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G008082P07LogY * q11EdgeS004G008082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G008082P07LogY) * q11EdgeS004G008082P07LogP6) / ((1 : Rat) - (q11EdgeS004G008082P07LogY ^ 2))))) + ((q11EdgeS004G008082P07LogUp - q11EdgeS004G008082P07LogDown) / q11EdgeS004G008082P07LogDown)) = N3.frac (-56761553603982623163266868118398202150616997430501041733028593060977286671140942358670326018473161221424758648160859100712922879968551156892608771392509257426277) (216679757495460115076716621404454328684681291546201762105364840999316767674792294706538441131149555458212435299515675591909938316250120782822519498342400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G008082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (216679757495460115076716621404454328684681291546201762105364840999316767674792294706538441131149555458212435299515675591909938316250120782822519498342400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2116013256791602686296060755902874303561340737755876583060203525383952809324143502993539464171382377521605813471832769452245491369630085769751166976000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-56761553603982623163266868118398202150616997430501041733028593060977286671140942358670326018473161221424758648160859100712922879968551156892608771392509257426277 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 216679757495460115076716621404454328684681291546201762105364840999316767674792294706538441131149555458212435299515675591909938316250120782822519498342400000000000) * (2116013256791602686296060755902874303561340737755876583060203525383952809324143502993539464171382377521605813471832769452245491369630085769751166976000000000000000000000 : Int) = (912396576058674143164525005216180962849450095725584845047751197984305232231418882862821424526504631148258930368289059126727462429370009242794735142538750360189417051843 : Int) * 216679757495460115076716621404454328684681291546201762105364840999316767674792294706538441131149555458212435299515675591909938316250120782822519498342400000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G008082P07LogY * q11EdgeS004G008082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G008082P07LogY) * q11EdgeS004G008082P07LogP6) / ((1 : Rat) - (q11EdgeS004G008082P07LogY ^ 2))))) + ((q11EdgeS004G008082P07LogUp - q11EdgeS004G008082P07LogDown) / q11EdgeS004G008082P07LogDown)) + ((q11EdgeS004G008082P07LogK : Rat) * L2.hi)) = N3.frac (912396576058674143164525005216180962849450095725584845047751197984305232231418882862821424526504631148258930368289059126727462429370009242794735142538750360189417051843) (2116013256791602686296060755902874303561340737755876583060203525383952809324143502993539464171382377521605813471832769452245491369630085769751166976000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2116013256791602686296060755902874303561340737755876583060203525383952809324143502993539464171382377521605813471832769452245491369630085769751166976000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (474094687860 : Int) * 2116013256791602686296060755902874303561340737755876583060203525383952809324143502993539464171382377521605813471832769452245491369630085769751166976000000000000000000000 ≤ (912396576029472309376180101033998580517848591873036301891464703410848756740212347611480654649016988350692887215948600010035047948608204643866635670458852390446638541117 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1177141203853226391463074559524382842357203489613149773134682031676818264624372355751589003937177416382886289400296097807317284971519623325497797288892254011050575265792 rfl
  have hInt115 : (912396576029472309376180101033998580517848591873036301891464703410848756740212347611480654649016988350692887215948600010035047948608204643866635670458852390446638541117 : Int) * 1099511627776 < ((474094687860 : Int)+1) * 2116013256791602686296060755902874303561340737755876583060203525383952809324143502993539464171382377521605813471832769452245491369630085769751166976000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 938872052938376294832986196378491461204137248142726809925521493707134544699771147241950460234204961138719524071536671644928206398110462444253369687107745988949424734207 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G008082P07LogY * q11EdgeS004G008082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G008082P07LogY) * q11EdgeS004G008082P07LogP6) / ((1 : Rat) - (q11EdgeS004G008082P07LogY ^ 2))))) + ((q11EdgeS004G008082P07LogK : Rat) * L2.lo))) = N3.frac (474094687860) 1099511627776 := root129_rdn_cert (474094687860 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2116013256791602686296060755902874303561340737755876583060203525383952809324143502993539464171382377521605813471832769452245491369630085769751166976000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((474094687876 : Int)-1) * 2116013256791602686296060755902874303561340737755876583060203525383952809324143502993539464171382377521605813471832769452245491369630085769751166976000000000000000000000 < (912396576058674143164525005216180962849450095725584845047751197984305232231418882862821424526504631148258930368289059126727462429370009242794735142538750360189417051843 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1544698154646488351288264474510019994822276195100949443097749320941872873173034985317963271043524310852115634860460334877720525521745812111845173688772250360427910791167 rfl
  have hInt119 : (912396576058674143164525005216180962849450095725584845047751197984305232231418882862821424526504631148258930368289059126727462429370009242794735142538750360189417051843 : Int) * 1099511627776 ≤ (474094687876 : Int) * 2116013256791602686296060755902874303561340737755876583060203525383952809324143502993539464171382377521605813471832769452245491369630085769751166976000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 571315102145114335007796281392854308739064542654927139962454204442079936151108517675576193127858066669490178611372434574524965847884273657905993287227749639572089208832 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G008082P07LogY * q11EdgeS004G008082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G008082P07LogY) * q11EdgeS004G008082P07LogP6) / ((1 : Rat) - (q11EdgeS004G008082P07LogY ^ 2))))) + ((q11EdgeS004G008082P07LogUp - q11EdgeS004G008082P07LogDown) / q11EdgeS004G008082P07LogDown)) + ((q11EdgeS004G008082P07LogK : Rat) * L2.hi))) = N3.frac (474094687876) 1099511627776 := root129_rup_cert (474094687876 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G008082P07LogPositive.lo = N3.frac (118523671965) (274877906944) := rfl
  have hBridge122 : q11EdgeS004G008082P07LogPositive.hi = N3.frac (118523671969) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (474094687860 : Int) * 274877906944 = (118523671965 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G008082P07LogY * q11EdgeS004G008082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G008082P07LogY) * q11EdgeS004G008082P07LogP6) / ((1 : Rat) - (q11EdgeS004G008082P07LogY ^ 2))))) + ((q11EdgeS004G008082P07LogK : Rat) * L2.lo))) = q11EdgeS004G008082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (474094687876 : Int) * 274877906944 = (118523671969 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G008082P07LogY * q11EdgeS004G008082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G008082P07LogY) * q11EdgeS004G008082P07LogP6) / ((1 : Rat) - (q11EdgeS004G008082P07LogY ^ 2))))) + ((q11EdgeS004G008082P07LogUp - q11EdgeS004G008082P07LogDown) / q11EdgeS004G008082P07LogDown)) + ((q11EdgeS004G008082P07LogK : Rat) * L2.hi))) = q11EdgeS004G008082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G008082P07LogValue : QI := ⟨((118523671965 : Rat) / 274877906944), ((118523671969 : Rat) / 274877906944)⟩
theorem q11EdgeS004G008082P07LogValue_exact : logI q11EdgeS004G008082P07LogArgument = q11EdgeS004G008082P07LogValue := by
  refine q11LogI082_exact q11EdgeS004G008082P07LogArgument q11EdgeS004G008082P07LogK q11EdgeS004G008082P07LogPositive q11EdgeS004G008082P07LogValue q11EdgeS004G008082P07LogK_exact q11EdgeS004G008082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082P07LogArgument = N3.frac (175690490733284293767437845838737244969) (114152727283880899353779314986187890625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (114152727283880899353779314986187890625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 114152727283880899353779314986187890624 rfl
  have hInt7 : (0 : Int) * 114152727283880899353779314986187890625 < (175690490733284293767437845838737244969 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175690490733284293767437845838737244968 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G008082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G008082P07LogPositive.lo = N3.frac (118523671965) (274877906944) := rfl
  have hBridge10 : q11EdgeS004G008082P07LogPositive.hi = N3.frac (118523671969) (274877906944) := rfl
  have hBridge11 : q11EdgeS004G008082P07LogValue.lo = N3.frac (118523671965) (274877906944) := rfl
  have hBridge12 : q11EdgeS004G008082P07LogValue.hi = N3.frac (118523671969) (274877906944) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (118523671965 : Int) * 274877906944 = (118523671965 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS004G008082P07LogPositive.lo = q11EdgeS004G008082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (118523671969 : Int) * 274877906944 = (118523671969 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS004G008082P07LogPositive.hi = q11EdgeS004G008082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G008082P07AtanMagnitude : Rat := ((11342269369508928563 : Rat) / 6858820327343750000)
def q11EdgeS004G008082P07AtanReduced : Rat := ((6858820327343750000 : Rat) / 11342269369508928563)
def q11EdgeS004G008082P07AtanRatio : Rat := ((2375371285178571437 : Rat) / 29543359066361607126)
def q11EdgeS004G008082P07AtanDown : Rat := ((88403906355 : Rat) / 1099511627776)
def q11EdgeS004G008082P07AtanUp : Rat := ((22100976589 : Rat) / 274877906944)
def q11EdgeS004G008082P07AtanIndex : Nat := 2
theorem q11EdgeS004G008082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G008082P07AtanArgument = q11EdgeS004G008082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS004G008082P07AtanArgument = N3.frac (11342269369508928563) (6858820327343750000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (6858820327343750000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6858820327343749999 rfl
  have hInt5 : (0 : Int) * 6858820327343750000 ≤ (11342269369508928563 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11342269369508928563 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G008082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G008082P07AtanMagnitude = N3.frac (11342269369508928563) (6858820327343750000) := rfl
  have hInt8 : (6858820327343750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6858820327343750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (11342269369508928563 : Int) * 6858820327343750000 = (11342269369508928563 : Int) * 6858820327343750000 := rfl
  have hBridge11 : q11EdgeS004G008082P07AtanArgument = q11EdgeS004G008082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G008082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS004G008082P07AtanMagnitude = q11EdgeS004G008082P07AtanReduced := by
  have hBridge1 : q11EdgeS004G008082P07AtanMagnitude = N3.frac (11342269369508928563) (6858820327343750000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (6858820327343750000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6858820327343749999 rfl
  have hInt5 : (1 : Int) * 6858820327343750000 < (11342269369508928563 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4483449042165178562 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G008082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (6858820327343750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11342269369508928563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (11342269369508928563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 6858820327343750000 * (11342269369508928563 : Int) = (6858820327343750000 : Int) * 1 * (11342269369508928563 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G008082P07AtanMagnitude) = N3.frac (6858820327343750000) (11342269369508928563) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G008082P07AtanReduced = N3.frac (6858820327343750000) (11342269369508928563) := rfl
  have hInt14 : (11342269369508928563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11342269369508928563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (6858820327343750000 : Int) * 11342269369508928563 = (6858820327343750000 : Int) * 11342269369508928563 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G008082P07AtanMagnitude) = q11EdgeS004G008082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G008082P07AtanIndex_exact : atIdx q11EdgeS004G008082P07AtanReduced = q11EdgeS004G008082P07AtanIndex := by
  have hBridge1 : q11EdgeS004G008082P07AtanReduced = N3.frac (6858820327343750000) (11342269369508928563) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (11342269369508928563 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11342269369508928562 rfl
  have hInt12 : (1 : Int) * 11342269369508928563 ≤ (6858820327343750000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43528293249241071437 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G008082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (11342269369508928563 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11342269369508928562 rfl
  have hInt24 : (3 : Int) * 11342269369508928563 ≤ (6858820327343750000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20843754510223214311 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G008082P07AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (11342269369508928563 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11342269369508928562 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (6858820327343750000 : Int) * 8 < (5 : Int) * 11342269369508928563 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1840784228794642814 rfl
  have hBridge37 : q11EdgeS004G008082P07AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G008082P07AtanIndex]
theorem q11EdgeS004G008082P07AtanRatio_exact : (q11EdgeS004G008082P07AtanReduced - (q11EdgeS004G008082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS004G008082P07AtanReduced * ((q11EdgeS004G008082P07AtanIndex : Rat) / 4)) = q11EdgeS004G008082P07AtanRatio := by
  have hBridge1 : q11EdgeS004G008082P07AtanReduced = N3.frac (6858820327343750000) (11342269369508928563) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G008082P07AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G008082P07AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G008082P07AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G008082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (11342269369508928563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22684538739017857126 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((6858820327343750000 : Int) * 2 - (1 : Int) * 11342269369508928563) * (22684538739017857126 : Int) = (2375371285178571437 : Int) * 11342269369508928563 * 2 := rfl
  have hBridge16 : (q11EdgeS004G008082P07AtanReduced - ((q11EdgeS004G008082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (2375371285178571437) (22684538739017857126) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (11342269369508928563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11342269369508928563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6858820327343750000 : Int) * (1 : Int) * (11342269369508928563 : Int) = (3429410163671875000 : Int) * 11342269369508928563 * 2 := rfl
  have hBridge22 : (q11EdgeS004G008082P07AtanReduced * ((q11EdgeS004G008082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (3429410163671875000) (11342269369508928563) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (11342269369508928563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11342269369508928563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 11342269369508928563 + (3429410163671875000 : Int) * 1) * (11342269369508928563 : Int) = (14771679533180803563 : Int) * 1 * 11342269369508928563 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G008082P07AtanReduced * ((q11EdgeS004G008082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (14771679533180803563) (11342269369508928563) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (22684538739017857126 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11342269369508928563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29543359066361607126 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14771679533180803563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (2375371285178571437 : Int) * 11342269369508928563 * (29543359066361607126 : Int) = (2375371285178571437 : Int) * 22684538739017857126 * (14771679533180803563 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G008082P07AtanReduced - ((q11EdgeS004G008082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G008082P07AtanReduced * ((q11EdgeS004G008082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (2375371285178571437) (29543359066361607126) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G008082P07AtanRatio = N3.frac (2375371285178571437) (29543359066361607126) := rfl
  have hInt35 : (29543359066361607126 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (29543359066361607126 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (2375371285178571437 : Int) * 29543359066361607126 = (2375371285178571437 : Int) * 29543359066361607126 := rfl
  have hBridge38 : ((q11EdgeS004G008082P07AtanReduced - ((q11EdgeS004G008082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G008082P07AtanReduced * ((q11EdgeS004G008082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G008082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G008082P07AtanDown_exact : rdn q11EdgeS004G008082P07AtanRatio = q11EdgeS004G008082P07AtanDown := by
  have hBridge1 : q11EdgeS004G008082P07AtanRatio = N3.frac (2375371285178571437) (29543359066361607126) := rfl
  have hInt2 : 0 < (29543359066361607126 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (88403906355 : Int) * 29543359066361607126 ≤ (2375371285178571437 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24288436595964748382 rfl
  have hInt4 : (2375371285178571437 : Int) * 1099511627776 < ((88403906355 : Int)+1) * 29543359066361607126 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5254922470396858743 rfl
  have hBridge5 : (rdn q11EdgeS004G008082P07AtanRatio) = N3.frac (88403906355) 1099511627776 := root129_rdn_cert (88403906355 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G008082P07AtanDown = N3.frac (88403906355) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (88403906355 : Int) * 1099511627776 = (88403906355 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G008082P07AtanRatio) = q11EdgeS004G008082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G008082P07AtanUp_exact : rup q11EdgeS004G008082P07AtanRatio = q11EdgeS004G008082P07AtanUp := by
  have hBridge1 : q11EdgeS004G008082P07AtanRatio = N3.frac (2375371285178571437) (29543359066361607126) := rfl
  have hInt2 : 0 < (29543359066361607126 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((88403906356 : Int)-1) * 29543359066361607126 < (2375371285178571437 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24288436595964748381 rfl
  have hInt4 : (2375371285178571437 : Int) * 1099511627776 ≤ (88403906356 : Int) * 29543359066361607126 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5254922470396858744 rfl
  have hBridge5 : (rup q11EdgeS004G008082P07AtanRatio) = N3.frac (88403906356) 1099511627776 := root129_rup_cert (88403906356 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G008082P07AtanUp = N3.frac (22100976589) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (88403906356 : Int) * 274877906944 = (22100976589 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G008082P07AtanRatio) = q11EdgeS004G008082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G008082P07AtanH0 : Rat := ((198406434177812201450979872216306760613739641035613901533412632564496235668926774689269498187275656581767833854195054750977 : Rat) / (77 * 2 ^ 400))
def q11EdgeS004G008082P07AtanH1 : Rat := ((163835986910241337647671937138639543175319832109026031163297930528608690215751667909396360386594997 : Rat) / (231 * 2 ^ 320))
def q11EdgeS004G008082P07AtanH2 : Rat := ((135422155857063772579718271138053806423143032845273735011831846966150253877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS004G008082P07AtanH3 : Rat := ((15996112169891916922326763283601390279581355025911 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G008082P07AtanH4 : Rat := ((13227846759831508437293711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G008082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G008082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G008082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G008082P07AtanP1 : Rat := ((7815250658823609386025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G008082P07AtanP2 : Rat := ((61078142860242860556812046929648477465300625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G008082P07AtanP3 : Rat := ((477340996228235549747099455914847802822440150593333545998298765625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G008082P07AtanP4 : Rat := ((3730539535256235923168109678326243209888568997654079280299161676209063973300921625390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G008082P07AtanP5 : Rat := ((29155101560678819373317183917888376469775808385335593072565915628225136589368879193430830590735867707041015625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G008082P07AtanP6 : Rat := ((227854426680164385329867470963263793290161153354732021824835308285934239144109465828024673186478982397795004651411206698398681640625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G008082P07AtanH6_exact : hsum (-q11EdgeS004G008082P07AtanDown ^ 2) 6 0 = q11EdgeS004G008082P07AtanH6 := by
  have hBridge1 : q11EdgeS004G008082P07AtanDown = N3.frac (88403906355) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (88403906355 : Int) * (88403906355 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7815250658823609386025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G008082P07AtanDown * q11EdgeS004G008082P07AtanDown) = N3.frac (7815250658823609386025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P07AtanDown ^ 2) = (q11EdgeS004G008082P07AtanDown * q11EdgeS004G008082P07AtanDown) := pow_two q11EdgeS004G008082P07AtanDown
  have hBridge8 : (q11EdgeS004G008082P07AtanDown ^ 2) = N3.frac (7815250658823609386025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082P07AtanDown ^ 2)) = N3.frac (-7815250658823609386025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7815250658823609386025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G008082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G008082P07AtanH5_exact : hsum (-q11EdgeS004G008082P07AtanDown ^ 2) 5 1 = q11EdgeS004G008082P07AtanH5 := by
  have hBridge1 : q11EdgeS004G008082P07AtanDown = N3.frac (88403906355) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (88403906355 : Int) * (88403906355 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7815250658823609386025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G008082P07AtanDown * q11EdgeS004G008082P07AtanDown) = N3.frac (7815250658823609386025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P07AtanDown ^ 2) = (q11EdgeS004G008082P07AtanDown * q11EdgeS004G008082P07AtanDown) := pow_two q11EdgeS004G008082P07AtanDown
  have hBridge8 : (q11EdgeS004G008082P07AtanDown ^ 2) = N3.frac (7815250658823609386025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082P07AtanDown ^ 2)) = N3.frac (-7815250658823609386025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7815250658823609386025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G008082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-7815250658823609386025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G008082P07AtanDown ^ 2)) * q11EdgeS004G008082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G008082P07AtanDown ^ 2)) * q11EdgeS004G008082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G008082P07AtanDown ^ 2)) * q11EdgeS004G008082P07AtanH6)) = q11EdgeS004G008082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G008082P07AtanDown ^ 2) 5 0 q11EdgeS004G008082P07AtanH6 q11EdgeS004G008082P07AtanH5 q11EdgeS004G008082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_cda6ce26405c13ce : q11EdgeS004G008082P07AtanH4 = N3.frac (13227846759831508437293711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G008082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P07AtanH4_exact : hsum (-q11EdgeS004G008082P07AtanDown ^ 2) 4 2 = q11EdgeS004G008082P07AtanH4 := by
  have hBridge1 : q11EdgeS004G008082P07AtanDown = N3.frac (88403906355) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (88403906355 : Int) * (88403906355 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7815250658823609386025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G008082P07AtanDown * q11EdgeS004G008082P07AtanDown) = N3.frac (7815250658823609386025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P07AtanDown ^ 2) = (q11EdgeS004G008082P07AtanDown * q11EdgeS004G008082P07AtanDown) := pow_two q11EdgeS004G008082P07AtanDown
  have hBridge8 : (q11EdgeS004G008082P07AtanDown ^ 2) = N3.frac (7815250658823609386025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082P07AtanDown ^ 2)) = N3.frac (-7815250658823609386025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7815250658823609386025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082P07AtanH4 = N3.frac (13227846759831508437293711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cda6ce26405c13ce
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G008082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7815250658823609386025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-7815250658823609386025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G008082P07AtanDown ^ 2)) * q11EdgeS004G008082P07AtanH5) = N3.frac (-7815250658823609386025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-7815250658823609386025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13227846759831508437293711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G008082P07AtanDown ^ 2)) * q11EdgeS004G008082P07AtanH5)) = N3.frac (13227846759831508437293711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13227846759831508437293711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13227846759831508437293711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G008082P07AtanDown ^ 2)) * q11EdgeS004G008082P07AtanH5)) = q11EdgeS004G008082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G008082P07AtanDown ^ 2) 4 1 q11EdgeS004G008082P07AtanH5 q11EdgeS004G008082P07AtanH4 q11EdgeS004G008082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e54838a6fe078efd : q11EdgeS004G008082P07AtanH3 = N3.frac (15996112169891916922326763283601390279581355025911) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G008082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P07AtanH3_exact : hsum (-q11EdgeS004G008082P07AtanDown ^ 2) 3 3 = q11EdgeS004G008082P07AtanH3 := by
  have hBridge1 : q11EdgeS004G008082P07AtanDown = N3.frac (88403906355) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (88403906355 : Int) * (88403906355 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7815250658823609386025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G008082P07AtanDown * q11EdgeS004G008082P07AtanDown) = N3.frac (7815250658823609386025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P07AtanDown ^ 2) = (q11EdgeS004G008082P07AtanDown * q11EdgeS004G008082P07AtanDown) := pow_two q11EdgeS004G008082P07AtanDown
  have hBridge8 : (q11EdgeS004G008082P07AtanDown ^ 2) = N3.frac (7815250658823609386025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082P07AtanDown ^ 2)) = N3.frac (-7815250658823609386025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7815250658823609386025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082P07AtanH3 = N3.frac (15996112169891916922326763283601390279581355025911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e54838a6fe078efd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G008082P07AtanH4 = N3.frac (13227846759831508437293711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cda6ce26405c13ce
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7815250658823609386025 : Int) * (13227846759831508437293711 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-11486548678287882559109982325388990947700420975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G008082P07AtanDown ^ 2)) * q11EdgeS004G008082P07AtanH4) = N3.frac (-11486548678287882559109982325388990947700420975) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-11486548678287882559109982325388990947700420975 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15996112169891916922326763283601390279581355025911 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G008082P07AtanDown ^ 2)) * q11EdgeS004G008082P07AtanH4)) = N3.frac (15996112169891916922326763283601390279581355025911) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15996112169891916922326763283601390279581355025911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15996112169891916922326763283601390279581355025911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G008082P07AtanDown ^ 2)) * q11EdgeS004G008082P07AtanH4)) = q11EdgeS004G008082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G008082P07AtanDown ^ 2) 3 2 q11EdgeS004G008082P07AtanH4 q11EdgeS004G008082P07AtanH3 q11EdgeS004G008082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5882bfaeb456dd37 : q11EdgeS004G008082P07AtanH2 = N3.frac (135422155857063772579718271138053806423143032845273735011831846966150253877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G008082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P07AtanH2_exact : hsum (-q11EdgeS004G008082P07AtanDown ^ 2) 2 4 = q11EdgeS004G008082P07AtanH2 := by
  have hBridge1 : q11EdgeS004G008082P07AtanDown = N3.frac (88403906355) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (88403906355 : Int) * (88403906355 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7815250658823609386025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G008082P07AtanDown * q11EdgeS004G008082P07AtanDown) = N3.frac (7815250658823609386025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P07AtanDown ^ 2) = (q11EdgeS004G008082P07AtanDown * q11EdgeS004G008082P07AtanDown) := pow_two q11EdgeS004G008082P07AtanDown
  have hBridge8 : (q11EdgeS004G008082P07AtanDown ^ 2) = N3.frac (7815250658823609386025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082P07AtanDown ^ 2)) = N3.frac (-7815250658823609386025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7815250658823609386025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082P07AtanH2 = N3.frac (135422155857063772579718271138053806423143032845273735011831846966150253877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5882bfaeb456dd37
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G008082P07AtanH3 = N3.frac (15996112169891916922326763283601390279581355025911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e54838a6fe078efd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-7815250658823609386025 : Int) * (15996112169891916922326763283601390279581355025911 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-125013626174364159639127283830183859114645442829784952706366106676293775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G008082P07AtanDown ^ 2)) * q11EdgeS004G008082P07AtanH3) = N3.frac (-125013626174364159639127283830183859114645442829784952706366106676293775) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-125013626174364159639127283830183859114645442829784952706366106676293775 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135422155857063772579718271138053806423143032845273735011831846966150253877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G008082P07AtanDown ^ 2)) * q11EdgeS004G008082P07AtanH3)) = N3.frac (135422155857063772579718271138053806423143032845273735011831846966150253877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135422155857063772579718271138053806423143032845273735011831846966150253877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135422155857063772579718271138053806423143032845273735011831846966150253877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G008082P07AtanDown ^ 2)) * q11EdgeS004G008082P07AtanH3)) = q11EdgeS004G008082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G008082P07AtanDown ^ 2) 2 3 q11EdgeS004G008082P07AtanH3 q11EdgeS004G008082P07AtanH2 q11EdgeS004G008082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4461c7f2c91153b4 : q11EdgeS004G008082P07AtanH1 = N3.frac (163835986910241337647671937138639543175319832109026031163297930528608690215751667909396360386594997) (((231 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G008082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P07AtanH1_exact : hsum (-q11EdgeS004G008082P07AtanDown ^ 2) 1 5 = q11EdgeS004G008082P07AtanH1 := by
  have hBridge1 : q11EdgeS004G008082P07AtanDown = N3.frac (88403906355) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (88403906355 : Int) * (88403906355 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7815250658823609386025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G008082P07AtanDown * q11EdgeS004G008082P07AtanDown) = N3.frac (7815250658823609386025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P07AtanDown ^ 2) = (q11EdgeS004G008082P07AtanDown * q11EdgeS004G008082P07AtanDown) := pow_two q11EdgeS004G008082P07AtanDown
  have hBridge8 : (q11EdgeS004G008082P07AtanDown ^ 2) = N3.frac (7815250658823609386025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082P07AtanDown ^ 2)) = N3.frac (-7815250658823609386025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7815250658823609386025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082P07AtanH1 = N3.frac (163835986910241337647671937138639543175319832109026031163297930528608690215751667909396360386594997) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4461c7f2c91153b4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G008082P07AtanH2 = N3.frac (135422155857063772579718271138053806423143032845273735011831846966150253877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5882bfaeb456dd37
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-7815250658823609386025 : Int) * (135422155857063772579718271138053806423143032845273735011831846966150253877 : Int) * (((77 * 2 ^ 320 : Nat) : Int) : Int) = (-211671618556246232248244745471989883029472037478744040874757757900742889785884814123906769173785 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G008082P07AtanDown ^ 2)) * q11EdgeS004G008082P07AtanH2) = N3.frac (-211671618556246232248244745471989883029472037478744040874757757900742889785884814123906769173785) (((77 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 320 : Nat) : Int) + (-211671618556246232248244745471989883029472037478744040874757757900742889785884814123906769173785 : Int) * 3) * (((231 * 2 ^ 320 : Nat) : Int) : Int) = (163835986910241337647671937138639543175319832109026031163297930528608690215751667909396360386594997 : Int) * 3 * ((77 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G008082P07AtanDown ^ 2)) * q11EdgeS004G008082P07AtanH2)) = N3.frac (163835986910241337647671937138639543175319832109026031163297930528608690215751667909396360386594997) (((231 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (163835986910241337647671937138639543175319832109026031163297930528608690215751667909396360386594997 : Int) * ((231 * 2 ^ 320 : Nat) : Int) = (163835986910241337647671937138639543175319832109026031163297930528608690215751667909396360386594997 : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G008082P07AtanDown ^ 2)) * q11EdgeS004G008082P07AtanH2)) = q11EdgeS004G008082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G008082P07AtanDown ^ 2) 1 4 q11EdgeS004G008082P07AtanH2 q11EdgeS004G008082P07AtanH1 q11EdgeS004G008082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b8061d742f76de24 : q11EdgeS004G008082P07AtanH0 = N3.frac (198406434177812201450979872216306760613739641035613901533412632564496235668926774689269498187275656581767833854195054750977) (((77 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G008082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P07AtanH0_exact : hsum (-q11EdgeS004G008082P07AtanDown ^ 2) 0 6 = q11EdgeS004G008082P07AtanH0 := by
  have hBridge1 : q11EdgeS004G008082P07AtanDown = N3.frac (88403906355) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (88403906355 : Int) * (88403906355 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7815250658823609386025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G008082P07AtanDown * q11EdgeS004G008082P07AtanDown) = N3.frac (7815250658823609386025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P07AtanDown ^ 2) = (q11EdgeS004G008082P07AtanDown * q11EdgeS004G008082P07AtanDown) := pow_two q11EdgeS004G008082P07AtanDown
  have hBridge8 : (q11EdgeS004G008082P07AtanDown ^ 2) = N3.frac (7815250658823609386025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082P07AtanDown ^ 2)) = N3.frac (-7815250658823609386025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7815250658823609386025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082P07AtanH0 = N3.frac (198406434177812201450979872216306760613739641035613901533412632564496235668926774689269498187275656581767833854195054750977) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b8061d742f76de24
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G008082P07AtanH1 = N3.frac (163835986910241337647671937138639543175319832109026031163297930528608690215751667909396360386594997) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4461c7f2c91153b4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-7815250658823609386025 : Int) * (163835986910241337647671937138639543175319832109026031163297930528608690215751667909396360386594997 : Int) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (-426806434879759952525904027925153709647705012236308954548137889133631226369997297213194015294956438796710387706502238975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G008082P07AtanDown ^ 2)) * q11EdgeS004G008082P07AtanH1) = N3.frac (-426806434879759952525904027925153709647705012236308954548137889133631226369997297213194015294956438796710387706502238975) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 400 : Nat) : Int) + (-426806434879759952525904027925153709647705012236308954548137889133631226369997297213194015294956438796710387706502238975 : Int) * 1) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (198406434177812201450979872216306760613739641035613901533412632564496235668926774689269498187275656581767833854195054750977 : Int) * 1 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G008082P07AtanDown ^ 2)) * q11EdgeS004G008082P07AtanH1)) = N3.frac (198406434177812201450979872216306760613739641035613901533412632564496235668926774689269498187275656581767833854195054750977) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (198406434177812201450979872216306760613739641035613901533412632564496235668926774689269498187275656581767833854195054750977 : Int) * ((77 * 2 ^ 400 : Nat) : Int) = (198406434177812201450979872216306760613739641035613901533412632564496235668926774689269498187275656581767833854195054750977 : Int) * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G008082P07AtanDown ^ 2)) * q11EdgeS004G008082P07AtanH1)) = q11EdgeS004G008082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G008082P07AtanDown ^ 2) 0 5 q11EdgeS004G008082P07AtanH1 q11EdgeS004G008082P07AtanH0 q11EdgeS004G008082P07AtanH1_exact hBridge33
theorem q11EdgeS004G008082P07AtanP0_exact : (q11EdgeS004G008082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G008082P07AtanP0 := by
  have hBridge1 : q11EdgeS004G008082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G008082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2d197685def6984f : q11EdgeS004G008082P07AtanP1 = N3.frac (7815250658823609386025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G008082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P07AtanP1_exact : (q11EdgeS004G008082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G008082P07AtanP1 := by
  have hBridge1 : q11EdgeS004G008082P07AtanP1 = N3.frac (7815250658823609386025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2d197685def6984f
  have hBridge2 : q11EdgeS004G008082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G008082P07AtanDown = N3.frac (88403906355) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (88403906355 : Int) * (88403906355 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7815250658823609386025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G008082P07AtanDown * q11EdgeS004G008082P07AtanDown) = N3.frac (7815250658823609386025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P07AtanDown ^ 2) = (q11EdgeS004G008082P07AtanDown * q11EdgeS004G008082P07AtanDown) := pow_two q11EdgeS004G008082P07AtanDown
  have hBridge10 : (q11EdgeS004G008082P07AtanDown ^ 2) = N3.frac (7815250658823609386025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (7815250658823609386025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7815250658823609386025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082P07AtanP0 * (q11EdgeS004G008082P07AtanDown ^ 2)) = N3.frac (7815250658823609386025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7815250658823609386025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (7815250658823609386025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G008082P07AtanP0 * (q11EdgeS004G008082P07AtanDown ^ 2)) = q11EdgeS004G008082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P07AtanDown ^ 2) 0 q11EdgeS004G008082P07AtanP0 q11EdgeS004G008082P07AtanP1 q11EdgeS004G008082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a4589772ba5eb4a3 : q11EdgeS004G008082P07AtanP2 = N3.frac (61078142860242860556812046929648477465300625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G008082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P07AtanP2_exact : (q11EdgeS004G008082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G008082P07AtanP2 := by
  have hBridge1 : q11EdgeS004G008082P07AtanP2 = N3.frac (61078142860242860556812046929648477465300625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a4589772ba5eb4a3
  have hBridge2 : q11EdgeS004G008082P07AtanP1 = N3.frac (7815250658823609386025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2d197685def6984f
  have hBridge3 : q11EdgeS004G008082P07AtanDown = N3.frac (88403906355) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (88403906355 : Int) * (88403906355 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7815250658823609386025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G008082P07AtanDown * q11EdgeS004G008082P07AtanDown) = N3.frac (7815250658823609386025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P07AtanDown ^ 2) = (q11EdgeS004G008082P07AtanDown * q11EdgeS004G008082P07AtanDown) := pow_two q11EdgeS004G008082P07AtanDown
  have hBridge10 : (q11EdgeS004G008082P07AtanDown ^ 2) = N3.frac (7815250658823609386025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7815250658823609386025 : Int) * (7815250658823609386025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (61078142860242860556812046929648477465300625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082P07AtanP1 * (q11EdgeS004G008082P07AtanDown ^ 2)) = N3.frac (61078142860242860556812046929648477465300625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (61078142860242860556812046929648477465300625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (61078142860242860556812046929648477465300625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G008082P07AtanP1 * (q11EdgeS004G008082P07AtanDown ^ 2)) = q11EdgeS004G008082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P07AtanDown ^ 2) 1 q11EdgeS004G008082P07AtanP1 q11EdgeS004G008082P07AtanP2 q11EdgeS004G008082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_277b2360f44f90be : q11EdgeS004G008082P07AtanP3 = N3.frac (477340996228235549747099455914847802822440150593333545998298765625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G008082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P07AtanP3_exact : (q11EdgeS004G008082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G008082P07AtanP3 := by
  have hBridge1 : q11EdgeS004G008082P07AtanP3 = N3.frac (477340996228235549747099455914847802822440150593333545998298765625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_277b2360f44f90be
  have hBridge2 : q11EdgeS004G008082P07AtanP2 = N3.frac (61078142860242860556812046929648477465300625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a4589772ba5eb4a3
  have hBridge3 : q11EdgeS004G008082P07AtanDown = N3.frac (88403906355) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (88403906355 : Int) * (88403906355 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7815250658823609386025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G008082P07AtanDown * q11EdgeS004G008082P07AtanDown) = N3.frac (7815250658823609386025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P07AtanDown ^ 2) = (q11EdgeS004G008082P07AtanDown * q11EdgeS004G008082P07AtanDown) := pow_two q11EdgeS004G008082P07AtanDown
  have hBridge10 : (q11EdgeS004G008082P07AtanDown ^ 2) = N3.frac (7815250658823609386025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (61078142860242860556812046929648477465300625 : Int) * (7815250658823609386025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (477340996228235549747099455914847802822440150593333545998298765625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082P07AtanP2 * (q11EdgeS004G008082P07AtanDown ^ 2)) = N3.frac (477340996228235549747099455914847802822440150593333545998298765625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (477340996228235549747099455914847802822440150593333545998298765625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (477340996228235549747099455914847802822440150593333545998298765625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G008082P07AtanP2 * (q11EdgeS004G008082P07AtanDown ^ 2)) = q11EdgeS004G008082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P07AtanDown ^ 2) 2 q11EdgeS004G008082P07AtanP2 q11EdgeS004G008082P07AtanP3 q11EdgeS004G008082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d32269547351982d : q11EdgeS004G008082P07AtanP4 = N3.frac (3730539535256235923168109678326243209888568997654079280299161676209063973300921625390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G008082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P07AtanP4_exact : (q11EdgeS004G008082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G008082P07AtanP4 := by
  have hBridge1 : q11EdgeS004G008082P07AtanP4 = N3.frac (3730539535256235923168109678326243209888568997654079280299161676209063973300921625390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d32269547351982d
  have hBridge2 : q11EdgeS004G008082P07AtanP3 = N3.frac (477340996228235549747099455914847802822440150593333545998298765625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_277b2360f44f90be
  have hBridge3 : q11EdgeS004G008082P07AtanDown = N3.frac (88403906355) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (88403906355 : Int) * (88403906355 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7815250658823609386025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G008082P07AtanDown * q11EdgeS004G008082P07AtanDown) = N3.frac (7815250658823609386025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P07AtanDown ^ 2) = (q11EdgeS004G008082P07AtanDown * q11EdgeS004G008082P07AtanDown) := pow_two q11EdgeS004G008082P07AtanDown
  have hBridge10 : (q11EdgeS004G008082P07AtanDown ^ 2) = N3.frac (7815250658823609386025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (477340996228235549747099455914847802822440150593333545998298765625 : Int) * (7815250658823609386025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (3730539535256235923168109678326243209888568997654079280299161676209063973300921625390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082P07AtanP3 * (q11EdgeS004G008082P07AtanDown ^ 2)) = N3.frac (3730539535256235923168109678326243209888568997654079280299161676209063973300921625390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3730539535256235923168109678326243209888568997654079280299161676209063973300921625390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (3730539535256235923168109678326243209888568997654079280299161676209063973300921625390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G008082P07AtanP3 * (q11EdgeS004G008082P07AtanDown ^ 2)) = q11EdgeS004G008082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P07AtanDown ^ 2) 3 q11EdgeS004G008082P07AtanP3 q11EdgeS004G008082P07AtanP4 q11EdgeS004G008082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_25eac2c65279e29c : q11EdgeS004G008082P07AtanP5 = N3.frac (29155101560678819373317183917888376469775808385335593072565915628225136589368879193430830590735867707041015625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G008082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P07AtanP5_exact : (q11EdgeS004G008082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G008082P07AtanP5 := by
  have hBridge1 : q11EdgeS004G008082P07AtanP5 = N3.frac (29155101560678819373317183917888376469775808385335593072565915628225136589368879193430830590735867707041015625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_25eac2c65279e29c
  have hBridge2 : q11EdgeS004G008082P07AtanP4 = N3.frac (3730539535256235923168109678326243209888568997654079280299161676209063973300921625390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d32269547351982d
  have hBridge3 : q11EdgeS004G008082P07AtanDown = N3.frac (88403906355) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (88403906355 : Int) * (88403906355 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7815250658823609386025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G008082P07AtanDown * q11EdgeS004G008082P07AtanDown) = N3.frac (7815250658823609386025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P07AtanDown ^ 2) = (q11EdgeS004G008082P07AtanDown * q11EdgeS004G008082P07AtanDown) := pow_two q11EdgeS004G008082P07AtanDown
  have hBridge10 : (q11EdgeS004G008082P07AtanDown ^ 2) = N3.frac (7815250658823609386025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3730539535256235923168109678326243209888568997654079280299161676209063973300921625390625 : Int) * (7815250658823609386025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (29155101560678819373317183917888376469775808385335593072565915628225136589368879193430830590735867707041015625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082P07AtanP4 * (q11EdgeS004G008082P07AtanDown ^ 2)) = N3.frac (29155101560678819373317183917888376469775808385335593072565915628225136589368879193430830590735867707041015625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29155101560678819373317183917888376469775808385335593072565915628225136589368879193430830590735867707041015625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (29155101560678819373317183917888376469775808385335593072565915628225136589368879193430830590735867707041015625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G008082P07AtanP4 * (q11EdgeS004G008082P07AtanDown ^ 2)) = q11EdgeS004G008082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P07AtanDown ^ 2) 4 q11EdgeS004G008082P07AtanP4 q11EdgeS004G008082P07AtanP5 q11EdgeS004G008082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_31eea6de29106a1a : q11EdgeS004G008082P07AtanP6 = N3.frac (227854426680164385329867470963263793290161153354732021824835308285934239144109465828024673186478982397795004651411206698398681640625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G008082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P07AtanP6_exact : (q11EdgeS004G008082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G008082P07AtanP6 := by
  have hBridge1 : q11EdgeS004G008082P07AtanP6 = N3.frac (227854426680164385329867470963263793290161153354732021824835308285934239144109465828024673186478982397795004651411206698398681640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_31eea6de29106a1a
  have hBridge2 : q11EdgeS004G008082P07AtanP5 = N3.frac (29155101560678819373317183917888376469775808385335593072565915628225136589368879193430830590735867707041015625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_25eac2c65279e29c
  have hBridge3 : q11EdgeS004G008082P07AtanDown = N3.frac (88403906355) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (88403906355 : Int) * (88403906355 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7815250658823609386025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G008082P07AtanDown * q11EdgeS004G008082P07AtanDown) = N3.frac (7815250658823609386025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P07AtanDown ^ 2) = (q11EdgeS004G008082P07AtanDown * q11EdgeS004G008082P07AtanDown) := pow_two q11EdgeS004G008082P07AtanDown
  have hBridge10 : (q11EdgeS004G008082P07AtanDown ^ 2) = N3.frac (7815250658823609386025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (29155101560678819373317183917888376469775808385335593072565915628225136589368879193430830590735867707041015625 : Int) * (7815250658823609386025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (227854426680164385329867470963263793290161153354732021824835308285934239144109465828024673186478982397795004651411206698398681640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082P07AtanP5 * (q11EdgeS004G008082P07AtanDown ^ 2)) = N3.frac (227854426680164385329867470963263793290161153354732021824835308285934239144109465828024673186478982397795004651411206698398681640625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (227854426680164385329867470963263793290161153354732021824835308285934239144109465828024673186478982397795004651411206698398681640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (227854426680164385329867470963263793290161153354732021824835308285934239144109465828024673186478982397795004651411206698398681640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G008082P07AtanP5 * (q11EdgeS004G008082P07AtanDown ^ 2)) = q11EdgeS004G008082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P07AtanDown ^ 2) 5 q11EdgeS004G008082P07AtanP5 q11EdgeS004G008082P07AtanP6 q11EdgeS004G008082P07AtanP5_exact hBridge19
def q11EdgeS004G008082P07AtanSeries : QI := ⟨((275657753934704778703057141041702540491829110531668711005860696146637254744580681727832884830578604731068210146290516531752099341522222274708989723738767110105 : Rat) / (1001 * 2 ^ 520)), ((275657753937832751058018865307057452310763959950043244311195712969305313334913957960441781756718338324159188682402962125698879653483842367374110140950969045031 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS004G008082P07AtanShifted : QI := ⟨((891052574225590012029663992412389159608043418976354274860221044204781244211978419670956012331356241843308691561607055601104732129614983808964415524363761411859420785865181357 : Rat) / (477313995361328125 * 2 ^ 520)), ((178210514845416309095996041918742850573693348213330658992981019257215040093362252422687149473396174024711306453902326914470759230699479941086773101611764057880211002452701559 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS004G008082P07AtanPositive : QI := ⟨((336486662453705844903403260922710448469182936540712153404525254668843118888520006524170760475490211563881511901605519627978778890627899956848866275690790256419453880483876489 : Rat) / (95462799072265625 * 2 ^ 520)), ((1682433312270020757975524181791137430636046012010170854005732472145732320333114811711994112238578384173250783621977752264413052404051134758414347546655088355754858269110122323 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G008082P07AtanValue : QI := ⟨((141138593295 : Rat) / 137438953472), ((564554373181 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_99a1df954a3a7344 : q11EdgeS004G008082P07AtanSeries.lo = N3.frac (275657753934704778703057141041702540491829110531668711005860696146637254744580681727832884830578604731068210146290516531752099341522222274708989723738767110105) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G008082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f0ab945436d48dd7 : q11EdgeS004G008082P07AtanSeries.hi = N3.frac (275657753937832751058018865307057452310763959950043244311195712969305313334913957960441781756718338324159188682402962125698879653483842367374110140950969045031) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G008082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P07AtanSeries_exact : atser q11EdgeS004G008082P07AtanRatio = q11EdgeS004G008082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G008082P07AtanRatio q11EdgeS004G008082P07AtanDown q11EdgeS004G008082P07AtanUp q11EdgeS004G008082P07AtanH0 q11EdgeS004G008082P07AtanP6 q11EdgeS004G008082P07AtanSeries
    q11EdgeS004G008082P07AtanDown_exact q11EdgeS004G008082P07AtanUp_exact q11EdgeS004G008082P07AtanH0_exact q11EdgeS004G008082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082P07AtanDown = N3.frac (88403906355) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G008082P07AtanUp = N3.frac (22100976589) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G008082P07AtanH0 = N3.frac (198406434177812201450979872216306760613739641035613901533412632564496235668926774689269498187275656581767833854195054750977) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b8061d742f76de24
  have hBridge7 : q11EdgeS004G008082P07AtanP6 = N3.frac (227854426680164385329867470963263793290161153354732021824835308285934239144109465828024673186478982397795004651411206698398681640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_31eea6de29106a1a
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (88403906355 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88403906355 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G008082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (88403906355 : Int) * (198406434177812201450979872216306760613739641035613901533412632564496235668926774689269498187275656581767833854195054750977 : Int) * (((77 * 2 ^ 440 : Nat) : Int) : Int) = (17539903827284781275848819746400249169250441552463726571096001272805748715825813372982364941105759397025742984397458344109468552758835 : Int) * 1099511627776 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G008082P07AtanDown * q11EdgeS004G008082P07AtanH0) = N3.frac (17539903827284781275848819746400249169250441552463726571096001272805748715825813372982364941105759397025742984397458344109468552758835) (((77 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (88403906355 : Int) * (227854426680164385329867470963263793290161153354732021824835308285934239144109465828024673186478982397795004651411206698398681640625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (20143221398805465856707739687597054027185483944030523753522556807007286040984028566929765743006967412070362949690145735562785780213270263671875 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G008082P07AtanDown * q11EdgeS004G008082P07AtanP6) = N3.frac (20143221398805465856707739687597054027185483944030523753522556807007286040984028566929765743006967412070362949690145735562785780213270263671875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (20143221398805465856707739687597054027185483944030523753522556807007286040984028566929765743006967412070362949690145735562785780213270263671875 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (20143221398805465856707739687597054027185483944030523753522556807007286040984028566929765743006967412070362949690145735562785780213270263671875 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G008082P07AtanDown * q11EdgeS004G008082P07AtanP6) / (13 : Rat)) = N3.frac (20143221398805465856707739687597054027185483944030523753522556807007286040984028566929765743006967412070362949690145735562785780213270263671875) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((17539903827284781275848819746400249169250441552463726571096001272805748715825813372982364941105759397025742984397458344109468552758835 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (20143221398805465856707739687597054027185483944030523753522556807007286040984028566929765743006967412070362949690145735562785780213270263671875 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (275657753934704778703057141041702540491829110531668711005860696146637254744580681727832884830578604731068210146290516531752099341522222274708989723738767110105 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G008082P07AtanDown * q11EdgeS004G008082P07AtanH0) - ((q11EdgeS004G008082P07AtanDown * q11EdgeS004G008082P07AtanP6) / (13 : Rat))) = N3.frac (275657753934704778703057141041702540491829110531668711005860696146637254744580681727832884830578604731068210146290516531752099341522222274708989723738767110105) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((17539903827284781275848819746400249169250441552463726571096001272805748715825813372982364941105759397025742984397458344109468552758835 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (20143221398805465856707739687597054027185483944030523753522556807007286040984028566929765743006967412070362949690145735562785780213270263671875 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (275657753934707880759152557083444473483741000477988897570388076847295297218328960849883196370977911914992633219271975367646351623965498943719142567359372578855 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G008082P07AtanDown * q11EdgeS004G008082P07AtanH0) + ((q11EdgeS004G008082P07AtanDown * q11EdgeS004G008082P07AtanP6) / (13 : Rat))) = N3.frac (275657753934707880759152557083444473483741000477988897570388076847295297218328960849883196370977911914992633219271975367646351623965498943719142567359372578855) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((22100976589 : Int) * 1099511627776 - (88403906355 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G008082P07AtanUp - q11EdgeS004G008082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((275657753934707880759152557083444473483741000477988897570388076847295297218328960849883196370977911914992633219271975367646351623965498943719142567359372578855 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 520 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (275657753937832751058018865307057452310763959950043244311195712969305313334913957960441781756718338324159188682402962125698879653483842367374110140950969045031 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G008082P07AtanDown * q11EdgeS004G008082P07AtanH0) + ((q11EdgeS004G008082P07AtanDown * q11EdgeS004G008082P07AtanP6) / (13 : Rat))) + (q11EdgeS004G008082P07AtanUp - q11EdgeS004G008082P07AtanDown)) = N3.frac (275657753937832751058018865307057452310763959950043244311195712969305313334913957960441781756718338324159188682402962125698879653483842367374110140950969045031) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G008082P07AtanSeries.lo = N3.frac (275657753934704778703057141041702540491829110531668711005860696146637254744580681727832884830578604731068210146290516531752099341522222274708989723738767110105) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_99a1df954a3a7344
  have hBridge52 : q11EdgeS004G008082P07AtanSeries.hi = N3.frac (275657753937832751058018865307057452310763959950043244311195712969305313334913957960441781756718338324159188682402962125698879653483842367374110140950969045031) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f0ab945436d48dd7
  have hInt53 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (275657753934704778703057141041702540491829110531668711005860696146637254744580681727832884830578604731068210146290516531752099341522222274708989723738767110105 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (275657753934704778703057141041702540491829110531668711005860696146637254744580681727832884830578604731068210146290516531752099341522222274708989723738767110105 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G008082P07AtanDown * q11EdgeS004G008082P07AtanH0) - ((q11EdgeS004G008082P07AtanDown * q11EdgeS004G008082P07AtanP6) / (13 : Rat))) = q11EdgeS004G008082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (275657753937832751058018865307057452310763959950043244311195712969305313334913957960441781756718338324159188682402962125698879653483842367374110140950969045031 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (275657753937832751058018865307057452310763959950043244311195712969305313334913957960441781756718338324159188682402962125698879653483842367374110140950969045031 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G008082P07AtanDown * q11EdgeS004G008082P07AtanH0) + ((q11EdgeS004G008082P07AtanDown * q11EdgeS004G008082P07AtanP6) / (13 : Rat))) + (q11EdgeS004G008082P07AtanUp - q11EdgeS004G008082P07AtanDown)) = q11EdgeS004G008082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0a9defc3a686d277 : q11EdgeS004G008082P07AtanShifted.lo = N3.frac (891052574225590012029663992412389159608043418976354274860221044204781244211978419670956012331356241843308691561607055601104732129614983808964415524363761411859420785865181357) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G008082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d11168cda8a58252 : q11EdgeS004G008082P07AtanShifted.hi = N3.frac (178210514845416309095996041918742850573693348213330658992981019257215040093362252422687149473396174024711306453902326914470759230699479941086773101611764057880211002452701559) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G008082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P07AtanShifted_exact : atanS q11EdgeS004G008082P07AtanReduced = q11EdgeS004G008082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G008082P07AtanReduced q11EdgeS004G008082P07AtanRatio q11EdgeS004G008082P07AtanIndex q11EdgeS004G008082P07AtanSeries q11EdgeS004G008082P07AtanShifted
    q11EdgeS004G008082P07AtanIndex_exact q11EdgeS004G008082P07AtanRatio_exact q11EdgeS004G008082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G008082P07AtanSeries.lo = N3.frac (275657753934704778703057141041702540491829110531668711005860696146637254744580681727832884830578604731068210146290516531752099341522222274708989723738767110105) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_99a1df954a3a7344
  have hBridge9 : q11EdgeS004G008082P07AtanSeries.hi = N3.frac (275657753937832751058018865307057452310763959950043244311195712969305313334913957960441781756718338324159188682402962125698879653483842367374110140950969045031) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f0ab945436d48dd7
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((463647609000806116214 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (275657753934704778703057141041702540491829110531668711005860696146637254744580681727832884830578604731068210146290516531752099341522222274708989723738767110105 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (891052574225590012029663992412389159608043418976354274860221044204781244211978419670956012331356241843308691561607055601104732129614983808964415524363761411859420785865181357 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G008082P07AtanSeries.lo) = N3.frac (891052574225590012029663992412389159608043418976354274860221044204781244211978419670956012331356241843308691561607055601104732129614983808964415524363761411859420785865181357) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt17 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : ((463647609000806116215 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (275657753937832751058018865307057452310763959950043244311195712969305313334913957960441781756718338324159188682402962125698879653483842367374110140950969045031 : Int) * 1000000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (178210514845416309095996041918742850573693348213330658992981019257215040093362252422687149473396174024711306453902326914470759230699479941086773101611764057880211002452701559 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G008082P07AtanSeries.hi) = N3.frac (178210514845416309095996041918742850573693348213330658992981019257215040093362252422687149473396174024711306453902326914470759230699479941086773101611764057880211002452701559) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G008082P07AtanShifted.lo = N3.frac (891052574225590012029663992412389159608043418976354274860221044204781244211978419670956012331356241843308691561607055601104732129614983808964415524363761411859420785865181357) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0a9defc3a686d277
  have hBridge21 : q11EdgeS004G008082P07AtanShifted.hi = N3.frac (178210514845416309095996041918742850573693348213330658992981019257215040093362252422687149473396174024711306453902326914470759230699479941086773101611764057880211002452701559) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d11168cda8a58252
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (891052574225590012029663992412389159608043418976354274860221044204781244211978419670956012331356241843308691561607055601104732129614983808964415524363761411859420785865181357 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (891052574225590012029663992412389159608043418976354274860221044204781244211978419670956012331356241843308691561607055601104732129614983808964415524363761411859420785865181357 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G008082P07AtanSeries.lo) = q11EdgeS004G008082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt27 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt28 : (178210514845416309095996041918742850573693348213330658992981019257215040093362252422687149473396174024711306453902326914470759230699479941086773101611764057880211002452701559 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (178210514845416309095996041918742850573693348213330658992981019257215040093362252422687149473396174024711306453902326914470759230699479941086773101611764057880211002452701559 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G008082P07AtanSeries.hi) = q11EdgeS004G008082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G008082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_254085ccd886dc14 : q11EdgeS004G008082P07AtanPositive.lo = N3.frac (336486662453705844903403260922710448469182936540712153404525254668843118888520006524170760475490211563881511901605519627978778890627899956848866275690790256419453880483876489) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G008082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a702aab97b4e982c : q11EdgeS004G008082P07AtanPositive.hi = N3.frac (1682433312270020757975524181791137430636046012010170854005732472145732320333114811711994112238578384173250783621977752264413052404051134758414347546655088355754858269110122323) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G008082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P07AtanPositive_exact : atanP q11EdgeS004G008082P07AtanMagnitude = q11EdgeS004G008082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G008082P07AtanMagnitude q11EdgeS004G008082P07AtanReduced q11EdgeS004G008082P07AtanShifted q11EdgeS004G008082P07AtanPositive
    q11EdgeS004G008082P07AtanReduced_exact q11EdgeS004G008082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082P07AtanMagnitude = N3.frac (11342269369508928563) (6858820327343750000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6858820327343750000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6858820327343749999 rfl
  have hInt7 : (1 : Int) * 6858820327343750000 < (11342269369508928563 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4483449042165178562 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G008082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G008082P07AtanShifted.lo = N3.frac (891052574225590012029663992412389159608043418976354274860221044204781244211978419670956012331356241843308691561607055601104732129614983808964415524363761411859420785865181357) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0a9defc3a686d277
  have hBridge24 : q11EdgeS004G008082P07AtanShifted.hi = N3.frac (178210514845416309095996041918742850573693348213330658992981019257215040093362252422687149473396174024711306453902326914470759230699479941086773101611764057880211002452701559) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d11168cda8a58252
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) - (178210514845416309095996041918742850573693348213330658992981019257215040093362252422687149473396174024711306453902326914470759230699479941086773101611764057880211002452701559 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (336486662453705844903403260922710448469182936540712153404525254668843118888520006524170760475490211563881511901605519627978778890627899956848866275690790256419453880483876489 : Int) * 100000000000000000000 * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G008082P07AtanShifted.hi) = N3.frac (336486662453705844903403260922710448469182936540712153404525254668843118888520006524170760475490211563881511901605519627978778890627899956848866275690790256419453880483876489) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (891052574225590012029663992412389159608043418976354274860221044204781244211978419670956012331356241843308691561607055601104732129614983808964415524363761411859420785865181357 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1682433312270020757975524181791137430636046012010170854005732472145732320333114811711994112238578384173250783621977752264413052404051134758414347546655088355754858269110122323 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G008082P07AtanShifted.lo) = N3.frac (1682433312270020757975524181791137430636046012010170854005732472145732320333114811711994112238578384173250783621977752264413052404051134758414347546655088355754858269110122323) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G008082P07AtanPositive.lo = N3.frac (336486662453705844903403260922710448469182936540712153404525254668843118888520006524170760475490211563881511901605519627978778890627899956848866275690790256419453880483876489) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_254085ccd886dc14
  have hBridge46 : q11EdgeS004G008082P07AtanPositive.hi = N3.frac (1682433312270020757975524181791137430636046012010170854005732472145732320333114811711994112238578384173250783621977752264413052404051134758414347546655088355754858269110122323) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a702aab97b4e982c
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (336486662453705844903403260922710448469182936540712153404525254668843118888520006524170760475490211563881511901605519627978778890627899956848866275690790256419453880483876489 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (336486662453705844903403260922710448469182936540712153404525254668843118888520006524170760475490211563881511901605519627978778890627899956848866275690790256419453880483876489 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G008082P07AtanShifted.hi) = q11EdgeS004G008082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (1682433312270020757975524181791137430636046012010170854005732472145732320333114811711994112238578384173250783621977752264413052404051134758414347546655088355754858269110122323 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1682433312270020757975524181791137430636046012010170854005732472145732320333114811711994112238578384173250783621977752264413052404051134758414347546655088355754858269110122323 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G008082P07AtanShifted.lo) = q11EdgeS004G008082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G008082P07AtanValue_exact : atanI q11EdgeS004G008082P07AtanArgument = q11EdgeS004G008082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G008082P07AtanArgument q11EdgeS004G008082P07AtanMagnitude q11EdgeS004G008082P07AtanPositive q11EdgeS004G008082P07AtanValue
    q11EdgeS004G008082P07AtanMagnitude_exact q11EdgeS004G008082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082P07AtanArgument = N3.frac (11342269369508928563) (6858820327343750000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6858820327343750000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6858820327343749999 rfl
  have hInt7 : (0 : Int) * 6858820327343750000 ≤ (11342269369508928563 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11342269369508928563 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G008082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G008082P07AtanPositive.lo = N3.frac (336486662453705844903403260922710448469182936540712153404525254668843118888520006524170760475490211563881511901605519627978778890627899956848866275690790256419453880483876489) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_254085ccd886dc14
  have hBridge10 : q11EdgeS004G008082P07AtanPositive.hi = N3.frac (1682433312270020757975524181791137430636046012010170854005732472145732320333114811711994112238578384173250783621977752264413052404051134758414347546655088355754858269110122323) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a702aab97b4e982c
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1129108746360 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (336486662453705844903403260922710448469182936540712153404525254668843118888520006524170760475490211563881511901605519627978778890627899956848866275690790256419453880483876489 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3648273703313504762934246700353203373446953199566442797384904680237105938317719643398014799555422629767157493996488824413439610746514597264251398951033563786796942925758464 rfl
  have hInt13 : (336486662453705844903403260922710448469182936540712153404525254668843118888520006524170760475490211563881511901605519627978778890627899956848866275690790256419453880483876489 : Int) * 1099511627776 < ((1129108746360 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 324018126147090296425386041952089471763438915609344342629892561266185887081790203300417321442267583501036599587172274283609207769496613247373934212745504036213203057074241535 rfl
  have hBridge14 : (rdn q11EdgeS004G008082P07AtanPositive.lo) = N3.frac (1129108746360) 1099511627776 := root129_rdn_cert (1129108746360 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1129108746362 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (1682433312270020757975524181791137430636046012010170854005732472145732320333114811711994112238578384173250783621977752264413052404051134758414347546655088355754858269110122323 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 19867750110911509518040788029304683908355557289323943782052815238978481675780938915044498497608381532126272840278180485658434739723125434200762567629224689444454360204443647 rfl
  have hInt17 : (1682433312270020757975524181791137430636046012010170854005732472145732320333114811711994112238578384173250783621977752264413052404051134758414347546655088355754858269110122323 : Int) * 1099511627776 ≤ (1129108746362 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1618464249141107496423560655232908691776073786755229983354334514493136483424758675804032182711506649121892512565565635054454802161492513788990165490853463310555545639795556352 rfl
  have hBridge18 : (rup q11EdgeS004G008082P07AtanPositive.hi) = N3.frac (1129108746362) 1099511627776 := root129_rup_cert (1129108746362 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G008082P07AtanValue.lo = N3.frac (141138593295) (137438953472) := rfl
  have hBridge20 : q11EdgeS004G008082P07AtanValue.hi = N3.frac (564554373181) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1129108746360 : Int) * 137438953472 = (141138593295 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G008082P07AtanPositive.lo) = q11EdgeS004G008082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1129108746362 : Int) * 549755813888 = (564554373181 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G008082P07AtanPositive.hi) = q11EdgeS004G008082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G008082P07 : EV := ⟨⟨((-11921475595 : Rat) / 68719476736), ((-190743609509 : Rat) / 1099511627776)⟩, ⟨((118523671965 : Rat) / 549755813888), ((118523671969 : Rat) / 549755813888)⟩, ⟨((141138593295 : Rat) / 137438953472), ((564554373181 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G008082P07AtU_exact : edge q11EdgeS004G008082P07U q11EdgeS004G008082Y = q11EdgeS004G008082P07 := by
  refine q11Edge082_exact q11EdgeS004G008082P07U q11EdgeS004G008082Y q11EdgeS004G008082P07LogArgument q11EdgeS004G008082P07AtanArgument q11EdgeS004G008082P07LogValue q11EdgeS004G008082P07AtanValue q11EdgeS004G008082P07
    q11EdgeS004G008082P07LogArgument_exact q11EdgeS004G008082P07AtanArgument_exact q11EdgeS004G008082P07LogValue_exact q11EdgeS004G008082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082P07U = N3.frac (11342269369508928563) (10684227968546950625) := rfl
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
  have hInt17 : 0 < (10684227968546950625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10684227968546950624 rfl
  have hInt18 : (0 : Int) * 10684227968546950625 ≤ (11342269369508928563 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11342269369508928563 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G008082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (17094764749675121 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17094764749675120 rfl
  have hInt22 : (0 : Int) * 17094764749675121 ≤ (10974112523750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10974112523750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G008082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G008082P07LogValue.lo = N3.frac (118523671965) (274877906944) := rfl
  have hBridge25 : q11EdgeS004G008082P07LogValue.hi = N3.frac (118523671969) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (118523671965 : Int) * (549755813888 : Int) = (118523671965 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P07LogValue.lo) = N3.frac (118523671965) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (118523671969 : Int) * (549755813888 : Int) = (118523671969 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P07LogValue.hi) = N3.frac (118523671969) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G008082P07AtanValue.lo = N3.frac (141138593295) (137438953472) := rfl
  have hBridge37 : q11EdgeS004G008082P07AtanValue.hi = N3.frac (564554373181) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((118523671965 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-431232141923 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P07LogValue.lo) - (1 : Rat)) = N3.frac (-431232141923) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (10684227968546950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5873716442613461705587425280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (11342269369508928563 : Int) * (-431232141923 : Int) * (5873716442613461705587425280000 : Int) = (-4891151114480970010895284446649 : Int) * 10684227968546950625 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS004G008082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P07LogValue.lo) - (1 : Rat))) = N3.frac (-4891151114480970010895284446649) (5873716442613461705587425280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (17094764749675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (146842911065336542639685632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (10974112523750000 : Int) * (141138593295 : Int) * (146842911065336542639685632 : Int) = (96804425266444829891015625 : Int) * 17094764749675121 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS004G008082Y * q11EdgeS004G008082P07AtanValue.lo) = N3.frac (96804425266444829891015625) (146842911065336542639685632) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5873716442613461705587425280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (146842911065336542639685632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5873716442613461705587425280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4891151114480970010895284446649 : Int) * 146842911065336542639685632 + (96804425266444829891015625 : Int) * 5873716442613461705587425280000) * (5873716442613461705587425280000 : Int) = (-1018974103823176815254659446649 : Int) * 5873716442613461705587425280000 * 146842911065336542639685632 := rfl
  have hBridge57 : ((q11EdgeS004G008082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G008082Y * q11EdgeS004G008082P07AtanValue.lo)) = N3.frac (-1018974103823176815254659446649) (5873716442613461705587425280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((118523671969 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-431232141919 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P07LogValue.hi) - (1 : Rat)) = N3.frac (-431232141919) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (10684227968546950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5873716442613461705587425280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (11342269369508928563 : Int) * (-431232141919 : Int) * (5873716442613461705587425280000 : Int) = (-4891151114435600933417248732397 : Int) * 10684227968546950625 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS004G008082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P07LogValue.hi) - (1 : Rat))) = N3.frac (-4891151114435600933417248732397) (5873716442613461705587425280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (17094764749675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (587371644261346170558742528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (10974112523750000 : Int) * (564554373181 : Int) * (587371644261346170558742528 : Int) = (387217701066465201596796875 : Int) * 17094764749675121 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G008082Y * q11EdgeS004G008082P07AtanValue.hi) = N3.frac (387217701066465201596796875) (587371644261346170558742528) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5873716442613461705587425280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (587371644261346170558742528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5873716442613461705587425280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4891151114435600933417248732397 : Int) * 587371644261346170558742528 + (387217701066465201596796875 : Int) * 5873716442613461705587425280000) * (5873716442613461705587425280000 : Int) = (-1018974103770948917449279982397 : Int) * 5873716442613461705587425280000 * 587371644261346170558742528 := rfl
  have hBridge77 : ((q11EdgeS004G008082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G008082Y * q11EdgeS004G008082P07AtanValue.hi)) = N3.frac (-1018974103770948917449279982397) (5873716442613461705587425280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5873716442613461705587425280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-190743609520 : Int) * 5873716442613461705587425280000 ≤ (-1018974103823176815254659446649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4853662849926813676919247077376 rfl
  have hInt80 : (-1018974103823176815254659446649 : Int) * 1099511627776 < ((-190743609520 : Int)+1) * 5873716442613461705587425280000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1020053592686648028668178202623 rfl
  have hBridge81 : (rdn ((q11EdgeS004G008082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G008082Y * q11EdgeS004G008082P07AtanValue.lo))) = N3.frac (-190743609520) 1099511627776 := root129_rdn_cert (-190743609520 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5873716442613461705587425280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-190743609509 : Int)-1) * 5873716442613461705587425280000 < (-1018974103770948917449279982397 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3541679355103549410124316540927 rfl
  have hInt84 : (-1018974103770948917449279982397 : Int) * 1099511627776 ≤ (-190743609509 : Int) * 5873716442613461705587425280000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2332037087509912295463108739072 rfl
  have hBridge85 : (rup ((q11EdgeS004G008082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G008082Y * q11EdgeS004G008082P07AtanValue.hi))) = N3.frac (-190743609509) 1099511627776 := root129_rup_cert (-190743609509 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G008082P07.g.lo = N3.frac (-11921475595) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-190743609520 : Int) * 68719476736 = (-11921475595 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G008082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G008082Y * q11EdgeS004G008082P07AtanValue.lo))) = q11EdgeS004G008082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G008082P07.g.hi = N3.frac (-190743609509) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-190743609509 : Int) * 1099511627776 = (-190743609509 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G008082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G008082Y * q11EdgeS004G008082P07AtanValue.hi))) = q11EdgeS004G008082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G008082P07.l.lo = N3.frac (118523671965) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (118523671965 : Int) * 549755813888 = (118523671965 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P07LogValue.lo) = q11EdgeS004G008082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G008082P07.l.hi = N3.frac (118523671969) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (118523671969 : Int) * 549755813888 = (118523671969 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P07LogValue.hi) = q11EdgeS004G008082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G008082P07.a.lo = N3.frac (141138593295) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (141138593295 : Int) * 137438953472 = (141138593295 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS004G008082P07AtanValue.lo = q11EdgeS004G008082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G008082P07.a.hi = N3.frac (564554373181) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (564554373181 : Int) * 549755813888 = (564554373181 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G008082P07AtanValue.hi = q11EdgeS004G008082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G008082P07_exact : edge (q11EdgeS004G008082X - pinnedEdge 7) q11EdgeS004G008082Y = q11EdgeS004G008082P07 := by
  rw [q11EdgeS004G008082P07U_exact]
  exact q11EdgeS004G008082P07AtU_exact

end Li2Lean.P0.Q11Data
end
