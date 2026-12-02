/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G002.Coordinates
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
def q11EdgeS000G002082P00U : Rat := ((2695498160719879287879 : Rat) / 1250004595902350605000)
def q11EdgeS000G002082P00LogArgument : Rat := ((7265740461158648201918760794397176156318641 : Rat) / 1562511489776998830916296564343866025000000)
def q11EdgeS000G002082P00AtanArgument : Rat := ((2695498160719879287879 : Rat) / 5488780775000000000)
theorem q11EdgeS000G002082P00U_exact : q11EdgeS000G002082X - pinnedEdge 0 = q11EdgeS000G002082P00U := by
  have hBridge1 : q11EdgeS000G002082X = N3.frac (3007999309695466939129) (1250004595902350605000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007999309695466939129 : Int) * 32 - (8 : Int) * 1250004595902350605000) * (1250004595902350605000 : Int) = (2695498160719879287879 : Int) * 1250004595902350605000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G002082X - pinnedEdge 0) = N3.frac (2695498160719879287879) (1250004595902350605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G002082P00U = N3.frac (2695498160719879287879) (1250004595902350605000) := rfl
  have hInt9 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2695498160719879287879 : Int) * 1250004595902350605000 = (2695498160719879287879 : Int) * 1250004595902350605000 := rfl
  have hBridge12 : (q11EdgeS000G002082X - pinnedEdge 0) = q11EdgeS000G002082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G002082P00LogArgument_exact : q11EdgeS000G002082P00U ^ 2 + q11EdgeS000G002082Y ^ 2 = q11EdgeS000G002082P00LogArgument := by
  have hBridge1 : q11EdgeS000G002082P00U = N3.frac (2695498160719879287879) (1250004595902350605000) := rfl
  have hInt2 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1562511489776998830916296564343866025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2695498160719879287879 : Int) * (2695498160719879287879 : Int) * (1562511489776998830916296564343866025000000 : Int) = (7265710334444252192318135794397176156318641 : Int) * 1250004595902350605000 * 1250004595902350605000 := rfl
  have hBridge6 : (q11EdgeS000G002082P00U * q11EdgeS000G002082P00U) = N3.frac (7265710334444252192318135794397176156318641) (1562511489776998830916296564343866025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P00U ^ 2) = (q11EdgeS000G002082P00U * q11EdgeS000G002082P00U) := pow_two q11EdgeS000G002082P00U
  have hBridge8 : (q11EdgeS000G002082P00U ^ 2) = N3.frac (7265710334444252192318135794397176156318641) (1562511489776998830916296564343866025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082Y = N3.frac (1097756155000000) (250000919180470121) := rfl
  have hInt10 : (250000919180470121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250000919180470121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62500459591079953236651862573754641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1097756155000000 : Int) * (1097756155000000 : Int) * (62500459591079953236651862573754641 : Int) = (1205068575840384025000000000000 : Int) * 250000919180470121 * 250000919180470121 := rfl
  have hBridge14 : (q11EdgeS000G002082Y * q11EdgeS000G002082Y) = N3.frac (1205068575840384025000000000000) (62500459591079953236651862573754641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G002082Y ^ 2) = (q11EdgeS000G002082Y * q11EdgeS000G002082Y) := pow_two q11EdgeS000G002082Y
  have hBridge16 : (q11EdgeS000G002082Y ^ 2) = N3.frac (1205068575840384025000000000000) (62500459591079953236651862573754641) := hBridge15.trans hBridge14
  have hInt17 : (1562511489776998830916296564343866025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62500459591079953236651862573754641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1562511489776998830916296564343866025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((7265710334444252192318135794397176156318641 : Int) * 62500459591079953236651862573754641 + (1205068575840384025000000000000 : Int) * 1562511489776998830916296564343866025000000) * (1562511489776998830916296564343866025000000 : Int) = (7265740461158648201918760794397176156318641 : Int) * 1562511489776998830916296564343866025000000 * 62500459591079953236651862573754641 := rfl
  have hBridge21 : ((q11EdgeS000G002082P00U ^ 2) + (q11EdgeS000G002082Y ^ 2)) = N3.frac (7265740461158648201918760794397176156318641) (1562511489776998830916296564343866025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G002082P00LogArgument = N3.frac (7265740461158648201918760794397176156318641) (1562511489776998830916296564343866025000000) := rfl
  have hInt23 : (1562511489776998830916296564343866025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1562511489776998830916296564343866025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7265740461158648201918760794397176156318641 : Int) * 1562511489776998830916296564343866025000000 = (7265740461158648201918760794397176156318641 : Int) * 1562511489776998830916296564343866025000000 := rfl
  have hBridge26 : ((q11EdgeS000G002082P00U ^ 2) + (q11EdgeS000G002082Y ^ 2)) = q11EdgeS000G002082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G002082P00AtanArgument_exact : q11EdgeS000G002082P00U / q11EdgeS000G002082Y = q11EdgeS000G002082P00AtanArgument := by
  have hBridge1 : q11EdgeS000G002082P00U = N3.frac (2695498160719879287879) (1250004595902350605000) := rfl
  have hBridge2 : q11EdgeS000G002082Y = N3.frac (1097756155000000) (250000919180470121) := rfl
  have hInt3 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250000919180470121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5488780775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1097756155000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2695498160719879287879 : Int) * 250000919180470121 * (5488780775000000000 : Int) = (2695498160719879287879 : Int) * 1250004595902350605000 * (1097756155000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G002082P00U / q11EdgeS000G002082Y) = N3.frac (2695498160719879287879) (5488780775000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G002082P00AtanArgument = N3.frac (2695498160719879287879) (5488780775000000000) := rfl
  have hInt10 : (5488780775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5488780775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2695498160719879287879 : Int) * 5488780775000000000 = (2695498160719879287879 : Int) * 5488780775000000000 := rfl
  have hBridge13 : (q11EdgeS000G002082P00U / q11EdgeS000G002082Y) = q11EdgeS000G002082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G002082P00LogK : Int := 2
def q11EdgeS000G002082P00LogDown : Rat := ((319548295073 : Rat) / 274877906944)
def q11EdgeS000G002082P00LogUp : Rat := ((1278193180293 : Rat) / 1099511627776)
def q11EdgeS000G002082P00LogY : Rat := ((44670388129 : Rat) / 594426202017)
theorem q11EdgeS000G002082P00LogK_exact : logRed q11EdgeS000G002082P00LogArgument = q11EdgeS000G002082P00LogK := by
  have hBridge1 : q11EdgeS000G002082P00LogArgument = N3.frac (7265740461158648201918760794397176156318641) (1562511489776998830916296564343866025000000) := rfl
  have hInt2 : (1562511489776998830916296564343866025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-332523272255177290384966538894448466653039 : Int) * 7265740461158648201918760794397176156318641 + (1546246417583866428739358960026822086107635 : Int) * 1562511489776998830916296564343866025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G002082P00LogArgument.num = (7265740461158648201918760794397176156318641 : Int) ∧ q11EdgeS000G002082P00LogArgument.den = (1562511489776998830916296564343866025000000 : Nat) := N3.canonical hInt2 (-332523272255177290384966538894448466653039) (1546246417583866428739358960026822086107635) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 7265740461158648201918760794397176156318641 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (7265740461158648201918760794397176156318641 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 7265740461158648201918760794397176156318641 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1562511489776998830916296564343866025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1562511489776998830916296564343866025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1562511489776998830916296564343866025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1562511489776998830916296564343866025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6250045959107995323665186257375464100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7265740461158648201918760794397176156318641 : Int) * 1 * (6250045959107995323665186257375464100000000 : Int) = (7265740461158648201918760794397176156318641 : Int) * 1562511489776998830916296564343866025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G002082P00LogArgument / pow2z (2 : Int)) = N3.frac (7265740461158648201918760794397176156318641) (6250045959107995323665186257375464100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (6250045959107995323665186257375464100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6250045959107995323665186257375464099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (7265740461158648201918760794397176156318641 : Int) * 3 ≤ (4 : Int) * 6250045959107995323665186257375464100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3202962452956036688904462646310327931044077 rfl
  have hBridge42 : (q11EdgeS000G002082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (6250045959107995323665186257375464100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6250045959107995323665186257375464099999999 rfl
  have hInt45 : (2 : Int) * 6250045959107995323665186257375464100000000 ≤ (7265740461158648201918760794397176156318641 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9297129465259953958425909868440600268955923 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G002082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G002082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G002082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 7265740461158648201918760794397176156318641 : Int) - (Nat.log2 1562511489776998830916296564343866025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G002082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G002082P00LogDown_exact : rdn (q11EdgeS000G002082P00LogArgument / pow2z q11EdgeS000G002082P00LogK) = q11EdgeS000G002082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G002082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G002082P00LogK]
  have hBridge8 : pow2z q11EdgeS000G002082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082P00LogArgument = N3.frac (7265740461158648201918760794397176156318641) (1562511489776998830916296564343866025000000) := rfl
  have hInt10 : (1562511489776998830916296564343866025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6250045959107995323665186257375464100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7265740461158648201918760794397176156318641 : Int) * 1 * (6250045959107995323665186257375464100000000 : Int) = (7265740461158648201918760794397176156318641 : Int) * 1562511489776998830916296564343866025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082P00LogArgument / pow2z q11EdgeS000G002082P00LogK) = N3.frac (7265740461158648201918760794397176156318641) (6250045959107995323665186257375464100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6250045959107995323665186257375464100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1278193180292 : Int) * 6250045959107995323665186257375464100000000 ≤ (7265740461158648201918760794397176156318641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3078261231163895443132717183250476442172416 rfl
  have hInt18 : (7265740461158648201918760794397176156318641 : Int) * 1099511627776 < ((1278193180292 : Int)+1) * 6250045959107995323665186257375464100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3171784727944099880532469074124987657827583 rfl
  have hBridge19 : (rdn (q11EdgeS000G002082P00LogArgument / pow2z q11EdgeS000G002082P00LogK)) = N3.frac (1278193180292) 1099511627776 := root129_rdn_cert (1278193180292 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G002082P00LogDown = N3.frac (319548295073) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1278193180292 : Int) * 274877906944 = (319548295073 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G002082P00LogArgument / pow2z q11EdgeS000G002082P00LogK)) = q11EdgeS000G002082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G002082P00LogUp_exact : rup (q11EdgeS000G002082P00LogArgument / pow2z q11EdgeS000G002082P00LogK) = q11EdgeS000G002082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G002082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G002082P00LogK]
  have hBridge8 : pow2z q11EdgeS000G002082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082P00LogArgument = N3.frac (7265740461158648201918760794397176156318641) (1562511489776998830916296564343866025000000) := rfl
  have hInt10 : (1562511489776998830916296564343866025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6250045959107995323665186257375464100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7265740461158648201918760794397176156318641 : Int) * 1 * (6250045959107995323665186257375464100000000 : Int) = (7265740461158648201918760794397176156318641 : Int) * 1562511489776998830916296564343866025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082P00LogArgument / pow2z q11EdgeS000G002082P00LogK) = N3.frac (7265740461158648201918760794397176156318641) (6250045959107995323665186257375464100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6250045959107995323665186257375464100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1278193180293 : Int)-1) * 6250045959107995323665186257375464100000000 < (7265740461158648201918760794397176156318641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3078261231163895443132717183250476442172415 rfl
  have hInt18 : (7265740461158648201918760794397176156318641 : Int) * 1099511627776 ≤ (1278193180293 : Int) * 6250045959107995323665186257375464100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3171784727944099880532469074124987657827584 rfl
  have hBridge19 : (rup (q11EdgeS000G002082P00LogArgument / pow2z q11EdgeS000G002082P00LogK)) = N3.frac (1278193180293) 1099511627776 := root129_rup_cert (1278193180293 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G002082P00LogUp = N3.frac (1278193180293) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1278193180293 : Int) * 1099511627776 = (1278193180293 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G002082P00LogArgument / pow2z q11EdgeS000G002082P00LogK)) = q11EdgeS000G002082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G002082P00LogY_exact : logCoordinate q11EdgeS000G002082P00LogDown = q11EdgeS000G002082P00LogY := by
  have hBridge1 : q11EdgeS000G002082P00LogDown = N3.frac (319548295073) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((319548295073 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (44670388129 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS000G002082P00LogDown - (1 : Rat)) = N3.frac (44670388129) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((319548295073 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (594426202017 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS000G002082P00LogDown + (1 : Rat)) = N3.frac (594426202017) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (594426202017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (594426202017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (44670388129 : Int) * 274877906944 * (594426202017 : Int) = (44670388129 : Int) * 274877906944 * (594426202017 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G002082P00LogDown - (1 : Rat)) / (q11EdgeS000G002082P00LogDown + (1 : Rat))) = N3.frac (44670388129) (594426202017) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G002082P00LogDown = ((q11EdgeS000G002082P00LogDown - (1 : Rat)) / (q11EdgeS000G002082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G002082P00LogDown = N3.frac (44670388129) (594426202017) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G002082P00LogY = N3.frac (44670388129) (594426202017) := rfl
  have hInt23 : (594426202017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (594426202017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44670388129 : Int) * 594426202017 = (44670388129 : Int) * 594426202017 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G002082P00LogDown = q11EdgeS000G002082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G002082P00LogH0 : Rat := ((708171532146756481654325802186421673862873332468784836149527781416399107863081932771922297250237247265072012283052628996 : Rat) / 706836424609447057702692326358111034759731496803690846664675688969386821821048670376272212367050272863667636753456190955)
def q11EdgeS000G002082P00LogH1 : Rat := ((669078070479134045989058892188800745439159938878691297539887630397114071276946910919362486621401 : Rat) / 2000428494496427445893636818127193123878054035376837515501412513474074342945746632024165193431595)
def q11EdgeS000G002082P00LogH2 : Rat := ((1136876202065105362947430079889220447057741444142484372163307597444056096 : Rat) / 5661443047172245674671823496327921067573688349138103382816203919162101355)
def q11EdgeS000G002082P00LogH3 : Rat := ((459806800529265157597425115699536522745452565565 : Rat) / 3204507180792130407234703884221042722111683213039)
def q11EdgeS000G002082P00LogH4 : Rat := ((144619503639565473356924 : Rat) / 1295589202029302747850393)
def q11EdgeS000G002082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G002082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G002082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G002082P00LogP1 : Rat := ((1995443575595504120641 : Rat) / 353342509644355294868289)
def q11EdgeS000G002082P00LogP2 : Rat := ((3981795063385370368192841820850410682250881 : Rat) / 124850929121771314567585865619001664497857787521)
def q11EdgeS000G002082P00LogP3 : Rat := ((7945447378570230417999770410022029696845220101677098756452534721 : Rat) / 44115140627316200062377845425931852474600168954322883502463926642821569)
def q11EdgeS000G002082P00LogP4 : Rat := ((15854691926800105628142009909085277903189053029410214046737017505773248888684625276161 : Rat) / 15587754502569564513456910271120985380867953522416915705205811793304475399577246483305183325441)
def q11EdgeS000G002082P00LogP5 : Rat := ((31637143148379175458900371703743174472588204652288603012792577923323468586960147428795836385831858085339201 : Rat) / 5507816295658029021059940205387878192932972702366422181802667706254962247956223405529393862600391736600007559117840449)
def q11EdgeS000G002082P00LogP6 : Rat := ((63130134045628546443429402347435234439695764676598879698372662130062045428524167052919111136756183955168822571476601825710547841 : Rat) / 1946145632567884373565229628427952522209563701522211567262277145670021104056610478511428647575658753134496689873163542649628967659357571621761)
theorem q11EdgeS000G002082P00LogH6_exact : hsum (q11EdgeS000G002082P00LogY ^ 2) 6 0 = q11EdgeS000G002082P00LogH6 := by
  have hBridge1 : q11EdgeS000G002082P00LogY = N3.frac (44670388129) (594426202017) := rfl
  have hInt2 : (594426202017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (594426202017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (353342509644355294868289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44670388129 : Int) * (44670388129 : Int) * (353342509644355294868289 : Int) = (1995443575595504120641 : Int) * 594426202017 * 594426202017 := rfl
  have hBridge6 : (q11EdgeS000G002082P00LogY * q11EdgeS000G002082P00LogY) = N3.frac (1995443575595504120641) (353342509644355294868289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P00LogY ^ 2) = (q11EdgeS000G002082P00LogY * q11EdgeS000G002082P00LogY) := pow_two q11EdgeS000G002082P00LogY
  have hBridge8 : (q11EdgeS000G002082P00LogY ^ 2) = N3.frac (1995443575595504120641) (353342509644355294868289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G002082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G002082P00LogH5_exact : hsum (q11EdgeS000G002082P00LogY ^ 2) 5 1 = q11EdgeS000G002082P00LogH5 := by
  have hBridge1 : q11EdgeS000G002082P00LogY = N3.frac (44670388129) (594426202017) := rfl
  have hInt2 : (594426202017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (594426202017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (353342509644355294868289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44670388129 : Int) * (44670388129 : Int) * (353342509644355294868289 : Int) = (1995443575595504120641 : Int) * 594426202017 * 594426202017 := rfl
  have hBridge6 : (q11EdgeS000G002082P00LogY * q11EdgeS000G002082P00LogY) = N3.frac (1995443575595504120641) (353342509644355294868289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P00LogY ^ 2) = (q11EdgeS000G002082P00LogY * q11EdgeS000G002082P00LogY) := pow_two q11EdgeS000G002082P00LogY
  have hBridge8 : (q11EdgeS000G002082P00LogY ^ 2) = N3.frac (1995443575595504120641) (353342509644355294868289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G002082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (353342509644355294868289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1995443575595504120641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 353342509644355294868289 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G002082P00LogY ^ 2) * q11EdgeS000G002082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G002082P00LogY ^ 2) * q11EdgeS000G002082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G002082P00LogY ^ 2) * q11EdgeS000G002082P00LogH6)) = q11EdgeS000G002082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G002082P00LogY ^ 2) 5 0 q11EdgeS000G002082P00LogH6 q11EdgeS000G002082P00LogH5 q11EdgeS000G002082P00LogH6_exact hBridge32
theorem q11EdgeS000G002082P00LogH4_exact : hsum (q11EdgeS000G002082P00LogY ^ 2) 4 2 = q11EdgeS000G002082P00LogH4 := by
  have hBridge1 : q11EdgeS000G002082P00LogY = N3.frac (44670388129) (594426202017) := rfl
  have hInt2 : (594426202017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (594426202017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (353342509644355294868289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44670388129 : Int) * (44670388129 : Int) * (353342509644355294868289 : Int) = (1995443575595504120641 : Int) * 594426202017 * 594426202017 := rfl
  have hBridge6 : (q11EdgeS000G002082P00LogY * q11EdgeS000G002082P00LogY) = N3.frac (1995443575595504120641) (353342509644355294868289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P00LogY ^ 2) = (q11EdgeS000G002082P00LogY * q11EdgeS000G002082P00LogY) := pow_two q11EdgeS000G002082P00LogY
  have hBridge8 : (q11EdgeS000G002082P00LogY ^ 2) = N3.frac (1995443575595504120641) (353342509644355294868289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082P00LogH4 = N3.frac (144619503639565473356924) (1295589202029302747850393) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G002082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (353342509644355294868289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3886767606087908243551179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1995443575595504120641 : Int) * (1 : Int) * (3886767606087908243551179 : Int) = (1995443575595504120641 : Int) * 353342509644355294868289 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G002082P00LogY ^ 2) * q11EdgeS000G002082P00LogH5) = N3.frac (1995443575595504120641) (3886767606087908243551179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3886767606087908243551179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1295589202029302747850393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3886767606087908243551179 + (1995443575595504120641 : Int) * 9) * (1295589202029302747850393 : Int) = (144619503639565473356924 : Int) * 9 * 3886767606087908243551179 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G002082P00LogY ^ 2) * q11EdgeS000G002082P00LogH5)) = N3.frac (144619503639565473356924) (1295589202029302747850393) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1295589202029302747850393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1295589202029302747850393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (144619503639565473356924 : Int) * 1295589202029302747850393 = (144619503639565473356924 : Int) * 1295589202029302747850393 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G002082P00LogY ^ 2) * q11EdgeS000G002082P00LogH5)) = q11EdgeS000G002082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G002082P00LogY ^ 2) 4 1 q11EdgeS000G002082P00LogH5 q11EdgeS000G002082P00LogH4 q11EdgeS000G002082P00LogH5_exact hBridge32
theorem q11EdgeS000G002082P00LogH3_exact : hsum (q11EdgeS000G002082P00LogY ^ 2) 3 3 = q11EdgeS000G002082P00LogH3 := by
  have hBridge1 : q11EdgeS000G002082P00LogY = N3.frac (44670388129) (594426202017) := rfl
  have hInt2 : (594426202017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (594426202017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (353342509644355294868289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44670388129 : Int) * (44670388129 : Int) * (353342509644355294868289 : Int) = (1995443575595504120641 : Int) * 594426202017 * 594426202017 := rfl
  have hBridge6 : (q11EdgeS000G002082P00LogY * q11EdgeS000G002082P00LogY) = N3.frac (1995443575595504120641) (353342509644355294868289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P00LogY ^ 2) = (q11EdgeS000G002082P00LogY * q11EdgeS000G002082P00LogY) := pow_two q11EdgeS000G002082P00LogY
  have hBridge8 : (q11EdgeS000G002082P00LogY ^ 2) = N3.frac (1995443575595504120641) (353342509644355294868289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082P00LogH3 = N3.frac (459806800529265157597425115699536522745452565565) (3204507180792130407234703884221042722111683213039) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G002082P00LogH4 = N3.frac (144619503639565473356924) (1295589202029302747850393) := rfl
  have hInt19 : (353342509644355294868289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1295589202029302747850393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (457786740113161486747814840603006103158811887577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1995443575595504120641 : Int) * (144619503639565473356924 : Int) * (457786740113161486747814840603006103158811887577 : Int) = (288580059443381549944325013790059940948668284 : Int) * 353342509644355294868289 * 1295589202029302747850393 := rfl
  have hBridge23 : ((q11EdgeS000G002082P00LogY ^ 2) * q11EdgeS000G002082P00LogH4) = N3.frac (288580059443381549944325013790059940948668284) (457786740113161486747814840603006103158811887577) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (457786740113161486747814840603006103158811887577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3204507180792130407234703884221042722111683213039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 457786740113161486747814840603006103158811887577 + (288580059443381549944325013790059940948668284 : Int) * 7) * (3204507180792130407234703884221042722111683213039 : Int) = (459806800529265157597425115699536522745452565565 : Int) * 7 * 457786740113161486747814840603006103158811887577 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G002082P00LogY ^ 2) * q11EdgeS000G002082P00LogH4)) = N3.frac (459806800529265157597425115699536522745452565565) (3204507180792130407234703884221042722111683213039) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3204507180792130407234703884221042722111683213039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3204507180792130407234703884221042722111683213039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (459806800529265157597425115699536522745452565565 : Int) * 3204507180792130407234703884221042722111683213039 = (459806800529265157597425115699536522745452565565 : Int) * 3204507180792130407234703884221042722111683213039 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G002082P00LogY ^ 2) * q11EdgeS000G002082P00LogH4)) = q11EdgeS000G002082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G002082P00LogY ^ 2) 3 2 q11EdgeS000G002082P00LogH4 q11EdgeS000G002082P00LogH3 q11EdgeS000G002082P00LogH4_exact hBridge32
theorem q11EdgeS000G002082P00LogH2_exact : hsum (q11EdgeS000G002082P00LogY ^ 2) 2 4 = q11EdgeS000G002082P00LogH2 := by
  have hBridge1 : q11EdgeS000G002082P00LogY = N3.frac (44670388129) (594426202017) := rfl
  have hInt2 : (594426202017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (594426202017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (353342509644355294868289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44670388129 : Int) * (44670388129 : Int) * (353342509644355294868289 : Int) = (1995443575595504120641 : Int) * 594426202017 * 594426202017 := rfl
  have hBridge6 : (q11EdgeS000G002082P00LogY * q11EdgeS000G002082P00LogY) = N3.frac (1995443575595504120641) (353342509644355294868289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P00LogY ^ 2) = (q11EdgeS000G002082P00LogY * q11EdgeS000G002082P00LogY) := pow_two q11EdgeS000G002082P00LogY
  have hBridge8 : (q11EdgeS000G002082P00LogY ^ 2) = N3.frac (1995443575595504120641) (353342509644355294868289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082P00LogH2 = N3.frac (1136876202065105362947430079889220447057741444142484372163307597444056096) (5661443047172245674671823496327921067573688349138103382816203919162101355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G002082P00LogH3 = N3.frac (459806800529265157597425115699536522745452565565) (3204507180792130407234703884221042722111683213039) := rfl
  have hInt19 : (353342509644355294868289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3204507180792130407234703884221042722111683213039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1132288609434449134934364699265584213514737669827620676563240783832420271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1995443575595504120641 : Int) * (459806800529265157597425115699536522745452565565 : Int) * (1132288609434449134934364699265584213514737669827620676563240783832420271 : Int) = (917518526131245602613076124727246708600754862972739120013362722327165 : Int) * 353342509644355294868289 * 3204507180792130407234703884221042722111683213039 := rfl
  have hBridge23 : ((q11EdgeS000G002082P00LogY ^ 2) * q11EdgeS000G002082P00LogH3) = N3.frac (917518526131245602613076124727246708600754862972739120013362722327165) (1132288609434449134934364699265584213514737669827620676563240783832420271) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1132288609434449134934364699265584213514737669827620676563240783832420271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5661443047172245674671823496327921067573688349138103382816203919162101355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1132288609434449134934364699265584213514737669827620676563240783832420271 + (917518526131245602613076124727246708600754862972739120013362722327165 : Int) * 5) * (5661443047172245674671823496327921067573688349138103382816203919162101355 : Int) = (1136876202065105362947430079889220447057741444142484372163307597444056096 : Int) * 5 * 1132288609434449134934364699265584213514737669827620676563240783832420271 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G002082P00LogY ^ 2) * q11EdgeS000G002082P00LogH3)) = N3.frac (1136876202065105362947430079889220447057741444142484372163307597444056096) (5661443047172245674671823496327921067573688349138103382816203919162101355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5661443047172245674671823496327921067573688349138103382816203919162101355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5661443047172245674671823496327921067573688349138103382816203919162101355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1136876202065105362947430079889220447057741444142484372163307597444056096 : Int) * 5661443047172245674671823496327921067573688349138103382816203919162101355 = (1136876202065105362947430079889220447057741444142484372163307597444056096 : Int) * 5661443047172245674671823496327921067573688349138103382816203919162101355 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G002082P00LogY ^ 2) * q11EdgeS000G002082P00LogH3)) = q11EdgeS000G002082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G002082P00LogY ^ 2) 2 3 q11EdgeS000G002082P00LogH3 q11EdgeS000G002082P00LogH2 q11EdgeS000G002082P00LogH3_exact hBridge32
theorem q11EdgeS000G002082P00LogH1_exact : hsum (q11EdgeS000G002082P00LogY ^ 2) 1 5 = q11EdgeS000G002082P00LogH1 := by
  have hBridge1 : q11EdgeS000G002082P00LogY = N3.frac (44670388129) (594426202017) := rfl
  have hInt2 : (594426202017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (594426202017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (353342509644355294868289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44670388129 : Int) * (44670388129 : Int) * (353342509644355294868289 : Int) = (1995443575595504120641 : Int) * 594426202017 * 594426202017 := rfl
  have hBridge6 : (q11EdgeS000G002082P00LogY * q11EdgeS000G002082P00LogY) = N3.frac (1995443575595504120641) (353342509644355294868289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P00LogY ^ 2) = (q11EdgeS000G002082P00LogY * q11EdgeS000G002082P00LogY) := pow_two q11EdgeS000G002082P00LogY
  have hBridge8 : (q11EdgeS000G002082P00LogY ^ 2) = N3.frac (1995443575595504120641) (353342509644355294868289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082P00LogH1 = N3.frac (669078070479134045989058892188800745439159938878691297539887630397114071276946910919362486621401) (2000428494496427445893636818127193123878054035376837515501412513474074342945746632024165193431595) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G002082P00LogH2 = N3.frac (1136876202065105362947430079889220447057741444142484372163307597444056096) (5661443047172245674671823496327921067573688349138103382816203919162101355) := rfl
  have hInt19 : (353342509644355294868289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5661443047172245674671823496327921067573688349138103382816203919162101355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2000428494496427445893636818127193123878054035376837515501412513474074342945746632024165193431595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1995443575595504120641 : Int) * (1136876202065105362947430079889220447057741444142484372163307597444056096 : Int) * (2000428494496427445893636818127193123878054035376837515501412513474074342945746632024165193431595 : Int) = (2268572313658230691179952813069704146475260419745459039416792572422623628364700244640755477536 : Int) * 353342509644355294868289 * 5661443047172245674671823496327921067573688349138103382816203919162101355 := rfl
  have hBridge23 : ((q11EdgeS000G002082P00LogY ^ 2) * q11EdgeS000G002082P00LogH2) = N3.frac (2268572313658230691179952813069704146475260419745459039416792572422623628364700244640755477536) (2000428494496427445893636818127193123878054035376837515501412513474074342945746632024165193431595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2000428494496427445893636818127193123878054035376837515501412513474074342945746632024165193431595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2000428494496427445893636818127193123878054035376837515501412513474074342945746632024165193431595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2000428494496427445893636818127193123878054035376837515501412513474074342945746632024165193431595 + (2268572313658230691179952813069704146475260419745459039416792572422623628364700244640755477536 : Int) * 3) * (2000428494496427445893636818127193123878054035376837515501412513474074342945746632024165193431595 : Int) = (669078070479134045989058892188800745439159938878691297539887630397114071276946910919362486621401 : Int) * 3 * 2000428494496427445893636818127193123878054035376837515501412513474074342945746632024165193431595 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G002082P00LogY ^ 2) * q11EdgeS000G002082P00LogH2)) = N3.frac (669078070479134045989058892188800745439159938878691297539887630397114071276946910919362486621401) (2000428494496427445893636818127193123878054035376837515501412513474074342945746632024165193431595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2000428494496427445893636818127193123878054035376837515501412513474074342945746632024165193431595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2000428494496427445893636818127193123878054035376837515501412513474074342945746632024165193431595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (669078070479134045989058892188800745439159938878691297539887630397114071276946910919362486621401 : Int) * 2000428494496427445893636818127193123878054035376837515501412513474074342945746632024165193431595 = (669078070479134045989058892188800745439159938878691297539887630397114071276946910919362486621401 : Int) * 2000428494496427445893636818127193123878054035376837515501412513474074342945746632024165193431595 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G002082P00LogY ^ 2) * q11EdgeS000G002082P00LogH2)) = q11EdgeS000G002082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G002082P00LogY ^ 2) 1 4 q11EdgeS000G002082P00LogH2 q11EdgeS000G002082P00LogH1 q11EdgeS000G002082P00LogH2_exact hBridge32
theorem q11EdgeS000G002082P00LogH0_exact : hsum (q11EdgeS000G002082P00LogY ^ 2) 0 6 = q11EdgeS000G002082P00LogH0 := by
  have hBridge1 : q11EdgeS000G002082P00LogY = N3.frac (44670388129) (594426202017) := rfl
  have hInt2 : (594426202017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (594426202017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (353342509644355294868289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44670388129 : Int) * (44670388129 : Int) * (353342509644355294868289 : Int) = (1995443575595504120641 : Int) * 594426202017 * 594426202017 := rfl
  have hBridge6 : (q11EdgeS000G002082P00LogY * q11EdgeS000G002082P00LogY) = N3.frac (1995443575595504120641) (353342509644355294868289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P00LogY ^ 2) = (q11EdgeS000G002082P00LogY * q11EdgeS000G002082P00LogY) := pow_two q11EdgeS000G002082P00LogY
  have hBridge8 : (q11EdgeS000G002082P00LogY ^ 2) = N3.frac (1995443575595504120641) (353342509644355294868289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082P00LogH0 = N3.frac (708171532146756481654325802186421673862873332468784836149527781416399107863081932771922297250237247265072012283052628996) (706836424609447057702692326358111034759731496803690846664675688969386821821048670376272212367050272863667636753456190955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G002082P00LogH1 = N3.frac (669078070479134045989058892188800745439159938878691297539887630397114071276946910919362486621401) (2000428494496427445893636818127193123878054035376837515501412513474074342945746632024165193431595) := rfl
  have hInt19 : (353342509644355294868289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2000428494496427445893636818127193123878054035376837515501412513474074342945746632024165193431595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (706836424609447057702692326358111034759731496803690846664675688969386821821048670376272212367050272863667636753456190955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1995443575595504120641 : Int) * (669078070479134045989058892188800745439159938878691297539887630397114071276946910919362486621401 : Int) * (706836424609447057702692326358111034759731496803690846664675688969386821821048670376272212367050272863667636753456190955 : Int) = (1335107537309423951633475828310639103141835665093989484852092447012286042033262395650084883186974401404375529596438041 : Int) * 353342509644355294868289 * 2000428494496427445893636818127193123878054035376837515501412513474074342945746632024165193431595 := rfl
  have hBridge23 : ((q11EdgeS000G002082P00LogY ^ 2) * q11EdgeS000G002082P00LogH1) = N3.frac (1335107537309423951633475828310639103141835665093989484852092447012286042033262395650084883186974401404375529596438041) (706836424609447057702692326358111034759731496803690846664675688969386821821048670376272212367050272863667636753456190955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (706836424609447057702692326358111034759731496803690846664675688969386821821048670376272212367050272863667636753456190955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (706836424609447057702692326358111034759731496803690846664675688969386821821048670376272212367050272863667636753456190955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 706836424609447057702692326358111034759731496803690846664675688969386821821048670376272212367050272863667636753456190955 + (1335107537309423951633475828310639103141835665093989484852092447012286042033262395650084883186974401404375529596438041 : Int) * 1) * (706836424609447057702692326358111034759731496803690846664675688969386821821048670376272212367050272863667636753456190955 : Int) = (708171532146756481654325802186421673862873332468784836149527781416399107863081932771922297250237247265072012283052628996 : Int) * 1 * 706836424609447057702692326358111034759731496803690846664675688969386821821048670376272212367050272863667636753456190955 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G002082P00LogY ^ 2) * q11EdgeS000G002082P00LogH1)) = N3.frac (708171532146756481654325802186421673862873332468784836149527781416399107863081932771922297250237247265072012283052628996) (706836424609447057702692326358111034759731496803690846664675688969386821821048670376272212367050272863667636753456190955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (706836424609447057702692326358111034759731496803690846664675688969386821821048670376272212367050272863667636753456190955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (706836424609447057702692326358111034759731496803690846664675688969386821821048670376272212367050272863667636753456190955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (708171532146756481654325802186421673862873332468784836149527781416399107863081932771922297250237247265072012283052628996 : Int) * 706836424609447057702692326358111034759731496803690846664675688969386821821048670376272212367050272863667636753456190955 = (708171532146756481654325802186421673862873332468784836149527781416399107863081932771922297250237247265072012283052628996 : Int) * 706836424609447057702692326358111034759731496803690846664675688969386821821048670376272212367050272863667636753456190955 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G002082P00LogY ^ 2) * q11EdgeS000G002082P00LogH1)) = q11EdgeS000G002082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G002082P00LogY ^ 2) 0 5 q11EdgeS000G002082P00LogH1 q11EdgeS000G002082P00LogH0 q11EdgeS000G002082P00LogH1_exact hBridge32
theorem q11EdgeS000G002082P00LogP0_exact : (q11EdgeS000G002082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G002082P00LogP0 := by
  have hBridge1 : q11EdgeS000G002082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G002082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G002082P00LogP1_exact : (q11EdgeS000G002082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G002082P00LogP1 := by
  have hBridge1 : q11EdgeS000G002082P00LogP1 = N3.frac (1995443575595504120641) (353342509644355294868289) := rfl
  have hBridge2 : q11EdgeS000G002082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G002082P00LogY = N3.frac (44670388129) (594426202017) := rfl
  have hInt4 : (594426202017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (594426202017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (353342509644355294868289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (44670388129 : Int) * (44670388129 : Int) * (353342509644355294868289 : Int) = (1995443575595504120641 : Int) * 594426202017 * 594426202017 := rfl
  have hBridge8 : (q11EdgeS000G002082P00LogY * q11EdgeS000G002082P00LogY) = N3.frac (1995443575595504120641) (353342509644355294868289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P00LogY ^ 2) = (q11EdgeS000G002082P00LogY * q11EdgeS000G002082P00LogY) := pow_two q11EdgeS000G002082P00LogY
  have hBridge10 : (q11EdgeS000G002082P00LogY ^ 2) = N3.frac (1995443575595504120641) (353342509644355294868289) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (353342509644355294868289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (353342509644355294868289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1995443575595504120641 : Int) * (353342509644355294868289 : Int) = (1995443575595504120641 : Int) * 1 * 353342509644355294868289 := rfl
  have hBridge15 : (q11EdgeS000G002082P00LogP0 * (q11EdgeS000G002082P00LogY ^ 2)) = N3.frac (1995443575595504120641) (353342509644355294868289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (353342509644355294868289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (353342509644355294868289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1995443575595504120641 : Int) * 353342509644355294868289 = (1995443575595504120641 : Int) * 353342509644355294868289 := rfl
  have hBridge19 : (q11EdgeS000G002082P00LogP0 * (q11EdgeS000G002082P00LogY ^ 2)) = q11EdgeS000G002082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P00LogY ^ 2) 0 q11EdgeS000G002082P00LogP0 q11EdgeS000G002082P00LogP1 q11EdgeS000G002082P00LogP0_exact hBridge19
theorem q11EdgeS000G002082P00LogP2_exact : (q11EdgeS000G002082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G002082P00LogP2 := by
  have hBridge1 : q11EdgeS000G002082P00LogP2 = N3.frac (3981795063385370368192841820850410682250881) (124850929121771314567585865619001664497857787521) := rfl
  have hBridge2 : q11EdgeS000G002082P00LogP1 = N3.frac (1995443575595504120641) (353342509644355294868289) := rfl
  have hBridge3 : q11EdgeS000G002082P00LogY = N3.frac (44670388129) (594426202017) := rfl
  have hInt4 : (594426202017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (594426202017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (353342509644355294868289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (44670388129 : Int) * (44670388129 : Int) * (353342509644355294868289 : Int) = (1995443575595504120641 : Int) * 594426202017 * 594426202017 := rfl
  have hBridge8 : (q11EdgeS000G002082P00LogY * q11EdgeS000G002082P00LogY) = N3.frac (1995443575595504120641) (353342509644355294868289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P00LogY ^ 2) = (q11EdgeS000G002082P00LogY * q11EdgeS000G002082P00LogY) := pow_two q11EdgeS000G002082P00LogY
  have hBridge10 : (q11EdgeS000G002082P00LogY ^ 2) = N3.frac (1995443575595504120641) (353342509644355294868289) := hBridge9.trans hBridge8
  have hInt11 : (353342509644355294868289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (353342509644355294868289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (124850929121771314567585865619001664497857787521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1995443575595504120641 : Int) * (1995443575595504120641 : Int) * (124850929121771314567585865619001664497857787521 : Int) = (3981795063385370368192841820850410682250881 : Int) * 353342509644355294868289 * 353342509644355294868289 := rfl
  have hBridge15 : (q11EdgeS000G002082P00LogP1 * (q11EdgeS000G002082P00LogY ^ 2)) = N3.frac (3981795063385370368192841820850410682250881) (124850929121771314567585865619001664497857787521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (124850929121771314567585865619001664497857787521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (124850929121771314567585865619001664497857787521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3981795063385370368192841820850410682250881 : Int) * 124850929121771314567585865619001664497857787521 = (3981795063385370368192841820850410682250881 : Int) * 124850929121771314567585865619001664497857787521 := rfl
  have hBridge19 : (q11EdgeS000G002082P00LogP1 * (q11EdgeS000G002082P00LogY ^ 2)) = q11EdgeS000G002082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P00LogY ^ 2) 1 q11EdgeS000G002082P00LogP1 q11EdgeS000G002082P00LogP2 q11EdgeS000G002082P00LogP1_exact hBridge19
theorem q11EdgeS000G002082P00LogP3_exact : (q11EdgeS000G002082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G002082P00LogP3 := by
  have hBridge1 : q11EdgeS000G002082P00LogP3 = N3.frac (7945447378570230417999770410022029696845220101677098756452534721) (44115140627316200062377845425931852474600168954322883502463926642821569) := rfl
  have hBridge2 : q11EdgeS000G002082P00LogP2 = N3.frac (3981795063385370368192841820850410682250881) (124850929121771314567585865619001664497857787521) := rfl
  have hBridge3 : q11EdgeS000G002082P00LogY = N3.frac (44670388129) (594426202017) := rfl
  have hInt4 : (594426202017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (594426202017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (353342509644355294868289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (44670388129 : Int) * (44670388129 : Int) * (353342509644355294868289 : Int) = (1995443575595504120641 : Int) * 594426202017 * 594426202017 := rfl
  have hBridge8 : (q11EdgeS000G002082P00LogY * q11EdgeS000G002082P00LogY) = N3.frac (1995443575595504120641) (353342509644355294868289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P00LogY ^ 2) = (q11EdgeS000G002082P00LogY * q11EdgeS000G002082P00LogY) := pow_two q11EdgeS000G002082P00LogY
  have hBridge10 : (q11EdgeS000G002082P00LogY ^ 2) = N3.frac (1995443575595504120641) (353342509644355294868289) := hBridge9.trans hBridge8
  have hInt11 : (124850929121771314567585865619001664497857787521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (353342509644355294868289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (44115140627316200062377845425931852474600168954322883502463926642821569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3981795063385370368192841820850410682250881 : Int) * (1995443575595504120641 : Int) * (44115140627316200062377845425931852474600168954322883502463926642821569 : Int) = (7945447378570230417999770410022029696845220101677098756452534721 : Int) * 124850929121771314567585865619001664497857787521 * 353342509644355294868289 := rfl
  have hBridge15 : (q11EdgeS000G002082P00LogP2 * (q11EdgeS000G002082P00LogY ^ 2)) = N3.frac (7945447378570230417999770410022029696845220101677098756452534721) (44115140627316200062377845425931852474600168954322883502463926642821569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (44115140627316200062377845425931852474600168954322883502463926642821569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (44115140627316200062377845425931852474600168954322883502463926642821569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7945447378570230417999770410022029696845220101677098756452534721 : Int) * 44115140627316200062377845425931852474600168954322883502463926642821569 = (7945447378570230417999770410022029696845220101677098756452534721 : Int) * 44115140627316200062377845425931852474600168954322883502463926642821569 := rfl
  have hBridge19 : (q11EdgeS000G002082P00LogP2 * (q11EdgeS000G002082P00LogY ^ 2)) = q11EdgeS000G002082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P00LogY ^ 2) 2 q11EdgeS000G002082P00LogP2 q11EdgeS000G002082P00LogP3 q11EdgeS000G002082P00LogP2_exact hBridge19
theorem q11EdgeS000G002082P00LogP4_exact : (q11EdgeS000G002082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G002082P00LogP4 := by
  have hBridge1 : q11EdgeS000G002082P00LogP4 = N3.frac (15854691926800105628142009909085277903189053029410214046737017505773248888684625276161) (15587754502569564513456910271120985380867953522416915705205811793304475399577246483305183325441) := rfl
  have hBridge2 : q11EdgeS000G002082P00LogP3 = N3.frac (7945447378570230417999770410022029696845220101677098756452534721) (44115140627316200062377845425931852474600168954322883502463926642821569) := rfl
  have hBridge3 : q11EdgeS000G002082P00LogY = N3.frac (44670388129) (594426202017) := rfl
  have hInt4 : (594426202017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (594426202017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (353342509644355294868289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (44670388129 : Int) * (44670388129 : Int) * (353342509644355294868289 : Int) = (1995443575595504120641 : Int) * 594426202017 * 594426202017 := rfl
  have hBridge8 : (q11EdgeS000G002082P00LogY * q11EdgeS000G002082P00LogY) = N3.frac (1995443575595504120641) (353342509644355294868289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P00LogY ^ 2) = (q11EdgeS000G002082P00LogY * q11EdgeS000G002082P00LogY) := pow_two q11EdgeS000G002082P00LogY
  have hBridge10 : (q11EdgeS000G002082P00LogY ^ 2) = N3.frac (1995443575595504120641) (353342509644355294868289) := hBridge9.trans hBridge8
  have hInt11 : (44115140627316200062377845425931852474600168954322883502463926642821569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (353342509644355294868289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15587754502569564513456910271120985380867953522416915705205811793304475399577246483305183325441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7945447378570230417999770410022029696845220101677098756452534721 : Int) * (1995443575595504120641 : Int) * (15587754502569564513456910271120985380867953522416915705205811793304475399577246483305183325441 : Int) = (15854691926800105628142009909085277903189053029410214046737017505773248888684625276161 : Int) * 44115140627316200062377845425931852474600168954322883502463926642821569 * 353342509644355294868289 := rfl
  have hBridge15 : (q11EdgeS000G002082P00LogP3 * (q11EdgeS000G002082P00LogY ^ 2)) = N3.frac (15854691926800105628142009909085277903189053029410214046737017505773248888684625276161) (15587754502569564513456910271120985380867953522416915705205811793304475399577246483305183325441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15587754502569564513456910271120985380867953522416915705205811793304475399577246483305183325441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15587754502569564513456910271120985380867953522416915705205811793304475399577246483305183325441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15854691926800105628142009909085277903189053029410214046737017505773248888684625276161 : Int) * 15587754502569564513456910271120985380867953522416915705205811793304475399577246483305183325441 = (15854691926800105628142009909085277903189053029410214046737017505773248888684625276161 : Int) * 15587754502569564513456910271120985380867953522416915705205811793304475399577246483305183325441 := rfl
  have hBridge19 : (q11EdgeS000G002082P00LogP3 * (q11EdgeS000G002082P00LogY ^ 2)) = q11EdgeS000G002082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P00LogY ^ 2) 3 q11EdgeS000G002082P00LogP3 q11EdgeS000G002082P00LogP4 q11EdgeS000G002082P00LogP3_exact hBridge19
theorem q11EdgeS000G002082P00LogP5_exact : (q11EdgeS000G002082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G002082P00LogP5 := by
  have hBridge1 : q11EdgeS000G002082P00LogP5 = N3.frac (31637143148379175458900371703743174472588204652288603012792577923323468586960147428795836385831858085339201) (5507816295658029021059940205387878192932972702366422181802667706254962247956223405529393862600391736600007559117840449) := rfl
  have hBridge2 : q11EdgeS000G002082P00LogP4 = N3.frac (15854691926800105628142009909085277903189053029410214046737017505773248888684625276161) (15587754502569564513456910271120985380867953522416915705205811793304475399577246483305183325441) := rfl
  have hBridge3 : q11EdgeS000G002082P00LogY = N3.frac (44670388129) (594426202017) := rfl
  have hInt4 : (594426202017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (594426202017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (353342509644355294868289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (44670388129 : Int) * (44670388129 : Int) * (353342509644355294868289 : Int) = (1995443575595504120641 : Int) * 594426202017 * 594426202017 := rfl
  have hBridge8 : (q11EdgeS000G002082P00LogY * q11EdgeS000G002082P00LogY) = N3.frac (1995443575595504120641) (353342509644355294868289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P00LogY ^ 2) = (q11EdgeS000G002082P00LogY * q11EdgeS000G002082P00LogY) := pow_two q11EdgeS000G002082P00LogY
  have hBridge10 : (q11EdgeS000G002082P00LogY ^ 2) = N3.frac (1995443575595504120641) (353342509644355294868289) := hBridge9.trans hBridge8
  have hInt11 : (15587754502569564513456910271120985380867953522416915705205811793304475399577246483305183325441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (353342509644355294868289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5507816295658029021059940205387878192932972702366422181802667706254962247956223405529393862600391736600007559117840449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15854691926800105628142009909085277903189053029410214046737017505773248888684625276161 : Int) * (1995443575595504120641 : Int) * (5507816295658029021059940205387878192932972702366422181802667706254962247956223405529393862600391736600007559117840449 : Int) = (31637143148379175458900371703743174472588204652288603012792577923323468586960147428795836385831858085339201 : Int) * 15587754502569564513456910271120985380867953522416915705205811793304475399577246483305183325441 * 353342509644355294868289 := rfl
  have hBridge15 : (q11EdgeS000G002082P00LogP4 * (q11EdgeS000G002082P00LogY ^ 2)) = N3.frac (31637143148379175458900371703743174472588204652288603012792577923323468586960147428795836385831858085339201) (5507816295658029021059940205387878192932972702366422181802667706254962247956223405529393862600391736600007559117840449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5507816295658029021059940205387878192932972702366422181802667706254962247956223405529393862600391736600007559117840449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5507816295658029021059940205387878192932972702366422181802667706254962247956223405529393862600391736600007559117840449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31637143148379175458900371703743174472588204652288603012792577923323468586960147428795836385831858085339201 : Int) * 5507816295658029021059940205387878192932972702366422181802667706254962247956223405529393862600391736600007559117840449 = (31637143148379175458900371703743174472588204652288603012792577923323468586960147428795836385831858085339201 : Int) * 5507816295658029021059940205387878192932972702366422181802667706254962247956223405529393862600391736600007559117840449 := rfl
  have hBridge19 : (q11EdgeS000G002082P00LogP4 * (q11EdgeS000G002082P00LogY ^ 2)) = q11EdgeS000G002082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P00LogY ^ 2) 4 q11EdgeS000G002082P00LogP4 q11EdgeS000G002082P00LogP5 q11EdgeS000G002082P00LogP4_exact hBridge19
theorem q11EdgeS000G002082P00LogP6_exact : (q11EdgeS000G002082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G002082P00LogP6 := by
  have hBridge1 : q11EdgeS000G002082P00LogP6 = N3.frac (63130134045628546443429402347435234439695764676598879698372662130062045428524167052919111136756183955168822571476601825710547841) (1946145632567884373565229628427952522209563701522211567262277145670021104056610478511428647575658753134496689873163542649628967659357571621761) := rfl
  have hBridge2 : q11EdgeS000G002082P00LogP5 = N3.frac (31637143148379175458900371703743174472588204652288603012792577923323468586960147428795836385831858085339201) (5507816295658029021059940205387878192932972702366422181802667706254962247956223405529393862600391736600007559117840449) := rfl
  have hBridge3 : q11EdgeS000G002082P00LogY = N3.frac (44670388129) (594426202017) := rfl
  have hInt4 : (594426202017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (594426202017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (353342509644355294868289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (44670388129 : Int) * (44670388129 : Int) * (353342509644355294868289 : Int) = (1995443575595504120641 : Int) * 594426202017 * 594426202017 := rfl
  have hBridge8 : (q11EdgeS000G002082P00LogY * q11EdgeS000G002082P00LogY) = N3.frac (1995443575595504120641) (353342509644355294868289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P00LogY ^ 2) = (q11EdgeS000G002082P00LogY * q11EdgeS000G002082P00LogY) := pow_two q11EdgeS000G002082P00LogY
  have hBridge10 : (q11EdgeS000G002082P00LogY ^ 2) = N3.frac (1995443575595504120641) (353342509644355294868289) := hBridge9.trans hBridge8
  have hInt11 : (5507816295658029021059940205387878192932972702366422181802667706254962247956223405529393862600391736600007559117840449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (353342509644355294868289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1946145632567884373565229628427952522209563701522211567262277145670021104056610478511428647575658753134496689873163542649628967659357571621761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31637143148379175458900371703743174472588204652288603012792577923323468586960147428795836385831858085339201 : Int) * (1995443575595504120641 : Int) * (1946145632567884373565229628427952522209563701522211567262277145670021104056610478511428647575658753134496689873163542649628967659357571621761 : Int) = (63130134045628546443429402347435234439695764676598879698372662130062045428524167052919111136756183955168822571476601825710547841 : Int) * 5507816295658029021059940205387878192932972702366422181802667706254962247956223405529393862600391736600007559117840449 * 353342509644355294868289 := rfl
  have hBridge15 : (q11EdgeS000G002082P00LogP5 * (q11EdgeS000G002082P00LogY ^ 2)) = N3.frac (63130134045628546443429402347435234439695764676598879698372662130062045428524167052919111136756183955168822571476601825710547841) (1946145632567884373565229628427952522209563701522211567262277145670021104056610478511428647575658753134496689873163542649628967659357571621761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1946145632567884373565229628427952522209563701522211567262277145670021104056610478511428647575658753134496689873163542649628967659357571621761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1946145632567884373565229628427952522209563701522211567262277145670021104056610478511428647575658753134496689873163542649628967659357571621761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63130134045628546443429402347435234439695764676598879698372662130062045428524167052919111136756183955168822571476601825710547841 : Int) * 1946145632567884373565229628427952522209563701522211567262277145670021104056610478511428647575658753134496689873163542649628967659357571621761 = (63130134045628546443429402347435234439695764676598879698372662130062045428524167052919111136756183955168822571476601825710547841 : Int) * 1946145632567884373565229628427952522209563701522211567262277145670021104056610478511428647575658753134496689873163542649628967659357571621761 := rfl
  have hBridge19 : (q11EdgeS000G002082P00LogP5 * (q11EdgeS000G002082P00LogY ^ 2)) = q11EdgeS000G002082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P00LogY ^ 2) 5 q11EdgeS000G002082P00LogP5 q11EdgeS000G002082P00LogP6 q11EdgeS000G002082P00LogP5_exact hBridge19
def q11EdgeS000G002082P00LogPositive : QI := ⟨((844906382893 : Rat) / 549755813888), ((1689812765787 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G002082P00LogPositive_exact : logPos q11EdgeS000G002082P00LogArgument q11EdgeS000G002082P00LogK = q11EdgeS000G002082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G002082P00LogArgument q11EdgeS000G002082P00LogK q11EdgeS000G002082P00LogDown q11EdgeS000G002082P00LogUp q11EdgeS000G002082P00LogY q11EdgeS000G002082P00LogH0 q11EdgeS000G002082P00LogP6 q11EdgeS000G002082P00LogPositive
    q11EdgeS000G002082P00LogDown_exact q11EdgeS000G002082P00LogUp_exact q11EdgeS000G002082P00LogY_exact q11EdgeS000G002082P00LogH0_exact q11EdgeS000G002082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082P00LogDown = N3.frac (319548295073) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G002082P00LogUp = N3.frac (1278193180293) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G002082P00LogY = N3.frac (44670388129) (594426202017) := rfl
  have hBridge7 : q11EdgeS000G002082P00LogH0 = N3.frac (708171532146756481654325802186421673862873332468784836149527781416399107863081932771922297250237247265072012283052628996) (706836424609447057702692326358111034759731496803690846664675688969386821821048670376272212367050272863667636753456190955) := rfl
  have hBridge8 : q11EdgeS000G002082P00LogP6 = N3.frac (63130134045628546443429402347435234439695764676598879698372662130062045428524167052919111136756183955168822571476601825710547841) (1946145632567884373565229628427952522209563701522211567262277145670021104056610478511428647575658753134496689873163542649628967659357571621761) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (319548295073 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 319548295072 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G002082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (594426202017 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 594426202016 rfl
  have hInt15 : (0 : Int) * 594426202017 ≤ (44670388129 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44670388129 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G002082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (594426202017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (706836424609447057702692326358111034759731496803690846664675688969386821821048670376272212367050272863667636753456190955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (420162091327869167048646844712542203834605063775708525010710281749105389476416260759875229511879751251653471744354923787576158156235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (44670388129 : Int) * (708171532146756481654325802186421673862873332468784836149527781416399107863081932771922297250237247265072012283052628996 : Int) * (420162091327869167048646844712542203834605063775708525010710281749105389476416260759875229511879751251653471744354923787576158156235 : Int) = (31634297202904212623945201595486732985112406484544276407789075875938821513813205727049253851597407272663310533819016346185159588484 : Int) * 594426202017 * 706836424609447057702692326358111034759731496803690846664675688969386821821048670376272212367050272863667636753456190955 := rfl
  have hBridge21 : (q11EdgeS000G002082P00LogY * q11EdgeS000G002082P00LogH0) = N3.frac (31634297202904212623945201595486732985112406484544276407789075875938821513813205727049253851597407272663310533819016346185159588484) (420162091327869167048646844712542203834605063775708525010710281749105389476416260759875229511879751251653471744354923787576158156235) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (420162091327869167048646844712542203834605063775708525010710281749105389476416260759875229511879751251653471744354923787576158156235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (420162091327869167048646844712542203834605063775708525010710281749105389476416260759875229511879751251653471744354923787576158156235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (31634297202904212623945201595486732985112406484544276407789075875938821513813205727049253851597407272663310533819016346185159588484 : Int) * (420162091327869167048646844712542203834605063775708525010710281749105389476416260759875229511879751251653471744354923787576158156235 : Int) = (63268594405808425247890403190973465970224812969088552815578151751877643027626411454098507703194814545326621067638032692370319176968 : Int) * 1 * 420162091327869167048646844712542203834605063775708525010710281749105389476416260759875229511879751251653471744354923787576158156235 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G002082P00LogY * q11EdgeS000G002082P00LogH0)) = N3.frac (63268594405808425247890403190973465970224812969088552815578151751877643027626411454098507703194814545326621067638032692370319176968) (420162091327869167048646844712542203834605063775708525010710281749105389476416260759875229511879751251653471744354923787576158156235) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (594426202017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1946145632567884373565229628427952522209563701522211567262277145670021104056610478511428647575658753134496689873163542649628967659357571621761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1156839956939299491107182681634907952096626792050472423494060538215490101620608118503913522707089627282580661346162910109927744179976443509275450499291937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (44670388129 : Int) * (63130134045628546443429402347435234439695764676598879698372662130062045428524167052919111136756183955168822571476601825710547841 : Int) * (1156839956939299491107182681634907952096626792050472423494060538215490101620608118503913522707089627282580661346162910109927744179976443509275450499291937 : Int) = (2820047590454024165390093944670435630111317652781120119772885267032851448143804669910330776920585135318313639987795648196480183266692979489 : Int) * 594426202017 * 1946145632567884373565229628427952522209563701522211567262277145670021104056610478511428647575658753134496689873163542649628967659357571621761 := rfl
  have hBridge31 : (q11EdgeS000G002082P00LogY * q11EdgeS000G002082P00LogP6) = N3.frac (2820047590454024165390093944670435630111317652781120119772885267032851448143804669910330776920585135318313639987795648196480183266692979489) (1156839956939299491107182681634907952096626792050472423494060538215490101620608118503913522707089627282580661346162910109927744179976443509275450499291937) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (594426202017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (594426202017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (353342509644355294868289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (44670388129 : Int) * (44670388129 : Int) * (353342509644355294868289 : Int) = (1995443575595504120641 : Int) * 594426202017 * 594426202017 := rfl
  have hBridge36 : (q11EdgeS000G002082P00LogY * q11EdgeS000G002082P00LogY) = N3.frac (1995443575595504120641) (353342509644355294868289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G002082P00LogY ^ 2) = (q11EdgeS000G002082P00LogY * q11EdgeS000G002082P00LogY) := pow_two q11EdgeS000G002082P00LogY
  have hBridge38 : (q11EdgeS000G002082P00LogY ^ 2) = N3.frac (1995443575595504120641) (353342509644355294868289) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (353342509644355294868289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (353342509644355294868289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 353342509644355294868289 - (1995443575595504120641 : Int) * 1) * (353342509644355294868289 : Int) = (351347066068759790747648 : Int) * 1 * 353342509644355294868289 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G002082P00LogY ^ 2)) = N3.frac (351347066068759790747648) (353342509644355294868289) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1156839956939299491107182681634907952096626792050472423494060538215490101620608118503913522707089627282580661346162910109927744179976443509275450499291937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (353342509644355294868289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1150306893984632207954839484343490290005035066626899726216024478477729668169685475922816862509923286850255517466286805213980390968065050599531781432541184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (351347066068759790747648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (2820047590454024165390093944670435630111317652781120119772885267032851448143804669910330776920585135318313639987795648196480183266692979489 : Int) * 353342509644355294868289 * (1150306893984632207954839484343490290005035066626899726216024478477729668169685475922816862509923286850255517466286805213980390968065050599531781432541184 : Int) = (2820047590454024165390093944670435630111317652781120119772885267032851448143804669910330776920585135318313639987795648196480183266692979489 : Int) * 1156839956939299491107182681634907952096626792050472423494060538215490101620608118503913522707089627282580661346162910109927744179976443509275450499291937 * (351347066068759790747648 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G002082P00LogY * q11EdgeS000G002082P00LogP6) / ((1 : Rat) - (q11EdgeS000G002082P00LogY ^ 2))) = N3.frac (2820047590454024165390093944670435630111317652781120119772885267032851448143804669910330776920585135318313639987795648196480183266692979489) (1150306893984632207954839484343490290005035066626899726216024478477729668169685475922816862509923286850255517466286805213980390968065050599531781432541184) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1150306893984632207954839484343490290005035066626899726216024478477729668169685475922816862509923286850255517466286805213980390968065050599531781432541184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (575153446992316103977419742171745145002517533313449863108012239238864834084842737961408431254961643425127758733143402606990195484032525299765890716270592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (2820047590454024165390093944670435630111317652781120119772885267032851448143804669910330776920585135318313639987795648196480183266692979489 : Int) * (575153446992316103977419742171745145002517533313449863108012239238864834084842737961408431254961643425127758733143402606990195484032525299765890716270592 : Int) = (2820047590454024165390093944670435630111317652781120119772885267032851448143804669910330776920585135318313639987795648196480183266692979489 : Int) * 1 * 1150306893984632207954839484343490290005035066626899726216024478477729668169685475922816862509923286850255517466286805213980390968065050599531781432541184 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G002082P00LogY * q11EdgeS000G002082P00LogP6) / ((1 : Rat) - (q11EdgeS000G002082P00LogY ^ 2)))) = N3.frac (2820047590454024165390093944670435630111317652781120119772885267032851448143804669910330776920585135318313639987795648196480183266692979489) (575153446992316103977419742171745145002517533313449863108012239238864834084842737961408431254961643425127758733143402606990195484032525299765890716270592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS000G002082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G002082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G002082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G002082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1278193180293 : Int) * 274877906944 - (319548295073 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS000G002082P00LogUp - q11EdgeS000G002082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1278193180292 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (319548295073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1278193180292 : Int) = (1 : Int) * 1099511627776 * (319548295073 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G002082P00LogUp - q11EdgeS000G002082P00LogDown) / q11EdgeS000G002082P00LogDown) = N3.frac (1) (1278193180292) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (420162091327869167048646844712542203834605063775708525010710281749105389476416260759875229511879751251653471744354923787576158156235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (575153446992316103977419742171745145002517533313449863108012239238864834084842737961408431254961643425127758733143402606990195484032525299765890716270592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (31633439584577385718758085819445982975138464332239742470940673158137565874666350587877463719022890388382026730322887143384460751621788891487123989394882560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((63268594405808425247890403190973465970224812969088552815578151751877643027626411454098507703194814545326621067638032692370319176968 : Int) * 575153446992316103977419742171745145002517533313449863108012239238864834084842737961408431254961643425127758733143402606990195484032525299765890716270592 - (2820047590454024165390093944670435630111317652781120119772885267032851448143804669910330776920585135318313639987795648196480183266692979489 : Int) * 420162091327869167048646844712542203834605063775708525010710281749105389476416260759875229511879751251653471744354923787576158156235) * (31633439584577385718758085819445982975138464332239742470940673158137565874666350587877463719022890388382026730322887143384460751621788891487123989394882560 : Int) = (4763407504023088943347057033234131660258206192689860878426926122987944772866136646692211375211469835393026051027316990110039972717034734543043955187936233 : Int) * 420162091327869167048646844712542203834605063775708525010710281749105389476416260759875229511879751251653471744354923787576158156235 * 575153446992316103977419742171745145002517533313449863108012239238864834084842737961408431254961643425127758733143402606990195484032525299765890716270592 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G002082P00LogY * q11EdgeS000G002082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G002082P00LogY * q11EdgeS000G002082P00LogP6) / ((1 : Rat) - (q11EdgeS000G002082P00LogY ^ 2))))) = N3.frac (4763407504023088943347057033234131660258206192689860878426926122987944772866136646692211375211469835393026051027316990110039972717034734543043955187936233) (31633439584577385718758085819445982975138464332239742470940673158137565874666350587877463719022890388382026730322887143384460751621788891487123989394882560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G002082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (31633439584577385718758085819445982975138464332239742470940673158137565874666350587877463719022890388382026730322887143384460751621788891487123989394882560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3016799887140024730563934881157491967691275056098913428396289172948605143992075976169344303037919081533625290901459421480604243433169259213173293056000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((4763407504023088943347057033234131660258206192689860878426926122987944772866136646692211375211469835393026051027316990110039972717034734543043955187936233 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 31633439584577385718758085819445982975138464332239742470940673158137565874666350587877463719022890388382026730322887143384460751621788891487123989394882560) * (3016799887140024730563934881157491967691275056098913428396289172948605143992075976169344303037919081533625290901459421480604243433169259213173293056000000000000000000000 : Int) = (4636446611685700796225190924078939704287464273509809998666081141447828595563104356644817690194322589355866150617568486683355039593701149772205914031256093770664547282329 : Int) * 31633439584577385718758085819445982975138464332239742470940673158137565874666350587877463719022890388382026730322887143384460751621788891487123989394882560 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G002082P00LogY * q11EdgeS000G002082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G002082P00LogY * q11EdgeS000G002082P00LogP6) / ((1 : Rat) - (q11EdgeS000G002082P00LogY ^ 2))))) + ((q11EdgeS000G002082P00LogK : Rat) * L2.lo)) = N3.frac (4636446611685700796225190924078939704287464273509809998666081141447828595563104356644817690194322589355866150617568486683355039593701149772205914031256093770664547282329) (3016799887140024730563934881157491967691275056098913428396289172948605143992075976169344303037919081533625290901459421480604243433169259213173293056000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (420162091327869167048646844712542203834605063775708525010710281749105389476416260759875229511879751251653471744354923787576158156235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (575153446992316103977419742171745145002517533313449863108012239238864834084842737961408431254961643425127758733143402606990195484032525299765890716270592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (31633439584577385718758085819445982975138464332239742470940673158137565874666350587877463719022890388382026730322887143384460751621788891487123989394882560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((63268594405808425247890403190973465970224812969088552815578151751877643027626411454098507703194814545326621067638032692370319176968 : Int) * 575153446992316103977419742171745145002517533313449863108012239238864834084842737961408431254961643425127758733143402606990195484032525299765890716270592 + (2820047590454024165390093944670435630111317652781120119772885267032851448143804669910330776920585135318313639987795648196480183266692979489 : Int) * 420162091327869167048646844712542203834605063775708525010710281749105389476416260759875229511879751251653471744354923787576158156235) * (31633439584577385718758085819445982975138464332239742470940673158137565874666350587877463719022890388382026730322887143384460751621788891487123989394882560 : Int) = (4763407504023399148582006975892324570592119940609173123368732046201119790245510260351507193725159971778487315392202004610438630238336347363203291415680023 : Int) * 420162091327869167048646844712542203834605063775708525010710281749105389476416260759875229511879751251653471744354923787576158156235 * 575153446992316103977419742171745145002517533313449863108012239238864834084842737961408431254961643425127758733143402606990195484032525299765890716270592 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G002082P00LogY * q11EdgeS000G002082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G002082P00LogY * q11EdgeS000G002082P00LogP6) / ((1 : Rat) - (q11EdgeS000G002082P00LogY ^ 2))))) = N3.frac (4763407504023399148582006975892324570592119940609173123368732046201119790245510260351507193725159971778487315392202004610438630238336347363203291415680023) (31633439584577385718758085819445982975138464332239742470940673158137565874666350587877463719022890388382026730322887143384460751621788891487123989394882560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (31633439584577385718758085819445982975138464332239742470940673158137565874666350587877463719022890388382026730322887143384460751621788891487123989394882560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1278193180292 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4519062797796769388394012259920854710734066333177106067277239022591080839238050083982494817003270055483146675760412449054922964517398413069589141342126080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((4763407504023399148582006975892324570592119940609173123368732046201119790245510260351507193725159971778487315392202004610438630238336347363203291415680023 : Int) * 1278193180292 + (1 : Int) * 31633439584577385718758085819445982975138464332239742470940673158137565874666350587877463719022890388382026730322887143384460751621788891487123989394882560) * (4519062797796769388394012259920854710734066333177106067277239022591080839238050083982494817003270055483146675760412449054922964517398413069589141342126080 : Int) = (680486786292592529682370949116060797997915503587085586522702447209105730772725178401350432546689019092849732550122833430030395935013036497548916863772529 : Int) * 31633439584577385718758085819445982975138464332239742470940673158137565874666350587877463719022890388382026730322887143384460751621788891487123989394882560 * 1278193180292 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G002082P00LogY * q11EdgeS000G002082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G002082P00LogY * q11EdgeS000G002082P00LogP6) / ((1 : Rat) - (q11EdgeS000G002082P00LogY ^ 2))))) + ((q11EdgeS000G002082P00LogUp - q11EdgeS000G002082P00LogDown) / q11EdgeS000G002082P00LogDown)) = N3.frac (680486786292592529682370949116060797997915503587085586522702447209105730772725178401350432546689019092849732550122833430030395935013036497548916863772529) (4519062797796769388394012259920854710734066333177106067277239022591080839238050083982494817003270055483146675760412449054922964517398413069589141342126080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G002082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (4519062797796769388394012259920854710734066333177106067277239022591080839238050083982494817003270055483146675760412449054922964517398413069589141342126080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (430971412448574961509133554451070281098753579442701918342327024706943591998867996595620614719702725933375041557351345925800606204738465601881899008000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((680486786292592529682370949116060797997915503587085586522702447209105730772725178401350432546689019092849732550122833430030395935013036497548916863772529 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 4519062797796769388394012259920854710734066333177106067277239022591080839238050083982494817003270055483146675760412449054922964517398413069589141342126080) * (430971412448574961509133554451070281098753579442701918342327024706943591998867996595620614719702725933375041557351345925800606204738465601881899008000000000000000000000 : Int) = (662349515955441512319279595427069411833545683243027489318781102396941294012023354764195582900683621461007854621904421664671132118480546998459588043677451891213249905313 : Int) * 4519062797796769388394012259920854710734066333177106067277239022591080839238050083982494817003270055483146675760412449054922964517398413069589141342126080 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G002082P00LogY * q11EdgeS000G002082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G002082P00LogY * q11EdgeS000G002082P00LogP6) / ((1 : Rat) - (q11EdgeS000G002082P00LogY ^ 2))))) + ((q11EdgeS000G002082P00LogUp - q11EdgeS000G002082P00LogDown) / q11EdgeS000G002082P00LogDown)) + ((q11EdgeS000G002082P00LogK : Rat) * L2.hi)) = N3.frac (662349515955441512319279595427069411833545683243027489318781102396941294012023354764195582900683621461007854621904421664671132118480546998459588043677451891213249905313) (430971412448574961509133554451070281098753579442701918342327024706943591998867996595620614719702725933375041557351345925800606204738465601881899008000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (3016799887140024730563934881157491967691275056098913428396289172948605143992075976169344303037919081533625290901459421480604243433169259213173293056000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1689812765786 : Int) * 3016799887140024730563934881157491967691275056098913428396289172948605143992075976169344303037919081533625290901459421480604243433169259213173293056000000000000000000000 ≤ (4636446611685700796225190924078939704287464273509809998666081141447828595563104356644817690194322589355866150617568486683355039593701149772205914031256093770664547282329 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 86822346176700158475908801793074070839260310114386712869169288152155943735218197711538775915411222347948260389323318311506900035771634091437621686670019647675830370304 rfl
  have hInt114 : (4636446611685700796225190924078939704287464273509809998666081141447828595563104356644817690194322589355866150617568486683355039593701149772205914031256093770664547282329 : Int) * 1099511627776 < ((1689812765786 : Int)+1) * 3016799887140024730563934881157491967691275056098913428396289172948605143992075976169344303037919081533625290901459421480604243433169259213173293056000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2929977540963324572088026079364417896852014745984526715527119884796449200256857778457805527122507859185677030512136103169097343397397625121735671369329980352324169629695 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G002082P00LogY * q11EdgeS000G002082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G002082P00LogY * q11EdgeS000G002082P00LogP6) / ((1 : Rat) - (q11EdgeS000G002082P00LogY ^ 2))))) + ((q11EdgeS000G002082P00LogK : Rat) * L2.lo))) = N3.frac (1689812765786) 1099511627776 := root129_rdn_cert (1689812765786 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (430971412448574961509133554451070281098753579442701918342327024706943591998867996595620614719702725933375041557351345925800606204738465601881899008000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1689812765787 : Int)-1) * 430971412448574961509133554451070281098753579442701918342327024706943591998867996595620614719702725933375041557351345925800606204738465601881899008000000000000000000000 < (662349515955441512319279595427069411833545683243027489318781102396941294012023354764195582900683621461007854621904421664671132118480546998459588043677451891213249905313 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 387774892836800848259712187087465868859640236391909293355950148374931003742506823701433918575326209201129090187671000122762384569297685219772773727810074929774500773887 rfl
  have hInt118 : (662349515955441512319279595427069411833545683243027489318781102396941294012023354764195582900683621461007854621904421664671132118480546998459588043677451891213249905313 : Int) * 1099511627776 ≤ (1689812765787 : Int) * 430971412448574961509133554451070281098753579442701918342327024706943591998867996595620614719702725933375041557351345925800606204738465601881899008000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43196519611774113249421367363604412239113343050792624986376876332012588256361172894186696144376516732245951369680345803038221635440780382109125280189925070225499226112 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G002082P00LogY * q11EdgeS000G002082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G002082P00LogY * q11EdgeS000G002082P00LogP6) / ((1 : Rat) - (q11EdgeS000G002082P00LogY ^ 2))))) + ((q11EdgeS000G002082P00LogUp - q11EdgeS000G002082P00LogDown) / q11EdgeS000G002082P00LogDown)) + ((q11EdgeS000G002082P00LogK : Rat) * L2.hi))) = N3.frac (1689812765787) 1099511627776 := root129_rup_cert (1689812765787 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G002082P00LogPositive.lo = N3.frac (844906382893) (549755813888) := rfl
  have hBridge121 : q11EdgeS000G002082P00LogPositive.hi = N3.frac (1689812765787) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1689812765786 : Int) * 549755813888 = (844906382893 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G002082P00LogY * q11EdgeS000G002082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G002082P00LogY * q11EdgeS000G002082P00LogP6) / ((1 : Rat) - (q11EdgeS000G002082P00LogY ^ 2))))) + ((q11EdgeS000G002082P00LogK : Rat) * L2.lo))) = q11EdgeS000G002082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1689812765787 : Int) * 1099511627776 = (1689812765787 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G002082P00LogY * q11EdgeS000G002082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G002082P00LogY * q11EdgeS000G002082P00LogP6) / ((1 : Rat) - (q11EdgeS000G002082P00LogY ^ 2))))) + ((q11EdgeS000G002082P00LogUp - q11EdgeS000G002082P00LogDown) / q11EdgeS000G002082P00LogDown)) + ((q11EdgeS000G002082P00LogK : Rat) * L2.hi))) = q11EdgeS000G002082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G002082P00LogValue : QI := ⟨((844906382893 : Rat) / 549755813888), ((1689812765787 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G002082P00LogValue_exact : logI q11EdgeS000G002082P00LogArgument = q11EdgeS000G002082P00LogValue := by
  refine q11LogI082_exact q11EdgeS000G002082P00LogArgument q11EdgeS000G002082P00LogK q11EdgeS000G002082P00LogPositive q11EdgeS000G002082P00LogValue q11EdgeS000G002082P00LogK_exact q11EdgeS000G002082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082P00LogArgument = N3.frac (7265740461158648201918760794397176156318641) (1562511489776998830916296564343866025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1562511489776998830916296564343866025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1562511489776998830916296564343866024999999 rfl
  have hInt7 : (0 : Int) * 1562511489776998830916296564343866025000000 < (7265740461158648201918760794397176156318641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7265740461158648201918760794397176156318640 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G002082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G002082P00LogPositive.lo = N3.frac (844906382893) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G002082P00LogPositive.hi = N3.frac (1689812765787) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G002082P00LogValue.lo = N3.frac (844906382893) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G002082P00LogValue.hi = N3.frac (1689812765787) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (844906382893 : Int) * 549755813888 = (844906382893 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G002082P00LogPositive.lo = q11EdgeS000G002082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1689812765787 : Int) * 1099511627776 = (1689812765787 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G002082P00LogPositive.hi = q11EdgeS000G002082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G002082P00AtanMagnitude : Rat := ((2695498160719879287879 : Rat) / 5488780775000000000)
def q11EdgeS000G002082P00AtanReduced : Rat := ((5488780775000000000 : Rat) / 2695498160719879287879)
def q11EdgeS000G002082P00AtanRatio : Rat := ((5488780775000000000 : Rat) / 2695498160719879287879)
def q11EdgeS000G002082P00AtanDown : Rat := ((279863773 : Rat) / 137438953472)
def q11EdgeS000G002082P00AtanUp : Rat := ((2238910185 : Rat) / 1099511627776)
def q11EdgeS000G002082P00AtanIndex : Nat := 0
theorem q11EdgeS000G002082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G002082P00AtanArgument = q11EdgeS000G002082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS000G002082P00AtanArgument = N3.frac (2695498160719879287879) (5488780775000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5488780775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5488780774999999999 rfl
  have hInt5 : (0 : Int) * 5488780775000000000 ≤ (2695498160719879287879 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2695498160719879287879 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G002082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G002082P00AtanMagnitude = N3.frac (2695498160719879287879) (5488780775000000000) := rfl
  have hInt8 : (5488780775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5488780775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2695498160719879287879 : Int) * 5488780775000000000 = (2695498160719879287879 : Int) * 5488780775000000000 := rfl
  have hBridge11 : q11EdgeS000G002082P00AtanArgument = q11EdgeS000G002082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G002082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS000G002082P00AtanMagnitude = q11EdgeS000G002082P00AtanReduced := by
  have hBridge1 : q11EdgeS000G002082P00AtanMagnitude = N3.frac (2695498160719879287879) (5488780775000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5488780775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5488780774999999999 rfl
  have hInt5 : (1 : Int) * 5488780775000000000 < (2695498160719879287879 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2690009379944879287878 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G002082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (5488780775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2695498160719879287879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2695498160719879287879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 5488780775000000000 * (2695498160719879287879 : Int) = (5488780775000000000 : Int) * 1 * (2695498160719879287879 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G002082P00AtanMagnitude) = N3.frac (5488780775000000000) (2695498160719879287879) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G002082P00AtanReduced = N3.frac (5488780775000000000) (2695498160719879287879) := rfl
  have hInt14 : (2695498160719879287879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2695498160719879287879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5488780775000000000 : Int) * 2695498160719879287879 = (5488780775000000000 : Int) * 2695498160719879287879 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G002082P00AtanMagnitude) = q11EdgeS000G002082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G002082P00AtanIndex_exact : atIdx q11EdgeS000G002082P00AtanReduced = q11EdgeS000G002082P00AtanIndex := by
  have hBridge1 : q11EdgeS000G002082P00AtanReduced = N3.frac (5488780775000000000) (2695498160719879287879) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2695498160719879287879 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2695498160719879287878 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (5488780775000000000 : Int) * 8 < (1 : Int) * 2695498160719879287879 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2651587914519879287878 rfl
  have hBridge13 : q11EdgeS000G002082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G002082P00AtanIndex]
theorem q11EdgeS000G002082P00AtanRatio_exact : (q11EdgeS000G002082P00AtanReduced - (q11EdgeS000G002082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS000G002082P00AtanReduced * ((q11EdgeS000G002082P00AtanIndex : Rat) / 4)) = q11EdgeS000G002082P00AtanRatio := by
  have hBridge1 : q11EdgeS000G002082P00AtanReduced = N3.frac (5488780775000000000) (2695498160719879287879) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G002082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G002082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G002082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G002082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2695498160719879287879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2695498160719879287879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((5488780775000000000 : Int) * 1 - (0 : Int) * 2695498160719879287879) * (2695498160719879287879 : Int) = (5488780775000000000 : Int) * 2695498160719879287879 * 1 := rfl
  have hBridge16 : (q11EdgeS000G002082P00AtanReduced - ((q11EdgeS000G002082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (5488780775000000000) (2695498160719879287879) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2695498160719879287879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5488780775000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2695498160719879287879 * 1 := rfl
  have hBridge22 : (q11EdgeS000G002082P00AtanReduced * ((q11EdgeS000G002082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G002082P00AtanReduced * ((q11EdgeS000G002082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2695498160719879287879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2695498160719879287879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5488780775000000000 : Int) * 1 * (2695498160719879287879 : Int) = (5488780775000000000 : Int) * 2695498160719879287879 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G002082P00AtanReduced - ((q11EdgeS000G002082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G002082P00AtanReduced * ((q11EdgeS000G002082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (5488780775000000000) (2695498160719879287879) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G002082P00AtanRatio = N3.frac (5488780775000000000) (2695498160719879287879) := rfl
  have hInt35 : (2695498160719879287879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2695498160719879287879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (5488780775000000000 : Int) * 2695498160719879287879 = (5488780775000000000 : Int) * 2695498160719879287879 := rfl
  have hBridge38 : ((q11EdgeS000G002082P00AtanReduced - ((q11EdgeS000G002082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G002082P00AtanReduced * ((q11EdgeS000G002082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G002082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G002082P00AtanDown_exact : rdn q11EdgeS000G002082P00AtanRatio = q11EdgeS000G002082P00AtanDown := by
  have hBridge1 : q11EdgeS000G002082P00AtanRatio = N3.frac (5488780775000000000) (2695498160719879287879) := rfl
  have hInt2 : 0 < (2695498160719879287879 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (2238910184 : Int) * 2695498160719879287879 ≤ (5488780775000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1436858297517039140264 rfl
  have hInt4 : (5488780775000000000 : Int) * 1099511627776 < ((2238910184 : Int)+1) * 2695498160719879287879 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1258639863202840147614 rfl
  have hBridge5 : (rdn q11EdgeS000G002082P00AtanRatio) = N3.frac (2238910184) 1099511627776 := root129_rdn_cert (2238910184 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G002082P00AtanDown = N3.frac (279863773) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2238910184 : Int) * 137438953472 = (279863773 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G002082P00AtanRatio) = q11EdgeS000G002082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G002082P00AtanUp_exact : rup q11EdgeS000G002082P00AtanRatio = q11EdgeS000G002082P00AtanUp := by
  have hBridge1 : q11EdgeS000G002082P00AtanRatio = N3.frac (5488780775000000000) (2695498160719879287879) := rfl
  have hInt2 : 0 < (2695498160719879287879 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((2238910185 : Int)-1) * 2695498160719879287879 < (5488780775000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1436858297517039140263 rfl
  have hInt4 : (5488780775000000000 : Int) * 1099511627776 ≤ (2238910185 : Int) * 2695498160719879287879 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1258639863202840147615 rfl
  have hBridge5 : (rup q11EdgeS000G002082P00AtanRatio) = N3.frac (2238910185) 1099511627776 := root129_rup_cert (2238910185 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G002082P00AtanUp = N3.frac (2238910185) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2238910185 : Int) * 1099511627776 = (2238910185 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G002082P00AtanRatio) = q11EdgeS000G002082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G002082P00AtanH0 : Rat := ((1190427619019075692527600790655604316965045693246058350966192071604690755652351703152855456581943118500556966017931 : Rat) / (495 * 2 ^ 370))
def q11EdgeS000G002082P00AtanH1 : Rat := ((21006881243914521032131490375398987489767772639403935057134517281041508656060588728256507981 : Rat) / (495 * 2 ^ 296))
def q11EdgeS000G002082P00AtanH2 : Rat := ((667256703777435094949036928136342553717023562153497309552939858198171 : Rat) / (495 * 2 ^ 222))
def q11EdgeS000G002082P00AtanH3 : Rat := ((35324266473862827511519249597370613293477062255 : Rat) / (693 * 2 ^ 148))
def q11EdgeS000G002082P00AtanH4 : Rat := ((207783420332681449242863 : Rat) / (99 * 2 ^ 74))
def q11EdgeS000G002082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G002082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G002082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G002082P00AtanP1 : Rat := ((78323731437795529 : Rat) / (1 * 2 ^ 74))
def q11EdgeS000G002082P00AtanP2 : Rat := ((6134606906339919684462323212389841 : Rat) / (1 * 2 ^ 148))
def q11EdgeS000G002082P00AtanP3 : Rat := ((480485303808613539695570474998973644953960794820889 : Rat) / (1 * 2 ^ 222))
def q11EdgeS000G002082P00AtanP4 : Rat := ((37633401895313440123691363142946612102420474027774950030730560005281 : Rat) / (1 * 2 ^ 296))
def q11EdgeS000G002082P00AtanP5 : Rat := ((2947588463139155135760959193592750753568740320780905322165877056985239397389238188649 : Rat) / (1 * 2 ^ 370))
def q11EdgeS000G002082P00AtanP6 : Rat := ((230866127176055652914913271454471481278917033617472644989694630606909133443532821354334281125590750321 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS000G002082P00AtanH6_exact : hsum (-q11EdgeS000G002082P00AtanDown ^ 2) 6 0 = q11EdgeS000G002082P00AtanH6 := by
  have hBridge1 : q11EdgeS000G002082P00AtanDown = N3.frac (279863773) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (279863773 : Int) * (279863773 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (78323731437795529 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G002082P00AtanDown * q11EdgeS000G002082P00AtanDown) = N3.frac (78323731437795529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P00AtanDown ^ 2) = (q11EdgeS000G002082P00AtanDown * q11EdgeS000G002082P00AtanDown) := pow_two q11EdgeS000G002082P00AtanDown
  have hBridge8 : (q11EdgeS000G002082P00AtanDown ^ 2) = N3.frac (78323731437795529) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082P00AtanDown ^ 2)) = N3.frac (-78323731437795529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (78323731437795529) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G002082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G002082P00AtanH5_exact : hsum (-q11EdgeS000G002082P00AtanDown ^ 2) 5 1 = q11EdgeS000G002082P00AtanH5 := by
  have hBridge1 : q11EdgeS000G002082P00AtanDown = N3.frac (279863773) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (279863773 : Int) * (279863773 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (78323731437795529 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G002082P00AtanDown * q11EdgeS000G002082P00AtanDown) = N3.frac (78323731437795529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P00AtanDown ^ 2) = (q11EdgeS000G002082P00AtanDown * q11EdgeS000G002082P00AtanDown) := pow_two q11EdgeS000G002082P00AtanDown
  have hBridge8 : (q11EdgeS000G002082P00AtanDown ^ 2) = N3.frac (78323731437795529) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082P00AtanDown ^ 2)) = N3.frac (-78323731437795529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (78323731437795529) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G002082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-78323731437795529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G002082P00AtanDown ^ 2)) * q11EdgeS000G002082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G002082P00AtanDown ^ 2)) * q11EdgeS000G002082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G002082P00AtanDown ^ 2)) * q11EdgeS000G002082P00AtanH6)) = q11EdgeS000G002082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G002082P00AtanDown ^ 2) 5 0 q11EdgeS000G002082P00AtanH6 q11EdgeS000G002082P00AtanH5 q11EdgeS000G002082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b2026631b1ae27af : q11EdgeS000G002082P00AtanH4 = N3.frac (207783420332681449242863) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS000G002082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P00AtanH4_exact : hsum (-q11EdgeS000G002082P00AtanDown ^ 2) 4 2 = q11EdgeS000G002082P00AtanH4 := by
  have hBridge1 : q11EdgeS000G002082P00AtanDown = N3.frac (279863773) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (279863773 : Int) * (279863773 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (78323731437795529 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G002082P00AtanDown * q11EdgeS000G002082P00AtanDown) = N3.frac (78323731437795529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P00AtanDown ^ 2) = (q11EdgeS000G002082P00AtanDown * q11EdgeS000G002082P00AtanDown) := pow_two q11EdgeS000G002082P00AtanDown
  have hBridge8 : (q11EdgeS000G002082P00AtanDown ^ 2) = N3.frac (78323731437795529) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082P00AtanDown ^ 2)) = N3.frac (-78323731437795529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (78323731437795529) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082P00AtanH4 = N3.frac (207783420332681449242863) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_b2026631b1ae27af
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G002082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-78323731437795529 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-78323731437795529 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G002082P00AtanDown ^ 2)) * q11EdgeS000G002082P00AtanH5) = N3.frac (-78323731437795529) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-78323731437795529 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207783420332681449242863 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G002082P00AtanDown ^ 2)) * q11EdgeS000G002082P00AtanH5)) = N3.frac (207783420332681449242863) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207783420332681449242863 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207783420332681449242863 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G002082P00AtanDown ^ 2)) * q11EdgeS000G002082P00AtanH5)) = q11EdgeS000G002082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G002082P00AtanDown ^ 2) 4 1 q11EdgeS000G002082P00AtanH5 q11EdgeS000G002082P00AtanH4 q11EdgeS000G002082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4ae4698cc618ccd9 : q11EdgeS000G002082P00AtanH3 = N3.frac (35324266473862827511519249597370613293477062255) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS000G002082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P00AtanH3_exact : hsum (-q11EdgeS000G002082P00AtanDown ^ 2) 3 3 = q11EdgeS000G002082P00AtanH3 := by
  have hBridge1 : q11EdgeS000G002082P00AtanDown = N3.frac (279863773) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (279863773 : Int) * (279863773 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (78323731437795529 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G002082P00AtanDown * q11EdgeS000G002082P00AtanDown) = N3.frac (78323731437795529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P00AtanDown ^ 2) = (q11EdgeS000G002082P00AtanDown * q11EdgeS000G002082P00AtanDown) := pow_two q11EdgeS000G002082P00AtanDown
  have hBridge8 : (q11EdgeS000G002082P00AtanDown ^ 2) = N3.frac (78323731437795529) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082P00AtanDown ^ 2)) = N3.frac (-78323731437795529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (78323731437795529) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082P00AtanH3 = N3.frac (35324266473862827511519249597370613293477062255) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_4ae4698cc618ccd9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G002082P00AtanH4 = N3.frac (207783420332681449242863) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_b2026631b1ae27af
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-78323731437795529 : Int) * (207783420332681449242863 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-16274372811363524761163786341618856559527 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G002082P00AtanDown ^ 2)) * q11EdgeS000G002082P00AtanH4) = N3.frac (-16274372811363524761163786341618856559527) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-16274372811363524761163786341618856559527 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35324266473862827511519249597370613293477062255 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G002082P00AtanDown ^ 2)) * q11EdgeS000G002082P00AtanH4)) = N3.frac (35324266473862827511519249597370613293477062255) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35324266473862827511519249597370613293477062255 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35324266473862827511519249597370613293477062255 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G002082P00AtanDown ^ 2)) * q11EdgeS000G002082P00AtanH4)) = q11EdgeS000G002082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G002082P00AtanDown ^ 2) 3 2 q11EdgeS000G002082P00AtanH4 q11EdgeS000G002082P00AtanH3 q11EdgeS000G002082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3e917876e92e0f77 : q11EdgeS000G002082P00AtanH2 = N3.frac (667256703777435094949036928136342553717023562153497309552939858198171) (((495 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS000G002082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P00AtanH2_exact : hsum (-q11EdgeS000G002082P00AtanDown ^ 2) 2 4 = q11EdgeS000G002082P00AtanH2 := by
  have hBridge1 : q11EdgeS000G002082P00AtanDown = N3.frac (279863773) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (279863773 : Int) * (279863773 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (78323731437795529 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G002082P00AtanDown * q11EdgeS000G002082P00AtanDown) = N3.frac (78323731437795529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P00AtanDown ^ 2) = (q11EdgeS000G002082P00AtanDown * q11EdgeS000G002082P00AtanDown) := pow_two q11EdgeS000G002082P00AtanDown
  have hBridge8 : (q11EdgeS000G002082P00AtanDown ^ 2) = N3.frac (78323731437795529) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082P00AtanDown ^ 2)) = N3.frac (-78323731437795529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (78323731437795529) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082P00AtanH2 = N3.frac (667256703777435094949036928136342553717023562153497309552939858198171) (((495 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_3e917876e92e0f77
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G002082P00AtanH3 = N3.frac (35324266473862827511519249597370613293477062255) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_4ae4698cc618ccd9
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-78323731437795529 : Int) * (35324266473862827511519249597370613293477062255 : Int) * (((99 * 2 ^ 222 : Nat) : Int) : Int) = (-395246908647993794339053478661091099152460876371870874899093985 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G002082P00AtanDown ^ 2)) * q11EdgeS000G002082P00AtanH3) = N3.frac (-395246908647993794339053478661091099152460876371870874899093985) (((99 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 222 : Nat) : Int) + (-395246908647993794339053478661091099152460876371870874899093985 : Int) * 5) * (((495 * 2 ^ 222 : Nat) : Int) : Int) = (667256703777435094949036928136342553717023562153497309552939858198171 : Int) * 5 * ((99 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G002082P00AtanDown ^ 2)) * q11EdgeS000G002082P00AtanH3)) = N3.frac (667256703777435094949036928136342553717023562153497309552939858198171) (((495 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (667256703777435094949036928136342553717023562153497309552939858198171 : Int) * ((495 * 2 ^ 222 : Nat) : Int) = (667256703777435094949036928136342553717023562153497309552939858198171 : Int) * ((495 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G002082P00AtanDown ^ 2)) * q11EdgeS000G002082P00AtanH3)) = q11EdgeS000G002082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G002082P00AtanDown ^ 2) 2 3 q11EdgeS000G002082P00AtanH3 q11EdgeS000G002082P00AtanH2 q11EdgeS000G002082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c366fcb4d48b48a2 : q11EdgeS000G002082P00AtanH1 = N3.frac (21006881243914521032131490375398987489767772639403935057134517281041508656060588728256507981) (((495 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS000G002082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P00AtanH1_exact : hsum (-q11EdgeS000G002082P00AtanDown ^ 2) 1 5 = q11EdgeS000G002082P00AtanH1 := by
  have hBridge1 : q11EdgeS000G002082P00AtanDown = N3.frac (279863773) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (279863773 : Int) * (279863773 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (78323731437795529 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G002082P00AtanDown * q11EdgeS000G002082P00AtanDown) = N3.frac (78323731437795529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P00AtanDown ^ 2) = (q11EdgeS000G002082P00AtanDown * q11EdgeS000G002082P00AtanDown) := pow_two q11EdgeS000G002082P00AtanDown
  have hBridge8 : (q11EdgeS000G002082P00AtanDown ^ 2) = N3.frac (78323731437795529) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082P00AtanDown ^ 2)) = N3.frac (-78323731437795529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (78323731437795529) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082P00AtanH1 = N3.frac (21006881243914521032131490375398987489767772639403935057134517281041508656060588728256507981) (((495 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_c366fcb4d48b48a2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G002082P00AtanH2 = N3.frac (667256703777435094949036928136342553717023562153497309552939858198171) (((495 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_3e917876e92e0f77
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-78323731437795529 : Int) * (667256703777435094949036928136342553717023562153497309552939858198171 : Int) * (((495 * 2 ^ 296 : Nat) : Int) : Int) = (-52262034866732511855786322724796075495170276032527550681102925548497748821054259777459 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((495 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G002082P00AtanDown ^ 2)) * q11EdgeS000G002082P00AtanH2) = N3.frac (-52262034866732511855786322724796075495170276032527550681102925548497748821054259777459) (((495 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 296 : Nat) : Int) + (-52262034866732511855786322724796075495170276032527550681102925548497748821054259777459 : Int) * 3) * (((495 * 2 ^ 296 : Nat) : Int) : Int) = (21006881243914521032131490375398987489767772639403935057134517281041508656060588728256507981 : Int) * 3 * ((495 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G002082P00AtanDown ^ 2)) * q11EdgeS000G002082P00AtanH2)) = N3.frac (21006881243914521032131490375398987489767772639403935057134517281041508656060588728256507981) (((495 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (21006881243914521032131490375398987489767772639403935057134517281041508656060588728256507981 : Int) * ((495 * 2 ^ 296 : Nat) : Int) = (21006881243914521032131490375398987489767772639403935057134517281041508656060588728256507981 : Int) * ((495 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G002082P00AtanDown ^ 2)) * q11EdgeS000G002082P00AtanH2)) = q11EdgeS000G002082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G002082P00AtanDown ^ 2) 1 4 q11EdgeS000G002082P00AtanH2 q11EdgeS000G002082P00AtanH1 q11EdgeS000G002082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4cec059addc521a6 : q11EdgeS000G002082P00AtanH0 = N3.frac (1190427619019075692527600790655604316965045693246058350966192071604690755652351703152855456581943118500556966017931) (((495 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS000G002082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P00AtanH0_exact : hsum (-q11EdgeS000G002082P00AtanDown ^ 2) 0 6 = q11EdgeS000G002082P00AtanH0 := by
  have hBridge1 : q11EdgeS000G002082P00AtanDown = N3.frac (279863773) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (279863773 : Int) * (279863773 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (78323731437795529 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G002082P00AtanDown * q11EdgeS000G002082P00AtanDown) = N3.frac (78323731437795529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P00AtanDown ^ 2) = (q11EdgeS000G002082P00AtanDown * q11EdgeS000G002082P00AtanDown) := pow_two q11EdgeS000G002082P00AtanDown
  have hBridge8 : (q11EdgeS000G002082P00AtanDown ^ 2) = N3.frac (78323731437795529) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082P00AtanDown ^ 2)) = N3.frac (-78323731437795529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (78323731437795529) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082P00AtanH0 = N3.frac (1190427619019075692527600790655604316965045693246058350966192071604690755652351703152855456581943118500556966017931) (((495 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_4cec059addc521a6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G002082P00AtanH1 = N3.frac (21006881243914521032131490375398987489767772639403935057134517281041508656060588728256507981) (((495 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_c366fcb4d48b48a2
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-78323731437795529 : Int) * (21006881243914521032131490375398987489767772639403935057134517281041508656060588728256507981 : Int) * (((495 * 2 ^ 370 : Nat) : Int) : Int) = (-1645337324894025019134244974835471140277144590825097919576045555354997741024670024291719328441692270234616949 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((495 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G002082P00AtanDown ^ 2)) * q11EdgeS000G002082P00AtanH1) = N3.frac (-1645337324894025019134244974835471140277144590825097919576045555354997741024670024291719328441692270234616949) (((495 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 370 : Nat) : Int) + (-1645337324894025019134244974835471140277144590825097919576045555354997741024670024291719328441692270234616949 : Int) * 1) * (((495 * 2 ^ 370 : Nat) : Int) : Int) = (1190427619019075692527600790655604316965045693246058350966192071604690755652351703152855456581943118500556966017931 : Int) * 1 * ((495 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G002082P00AtanDown ^ 2)) * q11EdgeS000G002082P00AtanH1)) = N3.frac (1190427619019075692527600790655604316965045693246058350966192071604690755652351703152855456581943118500556966017931) (((495 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1190427619019075692527600790655604316965045693246058350966192071604690755652351703152855456581943118500556966017931 : Int) * ((495 * 2 ^ 370 : Nat) : Int) = (1190427619019075692527600790655604316965045693246058350966192071604690755652351703152855456581943118500556966017931 : Int) * ((495 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G002082P00AtanDown ^ 2)) * q11EdgeS000G002082P00AtanH1)) = q11EdgeS000G002082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G002082P00AtanDown ^ 2) 0 5 q11EdgeS000G002082P00AtanH1 q11EdgeS000G002082P00AtanH0 q11EdgeS000G002082P00AtanH1_exact hBridge33
theorem q11EdgeS000G002082P00AtanP0_exact : (q11EdgeS000G002082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G002082P00AtanP0 := by
  have hBridge1 : q11EdgeS000G002082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G002082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8bc4c291f7e08ff4 : q11EdgeS000G002082P00AtanP1 = N3.frac (78323731437795529) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS000G002082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P00AtanP1_exact : (q11EdgeS000G002082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G002082P00AtanP1 := by
  have hBridge1 : q11EdgeS000G002082P00AtanP1 = N3.frac (78323731437795529) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_8bc4c291f7e08ff4
  have hBridge2 : q11EdgeS000G002082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G002082P00AtanDown = N3.frac (279863773) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (279863773 : Int) * (279863773 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (78323731437795529 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G002082P00AtanDown * q11EdgeS000G002082P00AtanDown) = N3.frac (78323731437795529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P00AtanDown ^ 2) = (q11EdgeS000G002082P00AtanDown * q11EdgeS000G002082P00AtanDown) := pow_two q11EdgeS000G002082P00AtanDown
  have hBridge10 : (q11EdgeS000G002082P00AtanDown ^ 2) = N3.frac (78323731437795529) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (78323731437795529 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (78323731437795529 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082P00AtanP0 * (q11EdgeS000G002082P00AtanDown ^ 2)) = N3.frac (78323731437795529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (78323731437795529 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (78323731437795529 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G002082P00AtanP0 * (q11EdgeS000G002082P00AtanDown ^ 2)) = q11EdgeS000G002082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P00AtanDown ^ 2) 0 q11EdgeS000G002082P00AtanP0 q11EdgeS000G002082P00AtanP1 q11EdgeS000G002082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ea294bcf73edd3e4 : q11EdgeS000G002082P00AtanP2 = N3.frac (6134606906339919684462323212389841) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS000G002082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P00AtanP2_exact : (q11EdgeS000G002082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G002082P00AtanP2 := by
  have hBridge1 : q11EdgeS000G002082P00AtanP2 = N3.frac (6134606906339919684462323212389841) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_ea294bcf73edd3e4
  have hBridge2 : q11EdgeS000G002082P00AtanP1 = N3.frac (78323731437795529) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_8bc4c291f7e08ff4
  have hBridge3 : q11EdgeS000G002082P00AtanDown = N3.frac (279863773) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (279863773 : Int) * (279863773 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (78323731437795529 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G002082P00AtanDown * q11EdgeS000G002082P00AtanDown) = N3.frac (78323731437795529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P00AtanDown ^ 2) = (q11EdgeS000G002082P00AtanDown * q11EdgeS000G002082P00AtanDown) := pow_two q11EdgeS000G002082P00AtanDown
  have hBridge10 : (q11EdgeS000G002082P00AtanDown ^ 2) = N3.frac (78323731437795529) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (78323731437795529 : Int) * (78323731437795529 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (6134606906339919684462323212389841 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082P00AtanP1 * (q11EdgeS000G002082P00AtanDown ^ 2)) = N3.frac (6134606906339919684462323212389841) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6134606906339919684462323212389841 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (6134606906339919684462323212389841 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G002082P00AtanP1 * (q11EdgeS000G002082P00AtanDown ^ 2)) = q11EdgeS000G002082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P00AtanDown ^ 2) 1 q11EdgeS000G002082P00AtanP1 q11EdgeS000G002082P00AtanP2 q11EdgeS000G002082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_18bf306bbb336e34 : q11EdgeS000G002082P00AtanP3 = N3.frac (480485303808613539695570474998973644953960794820889) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS000G002082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P00AtanP3_exact : (q11EdgeS000G002082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G002082P00AtanP3 := by
  have hBridge1 : q11EdgeS000G002082P00AtanP3 = N3.frac (480485303808613539695570474998973644953960794820889) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_18bf306bbb336e34
  have hBridge2 : q11EdgeS000G002082P00AtanP2 = N3.frac (6134606906339919684462323212389841) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_ea294bcf73edd3e4
  have hBridge3 : q11EdgeS000G002082P00AtanDown = N3.frac (279863773) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (279863773 : Int) * (279863773 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (78323731437795529 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G002082P00AtanDown * q11EdgeS000G002082P00AtanDown) = N3.frac (78323731437795529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P00AtanDown ^ 2) = (q11EdgeS000G002082P00AtanDown * q11EdgeS000G002082P00AtanDown) := pow_two q11EdgeS000G002082P00AtanDown
  have hBridge10 : (q11EdgeS000G002082P00AtanDown ^ 2) = N3.frac (78323731437795529) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6134606906339919684462323212389841 : Int) * (78323731437795529 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (480485303808613539695570474998973644953960794820889 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082P00AtanP2 * (q11EdgeS000G002082P00AtanDown ^ 2)) = N3.frac (480485303808613539695570474998973644953960794820889) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (480485303808613539695570474998973644953960794820889 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (480485303808613539695570474998973644953960794820889 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G002082P00AtanP2 * (q11EdgeS000G002082P00AtanDown ^ 2)) = q11EdgeS000G002082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P00AtanDown ^ 2) 2 q11EdgeS000G002082P00AtanP2 q11EdgeS000G002082P00AtanP3 q11EdgeS000G002082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_22856d4a7bf51094 : q11EdgeS000G002082P00AtanP4 = N3.frac (37633401895313440123691363142946612102420474027774950030730560005281) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS000G002082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P00AtanP4_exact : (q11EdgeS000G002082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G002082P00AtanP4 := by
  have hBridge1 : q11EdgeS000G002082P00AtanP4 = N3.frac (37633401895313440123691363142946612102420474027774950030730560005281) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_22856d4a7bf51094
  have hBridge2 : q11EdgeS000G002082P00AtanP3 = N3.frac (480485303808613539695570474998973644953960794820889) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_18bf306bbb336e34
  have hBridge3 : q11EdgeS000G002082P00AtanDown = N3.frac (279863773) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (279863773 : Int) * (279863773 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (78323731437795529 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G002082P00AtanDown * q11EdgeS000G002082P00AtanDown) = N3.frac (78323731437795529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P00AtanDown ^ 2) = (q11EdgeS000G002082P00AtanDown * q11EdgeS000G002082P00AtanDown) := pow_two q11EdgeS000G002082P00AtanDown
  have hBridge10 : (q11EdgeS000G002082P00AtanDown ^ 2) = N3.frac (78323731437795529) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (480485303808613539695570474998973644953960794820889 : Int) * (78323731437795529 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (37633401895313440123691363142946612102420474027774950030730560005281 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082P00AtanP3 * (q11EdgeS000G002082P00AtanDown ^ 2)) = N3.frac (37633401895313440123691363142946612102420474027774950030730560005281) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (37633401895313440123691363142946612102420474027774950030730560005281 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (37633401895313440123691363142946612102420474027774950030730560005281 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G002082P00AtanP3 * (q11EdgeS000G002082P00AtanDown ^ 2)) = q11EdgeS000G002082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P00AtanDown ^ 2) 3 q11EdgeS000G002082P00AtanP3 q11EdgeS000G002082P00AtanP4 q11EdgeS000G002082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ad14be11a3e44d69 : q11EdgeS000G002082P00AtanP5 = N3.frac (2947588463139155135760959193592750753568740320780905322165877056985239397389238188649) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS000G002082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P00AtanP5_exact : (q11EdgeS000G002082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G002082P00AtanP5 := by
  have hBridge1 : q11EdgeS000G002082P00AtanP5 = N3.frac (2947588463139155135760959193592750753568740320780905322165877056985239397389238188649) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_ad14be11a3e44d69
  have hBridge2 : q11EdgeS000G002082P00AtanP4 = N3.frac (37633401895313440123691363142946612102420474027774950030730560005281) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_22856d4a7bf51094
  have hBridge3 : q11EdgeS000G002082P00AtanDown = N3.frac (279863773) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (279863773 : Int) * (279863773 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (78323731437795529 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G002082P00AtanDown * q11EdgeS000G002082P00AtanDown) = N3.frac (78323731437795529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P00AtanDown ^ 2) = (q11EdgeS000G002082P00AtanDown * q11EdgeS000G002082P00AtanDown) := pow_two q11EdgeS000G002082P00AtanDown
  have hBridge10 : (q11EdgeS000G002082P00AtanDown ^ 2) = N3.frac (78323731437795529) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (37633401895313440123691363142946612102420474027774950030730560005281 : Int) * (78323731437795529 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (2947588463139155135760959193592750753568740320780905322165877056985239397389238188649 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082P00AtanP4 * (q11EdgeS000G002082P00AtanDown ^ 2)) = N3.frac (2947588463139155135760959193592750753568740320780905322165877056985239397389238188649) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2947588463139155135760959193592750753568740320780905322165877056985239397389238188649 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (2947588463139155135760959193592750753568740320780905322165877056985239397389238188649 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G002082P00AtanP4 * (q11EdgeS000G002082P00AtanDown ^ 2)) = q11EdgeS000G002082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P00AtanDown ^ 2) 4 q11EdgeS000G002082P00AtanP4 q11EdgeS000G002082P00AtanP5 q11EdgeS000G002082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f5b2844d3bd1ea09 : q11EdgeS000G002082P00AtanP6 = N3.frac (230866127176055652914913271454471481278917033617472644989694630606909133443532821354334281125590750321) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS000G002082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P00AtanP6_exact : (q11EdgeS000G002082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G002082P00AtanP6 := by
  have hBridge1 : q11EdgeS000G002082P00AtanP6 = N3.frac (230866127176055652914913271454471481278917033617472644989694630606909133443532821354334281125590750321) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_f5b2844d3bd1ea09
  have hBridge2 : q11EdgeS000G002082P00AtanP5 = N3.frac (2947588463139155135760959193592750753568740320780905322165877056985239397389238188649) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_ad14be11a3e44d69
  have hBridge3 : q11EdgeS000G002082P00AtanDown = N3.frac (279863773) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (279863773 : Int) * (279863773 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (78323731437795529 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G002082P00AtanDown * q11EdgeS000G002082P00AtanDown) = N3.frac (78323731437795529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P00AtanDown ^ 2) = (q11EdgeS000G002082P00AtanDown * q11EdgeS000G002082P00AtanDown) := pow_two q11EdgeS000G002082P00AtanDown
  have hBridge10 : (q11EdgeS000G002082P00AtanDown ^ 2) = N3.frac (78323731437795529) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2947588463139155135760959193592750753568740320780905322165877056985239397389238188649 : Int) * (78323731437795529 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (230866127176055652914913271454471481278917033617472644989694630606909133443532821354334281125590750321 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082P00AtanP5 * (q11EdgeS000G002082P00AtanDown ^ 2)) = N3.frac (230866127176055652914913271454471481278917033617472644989694630606909133443532821354334281125590750321) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (230866127176055652914913271454471481278917033617472644989694630606909133443532821354334281125590750321 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (230866127176055652914913271454471481278917033617472644989694630606909133443532821354334281125590750321 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G002082P00AtanP5 * (q11EdgeS000G002082P00AtanDown ^ 2)) = q11EdgeS000G002082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P00AtanDown ^ 2) 5 q11EdgeS000G002082P00AtanP5 q11EdgeS000G002082P00AtanP6 q11EdgeS000G002082P00AtanP5_exact hBridge19
def q11EdgeS000G002082P00AtanSeries : QI := ⟨((81811190146242426767334349151276409432068547675366297448998105824986513893974103364741182522259936083965383502304714933146329737013395675533018461 : Rat) / (6435 * 2 ^ 481)), ((81811190182783107945789273687877244520142905927793269211542303222539850729765042157950405527659579081044360636202917238833552901727922973257497251 : Rat) / (6435 * 2 ^ 481))⟩
def q11EdgeS000G002082P00AtanShifted : QI := ⟨((81811190146242426767334349151276409432068547675366297448998105824986513893974103364741182522259936083965383502304714933146329737013395675533018461 : Rat) / (6435 * 2 ^ 481)), ((81811190182783107945789273687877244520142905927793269211542303222539850729765042157950405527659579081044360636202917238833552901727922973257497251 : Rat) / (6435 * 2 ^ 481))⟩
def q11EdgeS000G002082P00AtanPositive : QI := ⟨((1202162204508074669289214073545170041927223227645184095496677429916404688312110619700177563112737773174875630812799999063120969856552531507791381345695031348622377 : Rat) / (122737884521484375 * 2 ^ 481)), ((1202162204508771627475923276192368431651525140715664770689271318921646925982886561341891695314856676538138201668246507673842979251815765521940981489603764738657239 : Rat) / (122737884521484375 * 2 ^ 481))⟩
def q11EdgeS000G002082P00AtanValue : QI := ⟨((107804369943 : Rat) / 68719476736), ((862434959545 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_f343ace079ee64a2 : q11EdgeS000G002082P00AtanSeries.lo = N3.frac (81811190146242426767334349151276409432068547675366297448998105824986513893974103364741182522259936083965383502304714933146329737013395675533018461) (((6435 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G002082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a56a3ea7aa828a7b : q11EdgeS000G002082P00AtanSeries.hi = N3.frac (81811190182783107945789273687877244520142905927793269211542303222539850729765042157950405527659579081044360636202917238833552901727922973257497251) (((6435 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G002082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P00AtanSeries_exact : atser q11EdgeS000G002082P00AtanRatio = q11EdgeS000G002082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G002082P00AtanRatio q11EdgeS000G002082P00AtanDown q11EdgeS000G002082P00AtanUp q11EdgeS000G002082P00AtanH0 q11EdgeS000G002082P00AtanP6 q11EdgeS000G002082P00AtanSeries
    q11EdgeS000G002082P00AtanDown_exact q11EdgeS000G002082P00AtanUp_exact q11EdgeS000G002082P00AtanH0_exact q11EdgeS000G002082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082P00AtanDown = N3.frac (279863773) (137438953472) := rfl
  have hBridge5 : q11EdgeS000G002082P00AtanUp = N3.frac (2238910185) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G002082P00AtanH0 = N3.frac (1190427619019075692527600790655604316965045693246058350966192071604690755652351703152855456581943118500556966017931) (((495 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_4cec059addc521a6
  have hBridge7 : q11EdgeS000G002082P00AtanP6 = N3.frac (230866127176055652914913271454471481278917033617472644989694630606909133443532821354334281125590750321) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_f5b2844d3bd1ea09
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (279863773 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 279863773 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G002082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (279863773 : Int) * (1190427619019075692527600790655604316965045693246058350966192071604690755652351703152855456581943118500556966017931 : Int) * (((495 * 2 ^ 407 : Nat) : Int) : Int) = (333157564942085082283362263910660567740925596829242507479556708601974919375088223967334123802660284814951975111210955313663 : Int) * 137438953472 * ((495 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G002082P00AtanDown * q11EdgeS000G002082P00AtanH0) = N3.frac (333157564942085082283362263910660567740925596829242507479556708601974919375088223967334123802660284814951975111210955313663) (((495 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (279863773 : Int) * (230866127176055652914913271454471481278917033617472644989694630606909133443532821354334281125590750321 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (64611065409388770282746076117021586471616586382153733151105485439490869953667577833558961819050514238736021133 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G002082P00AtanDown * q11EdgeS000G002082P00AtanP6) = N3.frac (64611065409388770282746076117021586471616586382153733151105485439490869953667577833558961819050514238736021133) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (64611065409388770282746076117021586471616586382153733151105485439490869953667577833558961819050514238736021133 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (64611065409388770282746076117021586471616586382153733151105485439490869953667577833558961819050514238736021133 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G002082P00AtanDown * q11EdgeS000G002082P00AtanP6) / (13 : Rat)) = N3.frac (64611065409388770282746076117021586471616586382153733151105485439490869953667577833558961819050514238736021133) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((333157564942085082283362263910660567740925596829242507479556708601974919375088223967334123802660284814951975111210955313663 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (64611065409388770282746076117021586471616586382153733151105485439490869953667577833558961819050514238736021133 : Int) * ((495 * 2 ^ 407 : Nat) : Int)) * (((6435 * 2 ^ 481 : Nat) : Int) : Int) = (81811190146242426767334349151276409432068547675366297448998105824986513893974103364741182522259936083965383502304714933146329737013395675533018461 : Int) * ((495 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G002082P00AtanDown * q11EdgeS000G002082P00AtanH0) - ((q11EdgeS000G002082P00AtanDown * q11EdgeS000G002082P00AtanP6) / (13 : Rat))) = N3.frac (81811190146242426767334349151276409432068547675366297448998105824986513893974103364741182522259936083965383502304714933146329737013395675533018461) (((6435 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((333157564942085082283362263910660567740925596829242507479556708601974919375088223967334123802660284814951975111210955313663 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (64611065409388770282746076117021586471616586382153733151105485439490869953667577833558961819050514238736021133 : Int) * ((495 * 2 ^ 407 : Nat) : Int)) * (((6435 * 2 ^ 481 : Nat) : Int) : Int) = (81811190146242426767334349151276473397023302970248877367613461676357120794394621696937002116690521179926637633206770156518530597022492024193940131 : Int) * ((495 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G002082P00AtanDown * q11EdgeS000G002082P00AtanH0) + ((q11EdgeS000G002082P00AtanDown * q11EdgeS000G002082P00AtanP6) / (13 : Rat))) = N3.frac (81811190146242426767334349151276473397023302970248877367613461676357120794394621696937002116690521179926637633206770156518530597022492024193940131) (((6435 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((2238910185 : Int) * 137438953472 - (279863773 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS000G002082P00AtanUp - q11EdgeS000G002082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((81811190146242426767334349151276473397023302970248877367613461676357120794394621696937002116690521179926637633206770156518530597022492024193940131 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 481 : Nat) : Int)) * (((6435 * 2 ^ 481 : Nat) : Int) : Int) = (81811190182783107945789273687877244520142905927793269211542303222539850729765042157950405527659579081044360636202917238833552901727922973257497251 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G002082P00AtanDown * q11EdgeS000G002082P00AtanH0) + ((q11EdgeS000G002082P00AtanDown * q11EdgeS000G002082P00AtanP6) / (13 : Rat))) + (q11EdgeS000G002082P00AtanUp - q11EdgeS000G002082P00AtanDown)) = N3.frac (81811190182783107945789273687877244520142905927793269211542303222539850729765042157950405527659579081044360636202917238833552901727922973257497251) (((6435 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G002082P00AtanSeries.lo = N3.frac (81811190146242426767334349151276409432068547675366297448998105824986513893974103364741182522259936083965383502304714933146329737013395675533018461) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f343ace079ee64a2
  have hBridge52 : q11EdgeS000G002082P00AtanSeries.hi = N3.frac (81811190182783107945789273687877244520142905927793269211542303222539850729765042157950405527659579081044360636202917238833552901727922973257497251) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a56a3ea7aa828a7b
  have hInt53 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (81811190146242426767334349151276409432068547675366297448998105824986513893974103364741182522259936083965383502304714933146329737013395675533018461 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) = (81811190146242426767334349151276409432068547675366297448998105824986513893974103364741182522259936083965383502304714933146329737013395675533018461 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G002082P00AtanDown * q11EdgeS000G002082P00AtanH0) - ((q11EdgeS000G002082P00AtanDown * q11EdgeS000G002082P00AtanP6) / (13 : Rat))) = q11EdgeS000G002082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (81811190182783107945789273687877244520142905927793269211542303222539850729765042157950405527659579081044360636202917238833552901727922973257497251 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) = (81811190182783107945789273687877244520142905927793269211542303222539850729765042157950405527659579081044360636202917238833552901727922973257497251 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G002082P00AtanDown * q11EdgeS000G002082P00AtanH0) + ((q11EdgeS000G002082P00AtanDown * q11EdgeS000G002082P00AtanP6) / (13 : Rat))) + (q11EdgeS000G002082P00AtanUp - q11EdgeS000G002082P00AtanDown)) = q11EdgeS000G002082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_09b7617140500be0 : q11EdgeS000G002082P00AtanShifted.lo = N3.frac (81811190146242426767334349151276409432068547675366297448998105824986513893974103364741182522259936083965383502304714933146329737013395675533018461) (((6435 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G002082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0a751a979e179bd3 : q11EdgeS000G002082P00AtanShifted.hi = N3.frac (81811190182783107945789273687877244520142905927793269211542303222539850729765042157950405527659579081044360636202917238833552901727922973257497251) (((6435 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G002082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P00AtanShifted_exact : atanS q11EdgeS000G002082P00AtanReduced = q11EdgeS000G002082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G002082P00AtanReduced q11EdgeS000G002082P00AtanRatio q11EdgeS000G002082P00AtanIndex q11EdgeS000G002082P00AtanSeries q11EdgeS000G002082P00AtanShifted
    q11EdgeS000G002082P00AtanIndex_exact q11EdgeS000G002082P00AtanRatio_exact q11EdgeS000G002082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082P00AtanSeries.lo = N3.frac (81811190146242426767334349151276409432068547675366297448998105824986513893974103364741182522259936083965383502304714933146329737013395675533018461) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f343ace079ee64a2
  have hBridge5 : q11EdgeS000G002082P00AtanSeries.hi = N3.frac (81811190182783107945789273687877244520142905927793269211542303222539850729765042157950405527659579081044360636202917238833552901727922973257497251) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a56a3ea7aa828a7b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) + (81811190146242426767334349151276409432068547675366297448998105824986513893974103364741182522259936083965383502304714933146329737013395675533018461 : Int) * 1) * (((6435 * 2 ^ 481 : Nat) : Int) : Int) = (81811190146242426767334349151276409432068547675366297448998105824986513893974103364741182522259936083965383502304714933146329737013395675533018461 : Int) * 1 * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G002082P00AtanSeries.lo) = N3.frac (81811190146242426767334349151276409432068547675366297448998105824986513893974103364741182522259936083965383502304714933146329737013395675533018461) (((6435 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) + (81811190182783107945789273687877244520142905927793269211542303222539850729765042157950405527659579081044360636202917238833552901727922973257497251 : Int) * 1) * (((6435 * 2 ^ 481 : Nat) : Int) : Int) = (81811190182783107945789273687877244520142905927793269211542303222539850729765042157950405527659579081044360636202917238833552901727922973257497251 : Int) * 1 * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G002082P00AtanSeries.hi) = N3.frac (81811190182783107945789273687877244520142905927793269211542303222539850729765042157950405527659579081044360636202917238833552901727922973257497251) (((6435 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G002082P00AtanShifted.lo = N3.frac (81811190146242426767334349151276409432068547675366297448998105824986513893974103364741182522259936083965383502304714933146329737013395675533018461) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_09b7617140500be0
  have hBridge17 : q11EdgeS000G002082P00AtanShifted.hi = N3.frac (81811190182783107945789273687877244520142905927793269211542303222539850729765042157950405527659579081044360636202917238833552901727922973257497251) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0a751a979e179bd3
  have hInt18 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (81811190146242426767334349151276409432068547675366297448998105824986513893974103364741182522259936083965383502304714933146329737013395675533018461 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) = (81811190146242426767334349151276409432068547675366297448998105824986513893974103364741182522259936083965383502304714933146329737013395675533018461 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G002082P00AtanSeries.lo) = q11EdgeS000G002082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (81811190182783107945789273687877244520142905927793269211542303222539850729765042157950405527659579081044360636202917238833552901727922973257497251 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) = (81811190182783107945789273687877244520142905927793269211542303222539850729765042157950405527659579081044360636202917238833552901727922973257497251 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G002082P00AtanSeries.hi) = q11EdgeS000G002082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G002082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_6dbee0d9a3e7b115 : q11EdgeS000G002082P00AtanPositive.lo = N3.frac (1202162204508074669289214073545170041927223227645184095496677429916404688312110619700177563112737773174875630812799999063120969856552531507791381345695031348622377) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G002082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f713bce526b83851 : q11EdgeS000G002082P00AtanPositive.hi = N3.frac (1202162204508771627475923276192368431651525140715664770689271318921646925982886561341891695314856676538138201668246507673842979251815765521940981489603764738657239) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G002082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P00AtanPositive_exact : atanP q11EdgeS000G002082P00AtanMagnitude = q11EdgeS000G002082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G002082P00AtanMagnitude q11EdgeS000G002082P00AtanReduced q11EdgeS000G002082P00AtanShifted q11EdgeS000G002082P00AtanPositive
    q11EdgeS000G002082P00AtanReduced_exact q11EdgeS000G002082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082P00AtanMagnitude = N3.frac (2695498160719879287879) (5488780775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5488780775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5488780774999999999 rfl
  have hInt7 : (1 : Int) * 5488780775000000000 < (2695498160719879287879 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2690009379944879287878 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G002082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G002082P00AtanShifted.lo = N3.frac (81811190146242426767334349151276409432068547675366297448998105824986513893974103364741182522259936083965383502304714933146329737013395675533018461) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_09b7617140500be0
  have hBridge24 : q11EdgeS000G002082P00AtanShifted.hi = N3.frac (81811190182783107945789273687877244520142905927793269211542303222539850729765042157950405527659579081044360636202917238833552901727922973257497251) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0a751a979e179bd3
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) - (81811190182783107945789273687877244520142905927793269211542303222539850729765042157950405527659579081044360636202917238833552901727922973257497251 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) = (1202162204508074669289214073545170041927223227645184095496677429916404688312110619700177563112737773174875630812799999063120969856552531507791381345695031348622377 : Int) * 100000000000000000000 * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G002082P00AtanShifted.hi) = N3.frac (1202162204508074669289214073545170041927223227645184095496677429916404688312110619700177563112737773174875630812799999063120969856552531507791381345695031348622377) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) - (81811190146242426767334349151276409432068547675366297448998105824986513893974103364741182522259936083965383502304714933146329737013395675533018461 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) = (1202162204508771627475923276192368431651525140715664770689271318921646925982886561341891695314856676538138201668246507673842979251815765521940981489603764738657239 : Int) * 200000000000000000000 * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G002082P00AtanShifted.lo) = N3.frac (1202162204508771627475923276192368431651525140715664770689271318921646925982886561341891695314856676538138201668246507673842979251815765521940981489603764738657239) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G002082P00AtanPositive.lo = N3.frac (1202162204508074669289214073545170041927223227645184095496677429916404688312110619700177563112737773174875630812799999063120969856552531507791381345695031348622377) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6dbee0d9a3e7b115
  have hBridge46 : q11EdgeS000G002082P00AtanPositive.hi = N3.frac (1202162204508771627475923276192368431651525140715664770689271318921646925982886561341891695314856676538138201668246507673842979251815765521940981489603764738657239) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f713bce526b83851
  have hInt47 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (1202162204508074669289214073545170041927223227645184095496677429916404688312110619700177563112737773174875630812799999063120969856552531507791381345695031348622377 : Int) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) = (1202162204508074669289214073545170041927223227645184095496677429916404688312110619700177563112737773174875630812799999063120969856552531507791381345695031348622377 : Int) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G002082P00AtanShifted.hi) = q11EdgeS000G002082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (1202162204508771627475923276192368431651525140715664770689271318921646925982886561341891695314856676538138201668246507673842979251815765521940981489603764738657239 : Int) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) = (1202162204508771627475923276192368431651525140715664770689271318921646925982886561341891695314856676538138201668246507673842979251815765521940981489603764738657239 : Int) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G002082P00AtanShifted.lo) = q11EdgeS000G002082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G002082P00AtanValue_exact : atanI q11EdgeS000G002082P00AtanArgument = q11EdgeS000G002082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G002082P00AtanArgument q11EdgeS000G002082P00AtanMagnitude q11EdgeS000G002082P00AtanPositive q11EdgeS000G002082P00AtanValue
    q11EdgeS000G002082P00AtanMagnitude_exact q11EdgeS000G002082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082P00AtanArgument = N3.frac (2695498160719879287879) (5488780775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5488780775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5488780774999999999 rfl
  have hInt7 : (0 : Int) * 5488780775000000000 ≤ (2695498160719879287879 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2695498160719879287879 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G002082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G002082P00AtanPositive.lo = N3.frac (1202162204508074669289214073545170041927223227645184095496677429916404688312110619700177563112737773174875630812799999063120969856552531507791381345695031348622377) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6dbee0d9a3e7b115
  have hBridge10 : q11EdgeS000G002082P00AtanPositive.hi = N3.frac (1202162204508771627475923276192368431651525140715664770689271318921646925982886561341891695314856676538138201668246507673842979251815765521940981489603764738657239) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f713bce526b83851
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1724869919088 : Int) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) ≤ (1202162204508074669289214073545170041927223227645184095496677429916404688312110619700177563112737773174875630812799999063120969856552531507791381345695031348622377 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 230582846564678235928283676257193789921581894098976793498547916505223437745490385491033981770192614791185273955491336784026952727558204679534088199138270408343552 rfl
  have hInt13 : (1202162204508074669289214073545170041927223227645184095496677429916404688312110619700177563112737773174875630812799999063120969856552531507791381345695031348622377 : Int) * 1099511627776 < ((1724869919088 : Int)+1) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 535730779582912783089530127366731425894619470343813785564054127988996042361061424410171835384255735520608484504219799779549086529347164733688311800861729591656447 rfl
  have hBridge14 : (rdn q11EdgeS000G002082P00AtanPositive.lo) = N3.frac (1724869919088) 1099511627776 := root129_rdn_cert (1724869919088 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1724869919090 : Int)-1) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) < (1202162204508771627475923276192368431651525140715664770689271318921646925982886561341891695314856676538138201668246507673842979251815765521940981489603764738657239 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 230582850777531948290619604406496879500437925416635414300108010594526337099225856004843037856614583845918993366737077035894728374290305874926989058772085415870463 rfl
  have hInt17 : (1202162204508771627475923276192368431651525140715664770689271318921646925982886561341891695314856676538138201668246507673842979251815765521940981489603764738657239 : Int) * 1099511627776 ≤ (1724869919090 : Int) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 535730775370059070727194199217428336315763439026155164762494033899693143007325953896362779297833766465874765092974059527681310882615063538295410941227914584129536 rfl
  have hBridge18 : (rup q11EdgeS000G002082P00AtanPositive.hi) = N3.frac (1724869919090) 1099511627776 := root129_rup_cert (1724869919090 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G002082P00AtanValue.lo = N3.frac (107804369943) (68719476736) := rfl
  have hBridge20 : q11EdgeS000G002082P00AtanValue.hi = N3.frac (862434959545) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1724869919088 : Int) * 68719476736 = (107804369943 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G002082P00AtanPositive.lo) = q11EdgeS000G002082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1724869919090 : Int) * 549755813888 = (862434959545 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G002082P00AtanPositive.hi) = q11EdgeS000G002082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G002082P00 : EV := ⟨⟨((-67681804797 : Rat) / 137438953472), ((-541454438373 : Rat) / 1099511627776)⟩, ⟨((844906382893 : Rat) / 1099511627776), ((1689812765787 : Rat) / 2199023255552)⟩, ⟨((107804369943 : Rat) / 68719476736), ((862434959545 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G002082P00AtU_exact : edge q11EdgeS000G002082P00U q11EdgeS000G002082Y = q11EdgeS000G002082P00 := by
  refine q11Edge082_exact q11EdgeS000G002082P00U q11EdgeS000G002082Y q11EdgeS000G002082P00LogArgument q11EdgeS000G002082P00AtanArgument q11EdgeS000G002082P00LogValue q11EdgeS000G002082P00AtanValue q11EdgeS000G002082P00
    q11EdgeS000G002082P00LogArgument_exact q11EdgeS000G002082P00AtanArgument_exact q11EdgeS000G002082P00LogValue_exact q11EdgeS000G002082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082P00U = N3.frac (2695498160719879287879) (1250004595902350605000) := rfl
  have hBridge5 : q11EdgeS000G002082Y = N3.frac (1097756155000000) (250000919180470121) := rfl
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
  have hInt17 : 0 < (1250004595902350605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1250004595902350604999 rfl
  have hInt18 : (0 : Int) * 1250004595902350605000 ≤ (2695498160719879287879 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2695498160719879287879 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G002082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250000919180470121 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250000919180470120 rfl
  have hInt22 : (0 : Int) * 250000919180470121 ≤ (1097756155000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1097756155000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G002082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G002082P00LogValue.lo = N3.frac (844906382893) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G002082P00LogValue.hi = N3.frac (1689812765787) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (844906382893 : Int) * (1099511627776 : Int) = (844906382893 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P00LogValue.lo) = N3.frac (844906382893) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1689812765787 : Int) * (2199023255552 : Int) = (1689812765787 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P00LogValue.hi) = N3.frac (1689812765787) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G002082P00AtanValue.lo = N3.frac (107804369943) (68719476736) := rfl
  have hBridge37 : q11EdgeS000G002082P00AtanValue.hi = N3.frac (862434959545) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((844906382893 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-254605244883 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P00LogValue.lo) - (1 : Rat)) = N3.frac (-254605244883) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1374394587968074613248208404480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2695498160719879287879 : Int) * (-254605244883 : Int) * (1374394587968074613248208404480000 : Int) = (-686287969291760957656632448673157 : Int) * 1250004595902350605000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G002082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P00LogValue.lo) - (1 : Rat))) = N3.frac (-686287969291760957656632448673157) (1374394587968074613248208404480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250000919180470121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (268436442962514572900040704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1097756155000000 : Int) * (107804369943 : Int) * (268436442962514572900040704 : Int) = (1849107978762894518203125 : Int) * 250000919180470121 * 68719476736 := rfl
  have hBridge52 : (q11EdgeS000G002082Y * q11EdgeS000G002082P00AtanValue.lo) = N3.frac (1849107978762894518203125) (268436442962514572900040704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1374394587968074613248208404480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (268436442962514572900040704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1374394587968074613248208404480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-686287969291760957656632448673157 : Int) * 268436442962514572900040704 + (1849107978762894518203125 : Int) * 1374394587968074613248208404480000) * (1374394587968074613248208404480000 : Int) = (-676820536440494937723432448673157 : Int) * 1374394587968074613248208404480000 * 268436442962514572900040704 := rfl
  have hBridge57 : ((q11EdgeS000G002082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G002082Y * q11EdgeS000G002082P00AtanValue.lo)) = N3.frac (-676820536440494937723432448673157) (1374394587968074613248208404480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1689812765787 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-509210489765 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P00LogValue.hi) - (1 : Rat)) = N3.frac (-509210489765) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (549757835187229845299283361792000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2695498160719879287879 : Int) * (-509210489765 : Int) * (549757835187229845299283361792000 : Int) = (-274515187716165283430509003611687 : Int) * 1250004595902350605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G002082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P00LogValue.hi) - (1 : Rat))) = N3.frac (-274515187716165283430509003611687) (549757835187229845299283361792000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250000919180470121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2147491543700116583200325632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1097756155000000 : Int) * (862434959545 : Int) * (2147491543700116583200325632 : Int) = (14792863830120308585546875 : Int) * 250000919180470121 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G002082Y * q11EdgeS000G002082P00AtanValue.hi) = N3.frac (14792863830120308585546875) (2147491543700116583200325632) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (549757835187229845299283361792000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2147491543700116583200325632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (549757835187229845299283361792000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-274515187716165283430509003611687 : Int) * 2147491543700116583200325632 + (14792863830120308585546875 : Int) * 549757835187229845299283361792000) * (549757835187229845299283361792000 : Int) = (-270728214575654484432609003611687 : Int) * 549757835187229845299283361792000 * 2147491543700116583200325632 := rfl
  have hBridge77 : ((q11EdgeS000G002082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G002082Y * q11EdgeS000G002082P00AtanValue.hi)) = N3.frac (-270728214575654484432609003611687) (549757835187229845299283361792000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1374394587968074613248208404480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-541454438376 : Int) * 1374394587968074613248208404480000 ≤ (-676820536440494937723432448673157 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1353652794993131397321017857671168 rfl
  have hInt80 : (-676820536440494937723432448673157 : Int) * 1099511627776 < ((-541454438376 : Int)+1) * 1374394587968074613248208404480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20741792974943215927190546808831 rfl
  have hBridge81 : (rdn ((q11EdgeS000G002082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G002082Y * q11EdgeS000G002082P00AtanValue.lo))) = N3.frac (-541454438376) 1099511627776 := root129_rdn_cert (-541454438376 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (549757835187229845299283361792000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-541454438373 : Int)-1) * 549757835187229845299283361792000 < (-270728214575654484432609003611687 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39519744322399268130573818789887 rfl
  have hInt84 : (-270728214575654484432609003611687 : Int) * 1099511627776 ≤ (-541454438373 : Int) * 549757835187229845299283361792000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 510238090864830577168709543002112 rfl
  have hBridge85 : (rup ((q11EdgeS000G002082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G002082Y * q11EdgeS000G002082P00AtanValue.hi))) = N3.frac (-541454438373) 1099511627776 := root129_rup_cert (-541454438373 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G002082P00.g.lo = N3.frac (-67681804797) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-541454438376 : Int) * 137438953472 = (-67681804797 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G002082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G002082Y * q11EdgeS000G002082P00AtanValue.lo))) = q11EdgeS000G002082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G002082P00.g.hi = N3.frac (-541454438373) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-541454438373 : Int) * 1099511627776 = (-541454438373 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G002082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G002082Y * q11EdgeS000G002082P00AtanValue.hi))) = q11EdgeS000G002082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G002082P00.l.lo = N3.frac (844906382893) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (844906382893 : Int) * 1099511627776 = (844906382893 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P00LogValue.lo) = q11EdgeS000G002082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G002082P00.l.hi = N3.frac (1689812765787) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1689812765787 : Int) * 2199023255552 = (1689812765787 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P00LogValue.hi) = q11EdgeS000G002082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G002082P00.a.lo = N3.frac (107804369943) (68719476736) := rfl
  have hInt107 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (107804369943 : Int) * 68719476736 = (107804369943 : Int) * 68719476736 := rfl
  have hBridge110 : q11EdgeS000G002082P00AtanValue.lo = q11EdgeS000G002082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G002082P00.a.hi = N3.frac (862434959545) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (862434959545 : Int) * 549755813888 = (862434959545 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G002082P00AtanValue.hi = q11EdgeS000G002082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G002082P00_exact : edge (q11EdgeS000G002082X - pinnedEdge 0) q11EdgeS000G002082Y = q11EdgeS000G002082P00 := by
  rw [q11EdgeS000G002082P00U_exact]
  exact q11EdgeS000G002082P00AtU_exact

end Li2Lean.P0.Q11Data
end
