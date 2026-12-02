/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G012.Coordinates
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
def q11EdgeS000G012082P07U : Rat := ((200200434244073492507 : Rat) / 156264363045739105625)
def q11EdgeS000G012082P07LogArgument : Rat := ((40091982816540663660175931445564585145049 : Rat) / 24418551158090553411452749533374906640625)
def q11EdgeS000G012082P07AtanArgument : Rat := ((200200434244073492507 : Rat) / 3430589603125000000)
theorem q11EdgeS000G012082P07U_exact : q11EdgeS000G012082X - pinnedEdge 7 = q11EdgeS000G012082P07U := by
  have hBridge1 : q11EdgeS000G012082X = N3.frac (3007982741364239890681) (1250114904365912845000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (156264363045739105625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007982741364239890681 : Int) * 32 - (36 : Int) * 1250114904365912845000) * (156264363045739105625 : Int) = (200200434244073492507 : Int) * 1250114904365912845000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G012082X - pinnedEdge 7) = N3.frac (200200434244073492507) (156264363045739105625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G012082P07U = N3.frac (200200434244073492507) (156264363045739105625) := rfl
  have hInt9 : (156264363045739105625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (156264363045739105625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (200200434244073492507 : Int) * 156264363045739105625 = (200200434244073492507 : Int) * 156264363045739105625 := rfl
  have hBridge12 : (q11EdgeS000G012082X - pinnedEdge 7) = q11EdgeS000G012082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G012082P07LogArgument_exact : q11EdgeS000G012082P07U ^ 2 + q11EdgeS000G012082Y ^ 2 = q11EdgeS000G012082P07LogArgument := by
  have hBridge1 : q11EdgeS000G012082P07U = N3.frac (200200434244073492507) (156264363045739105625) := rfl
  have hInt2 : (156264363045739105625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (156264363045739105625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (24418551158090553411452749533374906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200200434244073492507 : Int) * (200200434244073492507 : Int) * (24418551158090553411452749533374906640625 : Int) = (40080213871515594315166165820564585145049 : Int) * 156264363045739105625 * 156264363045739105625 := rfl
  have hBridge6 : (q11EdgeS000G012082P07U * q11EdgeS000G012082P07U) = N3.frac (40080213871515594315166165820564585145049) (24418551158090553411452749533374906640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P07U ^ 2) = (q11EdgeS000G012082P07U * q11EdgeS000G012082P07U) := pow_two q11EdgeS000G012082P07U
  have hBridge8 : (q11EdgeS000G012082P07U ^ 2) = N3.frac (40080213871515594315166165820564585145049) (24418551158090553411452749533374906640625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082Y = N3.frac (5488943365000000) (250022980873182569) := rfl
  have hInt10 : (250022980873182569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250022980873182569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62511490964711816733319038805439761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5488943365000000 : Int) * (5488943365000000 : Int) * (62511490964711816733319038805439761 : Int) = (30128499264177523225000000000000 : Int) * 250022980873182569 * 250022980873182569 := rfl
  have hBridge14 : (q11EdgeS000G012082Y * q11EdgeS000G012082Y) = N3.frac (30128499264177523225000000000000) (62511490964711816733319038805439761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G012082Y ^ 2) = (q11EdgeS000G012082Y * q11EdgeS000G012082Y) := pow_two q11EdgeS000G012082Y
  have hBridge16 : (q11EdgeS000G012082Y ^ 2) = N3.frac (30128499264177523225000000000000) (62511490964711816733319038805439761) := hBridge15.trans hBridge14
  have hInt17 : (24418551158090553411452749533374906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62511490964711816733319038805439761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24418551158090553411452749533374906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((40080213871515594315166165820564585145049 : Int) * 62511490964711816733319038805439761 + (30128499264177523225000000000000 : Int) * 24418551158090553411452749533374906640625) * (24418551158090553411452749533374906640625 : Int) = (40091982816540663660175931445564585145049 : Int) * 24418551158090553411452749533374906640625 * 62511490964711816733319038805439761 := rfl
  have hBridge21 : ((q11EdgeS000G012082P07U ^ 2) + (q11EdgeS000G012082Y ^ 2)) = N3.frac (40091982816540663660175931445564585145049) (24418551158090553411452749533374906640625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G012082P07LogArgument = N3.frac (40091982816540663660175931445564585145049) (24418551158090553411452749533374906640625) := rfl
  have hInt23 : (24418551158090553411452749533374906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (24418551158090553411452749533374906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40091982816540663660175931445564585145049 : Int) * 24418551158090553411452749533374906640625 = (40091982816540663660175931445564585145049 : Int) * 24418551158090553411452749533374906640625 := rfl
  have hBridge26 : ((q11EdgeS000G012082P07U ^ 2) + (q11EdgeS000G012082Y ^ 2)) = q11EdgeS000G012082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G012082P07AtanArgument_exact : q11EdgeS000G012082P07U / q11EdgeS000G012082Y = q11EdgeS000G012082P07AtanArgument := by
  have hBridge1 : q11EdgeS000G012082P07U = N3.frac (200200434244073492507) (156264363045739105625) := rfl
  have hBridge2 : q11EdgeS000G012082Y = N3.frac (5488943365000000) (250022980873182569) := rfl
  have hInt3 : (156264363045739105625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250022980873182569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3430589603125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5488943365000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (200200434244073492507 : Int) * 250022980873182569 * (3430589603125000000 : Int) = (200200434244073492507 : Int) * 156264363045739105625 * (5488943365000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G012082P07U / q11EdgeS000G012082Y) = N3.frac (200200434244073492507) (3430589603125000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G012082P07AtanArgument = N3.frac (200200434244073492507) (3430589603125000000) := rfl
  have hInt10 : (3430589603125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3430589603125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200200434244073492507 : Int) * 3430589603125000000 = (200200434244073492507 : Int) * 3430589603125000000 := rfl
  have hBridge13 : (q11EdgeS000G012082P07U / q11EdgeS000G012082Y) = q11EdgeS000G012082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G012082P07LogK : Int := 1
def q11EdgeS000G012082P07LogDown : Rat := ((56414077613 : Rat) / 68719476736)
def q11EdgeS000G012082P07LogUp : Rat := ((902625241809 : Rat) / 1099511627776)
def q11EdgeS000G012082P07LogY : Rat := ((-12305399123 : Rat) / 125133554349)
theorem q11EdgeS000G012082P07LogK_exact : logRed q11EdgeS000G012082P07LogArgument = q11EdgeS000G012082P07LogK := by
  have hBridge1 : q11EdgeS000G012082P07LogArgument = N3.frac (40091982816540663660175931445564585145049) (24418551158090553411452749533374906640625) := rfl
  have hInt2 : (24418551158090553411452749533374906640625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1613801513461433542167848614621529914949 : Int) * 40091982816540663660175931445564585145049 + (-2649645432610608110974551517800259521084 : Int) * 24418551158090553411452749533374906640625 = 1 := rfl
  have hBridge4 : q11EdgeS000G012082P07LogArgument.num = (40091982816540663660175931445564585145049 : Int) ∧ q11EdgeS000G012082P07LogArgument.den = (24418551158090553411452749533374906640625 : Nat) := N3.canonical hInt2 (1613801513461433542167848614621529914949) (-2649645432610608110974551517800259521084) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 40091982816540663660175931445564585145049 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (40091982816540663660175931445564585145049 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 40091982816540663660175931445564585145049 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 24418551158090553411452749533374906640625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (24418551158090553411452749533374906640625 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 24418551158090553411452749533374906640625 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (24418551158090553411452749533374906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24418551158090553411452749533374906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40091982816540663660175931445564585145049 : Int) * 1 * (24418551158090553411452749533374906640625 : Int) = (40091982816540663660175931445564585145049 : Int) * 24418551158090553411452749533374906640625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS000G012082P07LogArgument / pow2z (0 : Int)) = N3.frac (40091982816540663660175931445564585145049) (24418551158090553411452749533374906640625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (24418551158090553411452749533374906640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24418551158090553411452749533374906640624 rfl
  have hInt41 : (4 : Int) * 24418551158090553411452749533374906640625 < (40091982816540663660175931445564585145049 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22601743817259777334716796203194128872646 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G012082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (134 : Int) - 134 = 0 := rfl
  have he : (Nat.log2 q11EdgeS000G012082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G012082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 40091982816540663660175931445564585145049 : Int) - (Nat.log2 24418551158090553411452749533374906640625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G012082P07LogArgument (0) he hBridge42
theorem q11EdgeS000G012082P07LogDown_exact : rdn (q11EdgeS000G012082P07LogArgument / pow2z q11EdgeS000G012082P07LogK) = q11EdgeS000G012082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G012082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G012082P07LogK]
  have hBridge8 : pow2z q11EdgeS000G012082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082P07LogArgument = N3.frac (40091982816540663660175931445564585145049) (24418551158090553411452749533374906640625) := rfl
  have hInt10 : (24418551158090553411452749533374906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (48837102316181106822905499066749813281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40091982816540663660175931445564585145049 : Int) * 1 * (48837102316181106822905499066749813281250 : Int) = (40091982816540663660175931445564585145049 : Int) * 24418551158090553411452749533374906640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082P07LogArgument / pow2z q11EdgeS000G012082P07LogK) = N3.frac (40091982816540663660175931445564585145049) (48837102316181106822905499066749813281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (48837102316181106822905499066749813281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (902625241808 : Int) * 48837102316181106822905499066749813281250 ≤ (40091982816540663660175931445564585145049 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37037861149213761991733202543843894781024 rfl
  have hInt18 : (40091982816540663660175931445564585145049 : Int) * 1099511627776 < ((902625241808 : Int)+1) * 48837102316181106822905499066749813281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11799241166967344831172296522905918500225 rfl
  have hBridge19 : (rdn (q11EdgeS000G012082P07LogArgument / pow2z q11EdgeS000G012082P07LogK)) = N3.frac (902625241808) 1099511627776 := root129_rdn_cert (902625241808 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G012082P07LogDown = N3.frac (56414077613) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (902625241808 : Int) * 68719476736 = (56414077613 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G012082P07LogArgument / pow2z q11EdgeS000G012082P07LogK)) = q11EdgeS000G012082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G012082P07LogUp_exact : rup (q11EdgeS000G012082P07LogArgument / pow2z q11EdgeS000G012082P07LogK) = q11EdgeS000G012082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G012082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G012082P07LogK]
  have hBridge8 : pow2z q11EdgeS000G012082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082P07LogArgument = N3.frac (40091982816540663660175931445564585145049) (24418551158090553411452749533374906640625) := rfl
  have hInt10 : (24418551158090553411452749533374906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (48837102316181106822905499066749813281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40091982816540663660175931445564585145049 : Int) * 1 * (48837102316181106822905499066749813281250 : Int) = (40091982816540663660175931445564585145049 : Int) * 24418551158090553411452749533374906640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082P07LogArgument / pow2z q11EdgeS000G012082P07LogK) = N3.frac (40091982816540663660175931445564585145049) (48837102316181106822905499066749813281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (48837102316181106822905499066749813281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((902625241809 : Int)-1) * 48837102316181106822905499066749813281250 < (40091982816540663660175931445564585145049 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37037861149213761991733202543843894781023 rfl
  have hInt18 : (40091982816540663660175931445564585145049 : Int) * 1099511627776 ≤ (902625241809 : Int) * 48837102316181106822905499066749813281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11799241166967344831172296522905918500226 rfl
  have hBridge19 : (rup (q11EdgeS000G012082P07LogArgument / pow2z q11EdgeS000G012082P07LogK)) = N3.frac (902625241809) 1099511627776 := root129_rup_cert (902625241809 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G012082P07LogUp = N3.frac (902625241809) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (902625241809 : Int) * 1099511627776 = (902625241809 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G012082P07LogArgument / pow2z q11EdgeS000G012082P07LogK)) = q11EdgeS000G012082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G012082P07LogY_exact : logCoordinate q11EdgeS000G012082P07LogDown = q11EdgeS000G012082P07LogY := by
  have hBridge1 : q11EdgeS000G012082P07LogDown = N3.frac (56414077613) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((56414077613 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-12305399123 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS000G012082P07LogDown - (1 : Rat)) = N3.frac (-12305399123) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((56414077613 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (125133554349 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS000G012082P07LogDown + (1 : Rat)) = N3.frac (125133554349) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (125133554349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (125133554349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-12305399123 : Int) * 68719476736 * (125133554349 : Int) = (-12305399123 : Int) * 68719476736 * (125133554349 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G012082P07LogDown - (1 : Rat)) / (q11EdgeS000G012082P07LogDown + (1 : Rat))) = N3.frac (-12305399123) (125133554349) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G012082P07LogDown = ((q11EdgeS000G012082P07LogDown - (1 : Rat)) / (q11EdgeS000G012082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G012082P07LogDown = N3.frac (-12305399123) (125133554349) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G012082P07LogY = N3.frac (-12305399123) (125133554349) := rfl
  have hInt23 : (125133554349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (125133554349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-12305399123 : Int) * 125133554349 = (-12305399123 : Int) * 125133554349 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G012082P07LogDown = q11EdgeS000G012082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G012082P07LogH0 : Rat := ((363583670063171971741631991137627213663215226011902154005430550545567659348318555110928772022211873715592320888172 : Rat) / 362408634096148275958103648108900081023264926249467889835366760303458744803613153598135877050884475613471760565385)
def q11EdgeS000G012082P07LogH1 : Rat := ((7759964799442726883844873961052555939931264740200563848689658003698011780606407260634522603 : Rat) / 23144669022024426927191471398057552718446118771760747323174682197891992533785327238289652385)
def q11EdgeS000G012082P07LogH2 : Rat := ((297677174587957232650000939933966335626221331998848554128769549209952 : Rat) / 1478098626085548801191021255175348262752990831793272366790226098139385)
def q11EdgeS000G012082P07LogH3 : Rat := ((2717488679917149420293385619829916877957396135 : Rat) / 18879298263949753455061631808085938199093205277)
def q11EdgeS000G012082P07LogH4 : Rat := ((19289475143593607497108 : Rat) / 172242470664155504951811)
def q11EdgeS000G012082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G012082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G012082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G012082P07LogP1 : Rat := ((151422847576329169129 : Rat) / 15658406424014136813801)
def q11EdgeS000G012082P07LogP2 : Rat := ((22928878768124216529470691714923486618641 : Rat) / 245185691739607187728073140364752444144067601)
def q11EdgeS000G012082P07LogP3 : Rat := ((3471956114801803366029510304826958429179780663656117213133689 : Rat) / 3839217210611815068028626636819086396761015147514993160494093761401)
def q11EdgeS000G012082P07LogP4 : Rat := ((525733481563337489314445808827359025372714732535764676229799220816156987768686881 : Rat) / 60116023433829680330367458176772864203756152653924019021232940773745435152689161657895201)
def q11EdgeS000G012082P07LogP5 : Rat := ((79608060844538114066520197804667903931649901815844927946224143382552035890346102992124932770092496649 : Rat) / 941321127522463054436632852230909301359129678570046467104848728060931804684709489865287992339959676918108469001)
def q11EdgeS000G012082P07LogP6 : Rat := ((12054479263109633194466765052316176939913904450927489019767458381478472348628365170713333189425425629481932677195386748721 : Rat) / 14739588790257965977399965990947385341348536002220503746990425731858902751913837447385775031436090669876425297178502679375388317482801)
theorem q11EdgeS000G012082P07LogH6_exact : hsum (q11EdgeS000G012082P07LogY ^ 2) 6 0 = q11EdgeS000G012082P07LogH6 := by
  have hBridge1 : q11EdgeS000G012082P07LogY = N3.frac (-12305399123) (125133554349) := rfl
  have hInt2 : (125133554349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (125133554349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15658406424014136813801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12305399123 : Int) * (-12305399123 : Int) * (15658406424014136813801 : Int) = (151422847576329169129 : Int) * 125133554349 * 125133554349 := rfl
  have hBridge6 : (q11EdgeS000G012082P07LogY * q11EdgeS000G012082P07LogY) = N3.frac (151422847576329169129) (15658406424014136813801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P07LogY ^ 2) = (q11EdgeS000G012082P07LogY * q11EdgeS000G012082P07LogY) := pow_two q11EdgeS000G012082P07LogY
  have hBridge8 : (q11EdgeS000G012082P07LogY ^ 2) = N3.frac (151422847576329169129) (15658406424014136813801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G012082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G012082P07LogH5_exact : hsum (q11EdgeS000G012082P07LogY ^ 2) 5 1 = q11EdgeS000G012082P07LogH5 := by
  have hBridge1 : q11EdgeS000G012082P07LogY = N3.frac (-12305399123) (125133554349) := rfl
  have hInt2 : (125133554349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (125133554349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15658406424014136813801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12305399123 : Int) * (-12305399123 : Int) * (15658406424014136813801 : Int) = (151422847576329169129 : Int) * 125133554349 * 125133554349 := rfl
  have hBridge6 : (q11EdgeS000G012082P07LogY * q11EdgeS000G012082P07LogY) = N3.frac (151422847576329169129) (15658406424014136813801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P07LogY ^ 2) = (q11EdgeS000G012082P07LogY * q11EdgeS000G012082P07LogY) := pow_two q11EdgeS000G012082P07LogY
  have hBridge8 : (q11EdgeS000G012082P07LogY ^ 2) = N3.frac (151422847576329169129) (15658406424014136813801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G012082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (15658406424014136813801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (151422847576329169129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 15658406424014136813801 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G012082P07LogY ^ 2) * q11EdgeS000G012082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G012082P07LogY ^ 2) * q11EdgeS000G012082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G012082P07LogY ^ 2) * q11EdgeS000G012082P07LogH6)) = q11EdgeS000G012082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G012082P07LogY ^ 2) 5 0 q11EdgeS000G012082P07LogH6 q11EdgeS000G012082P07LogH5 q11EdgeS000G012082P07LogH6_exact hBridge32
theorem q11EdgeS000G012082P07LogH4_exact : hsum (q11EdgeS000G012082P07LogY ^ 2) 4 2 = q11EdgeS000G012082P07LogH4 := by
  have hBridge1 : q11EdgeS000G012082P07LogY = N3.frac (-12305399123) (125133554349) := rfl
  have hInt2 : (125133554349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (125133554349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15658406424014136813801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12305399123 : Int) * (-12305399123 : Int) * (15658406424014136813801 : Int) = (151422847576329169129 : Int) * 125133554349 * 125133554349 := rfl
  have hBridge6 : (q11EdgeS000G012082P07LogY * q11EdgeS000G012082P07LogY) = N3.frac (151422847576329169129) (15658406424014136813801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P07LogY ^ 2) = (q11EdgeS000G012082P07LogY * q11EdgeS000G012082P07LogY) := pow_two q11EdgeS000G012082P07LogY
  have hBridge8 : (q11EdgeS000G012082P07LogY ^ 2) = N3.frac (151422847576329169129) (15658406424014136813801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082P07LogH4 = N3.frac (19289475143593607497108) (172242470664155504951811) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G012082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (15658406424014136813801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (172242470664155504951811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (151422847576329169129 : Int) * (1 : Int) * (172242470664155504951811 : Int) = (151422847576329169129 : Int) * 15658406424014136813801 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G012082P07LogY ^ 2) * q11EdgeS000G012082P07LogH5) = N3.frac (151422847576329169129) (172242470664155504951811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (172242470664155504951811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (172242470664155504951811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 172242470664155504951811 + (151422847576329169129 : Int) * 9) * (172242470664155504951811 : Int) = (19289475143593607497108 : Int) * 9 * 172242470664155504951811 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G012082P07LogY ^ 2) * q11EdgeS000G012082P07LogH5)) = N3.frac (19289475143593607497108) (172242470664155504951811) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (172242470664155504951811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (172242470664155504951811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19289475143593607497108 : Int) * 172242470664155504951811 = (19289475143593607497108 : Int) * 172242470664155504951811 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G012082P07LogY ^ 2) * q11EdgeS000G012082P07LogH5)) = q11EdgeS000G012082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G012082P07LogY ^ 2) 4 1 q11EdgeS000G012082P07LogH5 q11EdgeS000G012082P07LogH4 q11EdgeS000G012082P07LogH5_exact hBridge32
theorem q11EdgeS000G012082P07LogH3_exact : hsum (q11EdgeS000G012082P07LogY ^ 2) 3 3 = q11EdgeS000G012082P07LogH3 := by
  have hBridge1 : q11EdgeS000G012082P07LogY = N3.frac (-12305399123) (125133554349) := rfl
  have hInt2 : (125133554349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (125133554349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15658406424014136813801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12305399123 : Int) * (-12305399123 : Int) * (15658406424014136813801 : Int) = (151422847576329169129 : Int) * 125133554349 * 125133554349 := rfl
  have hBridge6 : (q11EdgeS000G012082P07LogY * q11EdgeS000G012082P07LogY) = N3.frac (151422847576329169129) (15658406424014136813801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P07LogY ^ 2) = (q11EdgeS000G012082P07LogY * q11EdgeS000G012082P07LogY) := pow_two q11EdgeS000G012082P07LogY
  have hBridge8 : (q11EdgeS000G012082P07LogY ^ 2) = N3.frac (151422847576329169129) (15658406424014136813801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082P07LogH3 = N3.frac (2717488679917149420293385619829916877957396135) (18879298263949753455061631808085938199093205277) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G012082P07LogH4 = N3.frac (19289475143593607497108) (172242470664155504951811) := rfl
  have hInt19 : (15658406424014136813801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (172242470664155504951811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2697042609135679065008804544012276885584743611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (151422847576329169129 : Int) * (19289475143593607497108 : Int) * (2697042609135679065008804544012276885584743611 : Int) = (2920867254495765040654439402519998910378932 : Int) * 15658406424014136813801 * 172242470664155504951811 := rfl
  have hBridge23 : ((q11EdgeS000G012082P07LogY ^ 2) * q11EdgeS000G012082P07LogH4) = N3.frac (2920867254495765040654439402519998910378932) (2697042609135679065008804544012276885584743611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2697042609135679065008804544012276885584743611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18879298263949753455061631808085938199093205277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2697042609135679065008804544012276885584743611 + (2920867254495765040654439402519998910378932 : Int) * 7) * (18879298263949753455061631808085938199093205277 : Int) = (2717488679917149420293385619829916877957396135 : Int) * 7 * 2697042609135679065008804544012276885584743611 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G012082P07LogY ^ 2) * q11EdgeS000G012082P07LogH4)) = N3.frac (2717488679917149420293385619829916877957396135) (18879298263949753455061631808085938199093205277) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18879298263949753455061631808085938199093205277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18879298263949753455061631808085938199093205277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2717488679917149420293385619829916877957396135 : Int) * 18879298263949753455061631808085938199093205277 = (2717488679917149420293385619829916877957396135 : Int) * 18879298263949753455061631808085938199093205277 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G012082P07LogY ^ 2) * q11EdgeS000G012082P07LogH4)) = q11EdgeS000G012082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G012082P07LogY ^ 2) 3 2 q11EdgeS000G012082P07LogH4 q11EdgeS000G012082P07LogH3 q11EdgeS000G012082P07LogH4_exact hBridge32
theorem q11EdgeS000G012082P07LogH2_exact : hsum (q11EdgeS000G012082P07LogY ^ 2) 2 4 = q11EdgeS000G012082P07LogH2 := by
  have hBridge1 : q11EdgeS000G012082P07LogY = N3.frac (-12305399123) (125133554349) := rfl
  have hInt2 : (125133554349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (125133554349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15658406424014136813801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12305399123 : Int) * (-12305399123 : Int) * (15658406424014136813801 : Int) = (151422847576329169129 : Int) * 125133554349 * 125133554349 := rfl
  have hBridge6 : (q11EdgeS000G012082P07LogY * q11EdgeS000G012082P07LogY) = N3.frac (151422847576329169129) (15658406424014136813801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P07LogY ^ 2) = (q11EdgeS000G012082P07LogY * q11EdgeS000G012082P07LogY) := pow_two q11EdgeS000G012082P07LogY
  have hBridge8 : (q11EdgeS000G012082P07LogY ^ 2) = N3.frac (151422847576329169129) (15658406424014136813801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082P07LogH2 = N3.frac (297677174587957232650000939933966335626221331998848554128769549209952) (1478098626085548801191021255175348262752990831793272366790226098139385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G012082P07LogH3 = N3.frac (2717488679917149420293385619829916877957396135) (18879298263949753455061631808085938199093205277) := rfl
  have hInt19 : (15658406424014136813801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18879298263949753455061631808085938199093205277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (295619725217109760238204251035069652550598166358654473358045219627877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (151422847576329169129 : Int) * (2717488679917149420293385619829916877957396135 : Int) * (295619725217109760238204251035069652550598166358654473358045219627877 : Int) = (411489874169494482359337779779336615124633128038816154144865916415 : Int) * 15658406424014136813801 * 18879298263949753455061631808085938199093205277 := rfl
  have hBridge23 : ((q11EdgeS000G012082P07LogY ^ 2) * q11EdgeS000G012082P07LogH3) = N3.frac (411489874169494482359337779779336615124633128038816154144865916415) (295619725217109760238204251035069652550598166358654473358045219627877) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (295619725217109760238204251035069652550598166358654473358045219627877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1478098626085548801191021255175348262752990831793272366790226098139385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 295619725217109760238204251035069652550598166358654473358045219627877 + (411489874169494482359337779779336615124633128038816154144865916415 : Int) * 5) * (1478098626085548801191021255175348262752990831793272366790226098139385 : Int) = (297677174587957232650000939933966335626221331998848554128769549209952 : Int) * 5 * 295619725217109760238204251035069652550598166358654473358045219627877 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G012082P07LogY ^ 2) * q11EdgeS000G012082P07LogH3)) = N3.frac (297677174587957232650000939933966335626221331998848554128769549209952) (1478098626085548801191021255175348262752990831793272366790226098139385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1478098626085548801191021255175348262752990831793272366790226098139385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1478098626085548801191021255175348262752990831793272366790226098139385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (297677174587957232650000939933966335626221331998848554128769549209952 : Int) * 1478098626085548801191021255175348262752990831793272366790226098139385 = (297677174587957232650000939933966335626221331998848554128769549209952 : Int) * 1478098626085548801191021255175348262752990831793272366790226098139385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G012082P07LogY ^ 2) * q11EdgeS000G012082P07LogH3)) = q11EdgeS000G012082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G012082P07LogY ^ 2) 2 3 q11EdgeS000G012082P07LogH3 q11EdgeS000G012082P07LogH2 q11EdgeS000G012082P07LogH3_exact hBridge32
theorem q11EdgeS000G012082P07LogH1_exact : hsum (q11EdgeS000G012082P07LogY ^ 2) 1 5 = q11EdgeS000G012082P07LogH1 := by
  have hBridge1 : q11EdgeS000G012082P07LogY = N3.frac (-12305399123) (125133554349) := rfl
  have hInt2 : (125133554349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (125133554349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15658406424014136813801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12305399123 : Int) * (-12305399123 : Int) * (15658406424014136813801 : Int) = (151422847576329169129 : Int) * 125133554349 * 125133554349 := rfl
  have hBridge6 : (q11EdgeS000G012082P07LogY * q11EdgeS000G012082P07LogY) = N3.frac (151422847576329169129) (15658406424014136813801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P07LogY ^ 2) = (q11EdgeS000G012082P07LogY * q11EdgeS000G012082P07LogY) := pow_two q11EdgeS000G012082P07LogY
  have hBridge8 : (q11EdgeS000G012082P07LogY ^ 2) = N3.frac (151422847576329169129) (15658406424014136813801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082P07LogH1 = N3.frac (7759964799442726883844873961052555939931264740200563848689658003698011780606407260634522603) (23144669022024426927191471398057552718446118771760747323174682197891992533785327238289652385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G012082P07LogH2 = N3.frac (297677174587957232650000939933966335626221331998848554128769549209952) (1478098626085548801191021255175348262752990831793272366790226098139385) := rfl
  have hInt19 : (15658406424014136813801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1478098626085548801191021255175348262752990831793272366790226098139385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23144669022024426927191471398057552718446118771760747323174682197891992533785327238289652385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (151422847576329169129 : Int) * (297677174587957232650000939933966335626221331998848554128769549209952 : Int) * (23144669022024426927191471398057552718446118771760747323174682197891992533785327238289652385 : Int) = (45075125434584574781050161700038367115891816280314740964763937734014269344631514537971808 : Int) * 15658406424014136813801 * 1478098626085548801191021255175348262752990831793272366790226098139385 := rfl
  have hBridge23 : ((q11EdgeS000G012082P07LogY ^ 2) * q11EdgeS000G012082P07LogH2) = N3.frac (45075125434584574781050161700038367115891816280314740964763937734014269344631514537971808) (23144669022024426927191471398057552718446118771760747323174682197891992533785327238289652385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23144669022024426927191471398057552718446118771760747323174682197891992533785327238289652385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (23144669022024426927191471398057552718446118771760747323174682197891992533785327238289652385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 23144669022024426927191471398057552718446118771760747323174682197891992533785327238289652385 + (45075125434584574781050161700038367115891816280314740964763937734014269344631514537971808 : Int) * 3) * (23144669022024426927191471398057552718446118771760747323174682197891992533785327238289652385 : Int) = (7759964799442726883844873961052555939931264740200563848689658003698011780606407260634522603 : Int) * 3 * 23144669022024426927191471398057552718446118771760747323174682197891992533785327238289652385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G012082P07LogY ^ 2) * q11EdgeS000G012082P07LogH2)) = N3.frac (7759964799442726883844873961052555939931264740200563848689658003698011780606407260634522603) (23144669022024426927191471398057552718446118771760747323174682197891992533785327238289652385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23144669022024426927191471398057552718446118771760747323174682197891992533785327238289652385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23144669022024426927191471398057552718446118771760747323174682197891992533785327238289652385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7759964799442726883844873961052555939931264740200563848689658003698011780606407260634522603 : Int) * 23144669022024426927191471398057552718446118771760747323174682197891992533785327238289652385 = (7759964799442726883844873961052555939931264740200563848689658003698011780606407260634522603 : Int) * 23144669022024426927191471398057552718446118771760747323174682197891992533785327238289652385 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G012082P07LogY ^ 2) * q11EdgeS000G012082P07LogH2)) = q11EdgeS000G012082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G012082P07LogY ^ 2) 1 4 q11EdgeS000G012082P07LogH2 q11EdgeS000G012082P07LogH1 q11EdgeS000G012082P07LogH2_exact hBridge32
theorem q11EdgeS000G012082P07LogH0_exact : hsum (q11EdgeS000G012082P07LogY ^ 2) 0 6 = q11EdgeS000G012082P07LogH0 := by
  have hBridge1 : q11EdgeS000G012082P07LogY = N3.frac (-12305399123) (125133554349) := rfl
  have hInt2 : (125133554349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (125133554349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15658406424014136813801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12305399123 : Int) * (-12305399123 : Int) * (15658406424014136813801 : Int) = (151422847576329169129 : Int) * 125133554349 * 125133554349 := rfl
  have hBridge6 : (q11EdgeS000G012082P07LogY * q11EdgeS000G012082P07LogY) = N3.frac (151422847576329169129) (15658406424014136813801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P07LogY ^ 2) = (q11EdgeS000G012082P07LogY * q11EdgeS000G012082P07LogY) := pow_two q11EdgeS000G012082P07LogY
  have hBridge8 : (q11EdgeS000G012082P07LogY ^ 2) = N3.frac (151422847576329169129) (15658406424014136813801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082P07LogH0 = N3.frac (363583670063171971741631991137627213663215226011902154005430550545567659348318555110928772022211873715592320888172) (362408634096148275958103648108900081023264926249467889835366760303458744803613153598135877050884475613471760565385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G012082P07LogH1 = N3.frac (7759964799442726883844873961052555939931264740200563848689658003698011780606407260634522603) (23144669022024426927191471398057552718446118771760747323174682197891992533785327238289652385) := rfl
  have hInt19 : (15658406424014136813801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23144669022024426927191471398057552718446118771760747323174682197891992533785327238289652385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (362408634096148275958103648108900081023264926249467889835366760303458744803613153598135877050884475613471760565385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (151422847576329169129 : Int) * (7759964799442726883844873961052555939931264740200563848689658003698011780606407260634522603 : Int) * (362408634096148275958103648108900081023264926249467889835366760303458744803613153598135877050884475613471760565385 : Int) = (1175035967023695783528343028727132639950299762434264170063790242108914544705401512792894971327398102120560322787 : Int) * 15658406424014136813801 * 23144669022024426927191471398057552718446118771760747323174682197891992533785327238289652385 := rfl
  have hBridge23 : ((q11EdgeS000G012082P07LogY ^ 2) * q11EdgeS000G012082P07LogH1) = N3.frac (1175035967023695783528343028727132639950299762434264170063790242108914544705401512792894971327398102120560322787) (362408634096148275958103648108900081023264926249467889835366760303458744803613153598135877050884475613471760565385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (362408634096148275958103648108900081023264926249467889835366760303458744803613153598135877050884475613471760565385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (362408634096148275958103648108900081023264926249467889835366760303458744803613153598135877050884475613471760565385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 362408634096148275958103648108900081023264926249467889835366760303458744803613153598135877050884475613471760565385 + (1175035967023695783528343028727132639950299762434264170063790242108914544705401512792894971327398102120560322787 : Int) * 1) * (362408634096148275958103648108900081023264926249467889835366760303458744803613153598135877050884475613471760565385 : Int) = (363583670063171971741631991137627213663215226011902154005430550545567659348318555110928772022211873715592320888172 : Int) * 1 * 362408634096148275958103648108900081023264926249467889835366760303458744803613153598135877050884475613471760565385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G012082P07LogY ^ 2) * q11EdgeS000G012082P07LogH1)) = N3.frac (363583670063171971741631991137627213663215226011902154005430550545567659348318555110928772022211873715592320888172) (362408634096148275958103648108900081023264926249467889835366760303458744803613153598135877050884475613471760565385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (362408634096148275958103648108900081023264926249467889835366760303458744803613153598135877050884475613471760565385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (362408634096148275958103648108900081023264926249467889835366760303458744803613153598135877050884475613471760565385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (363583670063171971741631991137627213663215226011902154005430550545567659348318555110928772022211873715592320888172 : Int) * 362408634096148275958103648108900081023264926249467889835366760303458744803613153598135877050884475613471760565385 = (363583670063171971741631991137627213663215226011902154005430550545567659348318555110928772022211873715592320888172 : Int) * 362408634096148275958103648108900081023264926249467889835366760303458744803613153598135877050884475613471760565385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G012082P07LogY ^ 2) * q11EdgeS000G012082P07LogH1)) = q11EdgeS000G012082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G012082P07LogY ^ 2) 0 5 q11EdgeS000G012082P07LogH1 q11EdgeS000G012082P07LogH0 q11EdgeS000G012082P07LogH1_exact hBridge32
theorem q11EdgeS000G012082P07LogP0_exact : (q11EdgeS000G012082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G012082P07LogP0 := by
  have hBridge1 : q11EdgeS000G012082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G012082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G012082P07LogP1_exact : (q11EdgeS000G012082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G012082P07LogP1 := by
  have hBridge1 : q11EdgeS000G012082P07LogP1 = N3.frac (151422847576329169129) (15658406424014136813801) := rfl
  have hBridge2 : q11EdgeS000G012082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G012082P07LogY = N3.frac (-12305399123) (125133554349) := rfl
  have hInt4 : (125133554349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (125133554349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15658406424014136813801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12305399123 : Int) * (-12305399123 : Int) * (15658406424014136813801 : Int) = (151422847576329169129 : Int) * 125133554349 * 125133554349 := rfl
  have hBridge8 : (q11EdgeS000G012082P07LogY * q11EdgeS000G012082P07LogY) = N3.frac (151422847576329169129) (15658406424014136813801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P07LogY ^ 2) = (q11EdgeS000G012082P07LogY * q11EdgeS000G012082P07LogY) := pow_two q11EdgeS000G012082P07LogY
  have hBridge10 : (q11EdgeS000G012082P07LogY ^ 2) = N3.frac (151422847576329169129) (15658406424014136813801) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15658406424014136813801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15658406424014136813801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (151422847576329169129 : Int) * (15658406424014136813801 : Int) = (151422847576329169129 : Int) * 1 * 15658406424014136813801 := rfl
  have hBridge15 : (q11EdgeS000G012082P07LogP0 * (q11EdgeS000G012082P07LogY ^ 2)) = N3.frac (151422847576329169129) (15658406424014136813801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15658406424014136813801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15658406424014136813801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (151422847576329169129 : Int) * 15658406424014136813801 = (151422847576329169129 : Int) * 15658406424014136813801 := rfl
  have hBridge19 : (q11EdgeS000G012082P07LogP0 * (q11EdgeS000G012082P07LogY ^ 2)) = q11EdgeS000G012082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P07LogY ^ 2) 0 q11EdgeS000G012082P07LogP0 q11EdgeS000G012082P07LogP1 q11EdgeS000G012082P07LogP0_exact hBridge19
theorem q11EdgeS000G012082P07LogP2_exact : (q11EdgeS000G012082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G012082P07LogP2 := by
  have hBridge1 : q11EdgeS000G012082P07LogP2 = N3.frac (22928878768124216529470691714923486618641) (245185691739607187728073140364752444144067601) := rfl
  have hBridge2 : q11EdgeS000G012082P07LogP1 = N3.frac (151422847576329169129) (15658406424014136813801) := rfl
  have hBridge3 : q11EdgeS000G012082P07LogY = N3.frac (-12305399123) (125133554349) := rfl
  have hInt4 : (125133554349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (125133554349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15658406424014136813801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12305399123 : Int) * (-12305399123 : Int) * (15658406424014136813801 : Int) = (151422847576329169129 : Int) * 125133554349 * 125133554349 := rfl
  have hBridge8 : (q11EdgeS000G012082P07LogY * q11EdgeS000G012082P07LogY) = N3.frac (151422847576329169129) (15658406424014136813801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P07LogY ^ 2) = (q11EdgeS000G012082P07LogY * q11EdgeS000G012082P07LogY) := pow_two q11EdgeS000G012082P07LogY
  have hBridge10 : (q11EdgeS000G012082P07LogY ^ 2) = N3.frac (151422847576329169129) (15658406424014136813801) := hBridge9.trans hBridge8
  have hInt11 : (15658406424014136813801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15658406424014136813801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (245185691739607187728073140364752444144067601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (151422847576329169129 : Int) * (151422847576329169129 : Int) * (245185691739607187728073140364752444144067601 : Int) = (22928878768124216529470691714923486618641 : Int) * 15658406424014136813801 * 15658406424014136813801 := rfl
  have hBridge15 : (q11EdgeS000G012082P07LogP1 * (q11EdgeS000G012082P07LogY ^ 2)) = N3.frac (22928878768124216529470691714923486618641) (245185691739607187728073140364752444144067601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (245185691739607187728073140364752444144067601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (245185691739607187728073140364752444144067601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22928878768124216529470691714923486618641 : Int) * 245185691739607187728073140364752444144067601 = (22928878768124216529470691714923486618641 : Int) * 245185691739607187728073140364752444144067601 := rfl
  have hBridge19 : (q11EdgeS000G012082P07LogP1 * (q11EdgeS000G012082P07LogY ^ 2)) = q11EdgeS000G012082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P07LogY ^ 2) 1 q11EdgeS000G012082P07LogP1 q11EdgeS000G012082P07LogP2 q11EdgeS000G012082P07LogP1_exact hBridge19
theorem q11EdgeS000G012082P07LogP3_exact : (q11EdgeS000G012082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G012082P07LogP3 := by
  have hBridge1 : q11EdgeS000G012082P07LogP3 = N3.frac (3471956114801803366029510304826958429179780663656117213133689) (3839217210611815068028626636819086396761015147514993160494093761401) := rfl
  have hBridge2 : q11EdgeS000G012082P07LogP2 = N3.frac (22928878768124216529470691714923486618641) (245185691739607187728073140364752444144067601) := rfl
  have hBridge3 : q11EdgeS000G012082P07LogY = N3.frac (-12305399123) (125133554349) := rfl
  have hInt4 : (125133554349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (125133554349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15658406424014136813801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12305399123 : Int) * (-12305399123 : Int) * (15658406424014136813801 : Int) = (151422847576329169129 : Int) * 125133554349 * 125133554349 := rfl
  have hBridge8 : (q11EdgeS000G012082P07LogY * q11EdgeS000G012082P07LogY) = N3.frac (151422847576329169129) (15658406424014136813801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P07LogY ^ 2) = (q11EdgeS000G012082P07LogY * q11EdgeS000G012082P07LogY) := pow_two q11EdgeS000G012082P07LogY
  have hBridge10 : (q11EdgeS000G012082P07LogY ^ 2) = N3.frac (151422847576329169129) (15658406424014136813801) := hBridge9.trans hBridge8
  have hInt11 : (245185691739607187728073140364752444144067601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15658406424014136813801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3839217210611815068028626636819086396761015147514993160494093761401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22928878768124216529470691714923486618641 : Int) * (151422847576329169129 : Int) * (3839217210611815068028626636819086396761015147514993160494093761401 : Int) = (3471956114801803366029510304826958429179780663656117213133689 : Int) * 245185691739607187728073140364752444144067601 * 15658406424014136813801 := rfl
  have hBridge15 : (q11EdgeS000G012082P07LogP2 * (q11EdgeS000G012082P07LogY ^ 2)) = N3.frac (3471956114801803366029510304826958429179780663656117213133689) (3839217210611815068028626636819086396761015147514993160494093761401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3839217210611815068028626636819086396761015147514993160494093761401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3839217210611815068028626636819086396761015147514993160494093761401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3471956114801803366029510304826958429179780663656117213133689 : Int) * 3839217210611815068028626636819086396761015147514993160494093761401 = (3471956114801803366029510304826958429179780663656117213133689 : Int) * 3839217210611815068028626636819086396761015147514993160494093761401 := rfl
  have hBridge19 : (q11EdgeS000G012082P07LogP2 * (q11EdgeS000G012082P07LogY ^ 2)) = q11EdgeS000G012082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P07LogY ^ 2) 2 q11EdgeS000G012082P07LogP2 q11EdgeS000G012082P07LogP3 q11EdgeS000G012082P07LogP2_exact hBridge19
theorem q11EdgeS000G012082P07LogP4_exact : (q11EdgeS000G012082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G012082P07LogP4 := by
  have hBridge1 : q11EdgeS000G012082P07LogP4 = N3.frac (525733481563337489314445808827359025372714732535764676229799220816156987768686881) (60116023433829680330367458176772864203756152653924019021232940773745435152689161657895201) := rfl
  have hBridge2 : q11EdgeS000G012082P07LogP3 = N3.frac (3471956114801803366029510304826958429179780663656117213133689) (3839217210611815068028626636819086396761015147514993160494093761401) := rfl
  have hBridge3 : q11EdgeS000G012082P07LogY = N3.frac (-12305399123) (125133554349) := rfl
  have hInt4 : (125133554349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (125133554349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15658406424014136813801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12305399123 : Int) * (-12305399123 : Int) * (15658406424014136813801 : Int) = (151422847576329169129 : Int) * 125133554349 * 125133554349 := rfl
  have hBridge8 : (q11EdgeS000G012082P07LogY * q11EdgeS000G012082P07LogY) = N3.frac (151422847576329169129) (15658406424014136813801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P07LogY ^ 2) = (q11EdgeS000G012082P07LogY * q11EdgeS000G012082P07LogY) := pow_two q11EdgeS000G012082P07LogY
  have hBridge10 : (q11EdgeS000G012082P07LogY ^ 2) = N3.frac (151422847576329169129) (15658406424014136813801) := hBridge9.trans hBridge8
  have hInt11 : (3839217210611815068028626636819086396761015147514993160494093761401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15658406424014136813801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (60116023433829680330367458176772864203756152653924019021232940773745435152689161657895201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3471956114801803366029510304826958429179780663656117213133689 : Int) * (151422847576329169129 : Int) * (60116023433829680330367458176772864203756152653924019021232940773745435152689161657895201 : Int) = (525733481563337489314445808827359025372714732535764676229799220816156987768686881 : Int) * 3839217210611815068028626636819086396761015147514993160494093761401 * 15658406424014136813801 := rfl
  have hBridge15 : (q11EdgeS000G012082P07LogP3 * (q11EdgeS000G012082P07LogY ^ 2)) = N3.frac (525733481563337489314445808827359025372714732535764676229799220816156987768686881) (60116023433829680330367458176772864203756152653924019021232940773745435152689161657895201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (60116023433829680330367458176772864203756152653924019021232940773745435152689161657895201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (60116023433829680330367458176772864203756152653924019021232940773745435152689161657895201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (525733481563337489314445808827359025372714732535764676229799220816156987768686881 : Int) * 60116023433829680330367458176772864203756152653924019021232940773745435152689161657895201 = (525733481563337489314445808827359025372714732535764676229799220816156987768686881 : Int) * 60116023433829680330367458176772864203756152653924019021232940773745435152689161657895201 := rfl
  have hBridge19 : (q11EdgeS000G012082P07LogP3 * (q11EdgeS000G012082P07LogY ^ 2)) = q11EdgeS000G012082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P07LogY ^ 2) 3 q11EdgeS000G012082P07LogP3 q11EdgeS000G012082P07LogP4 q11EdgeS000G012082P07LogP3_exact hBridge19
theorem q11EdgeS000G012082P07LogP5_exact : (q11EdgeS000G012082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G012082P07LogP5 := by
  have hBridge1 : q11EdgeS000G012082P07LogP5 = N3.frac (79608060844538114066520197804667903931649901815844927946224143382552035890346102992124932770092496649) (941321127522463054436632852230909301359129678570046467104848728060931804684709489865287992339959676918108469001) := rfl
  have hBridge2 : q11EdgeS000G012082P07LogP4 = N3.frac (525733481563337489314445808827359025372714732535764676229799220816156987768686881) (60116023433829680330367458176772864203756152653924019021232940773745435152689161657895201) := rfl
  have hBridge3 : q11EdgeS000G012082P07LogY = N3.frac (-12305399123) (125133554349) := rfl
  have hInt4 : (125133554349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (125133554349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15658406424014136813801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12305399123 : Int) * (-12305399123 : Int) * (15658406424014136813801 : Int) = (151422847576329169129 : Int) * 125133554349 * 125133554349 := rfl
  have hBridge8 : (q11EdgeS000G012082P07LogY * q11EdgeS000G012082P07LogY) = N3.frac (151422847576329169129) (15658406424014136813801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P07LogY ^ 2) = (q11EdgeS000G012082P07LogY * q11EdgeS000G012082P07LogY) := pow_two q11EdgeS000G012082P07LogY
  have hBridge10 : (q11EdgeS000G012082P07LogY ^ 2) = N3.frac (151422847576329169129) (15658406424014136813801) := hBridge9.trans hBridge8
  have hInt11 : (60116023433829680330367458176772864203756152653924019021232940773745435152689161657895201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15658406424014136813801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (941321127522463054436632852230909301359129678570046467104848728060931804684709489865287992339959676918108469001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (525733481563337489314445808827359025372714732535764676229799220816156987768686881 : Int) * (151422847576329169129 : Int) * (941321127522463054436632852230909301359129678570046467104848728060931804684709489865287992339959676918108469001 : Int) = (79608060844538114066520197804667903931649901815844927946224143382552035890346102992124932770092496649 : Int) * 60116023433829680330367458176772864203756152653924019021232940773745435152689161657895201 * 15658406424014136813801 := rfl
  have hBridge15 : (q11EdgeS000G012082P07LogP4 * (q11EdgeS000G012082P07LogY ^ 2)) = N3.frac (79608060844538114066520197804667903931649901815844927946224143382552035890346102992124932770092496649) (941321127522463054436632852230909301359129678570046467104848728060931804684709489865287992339959676918108469001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (941321127522463054436632852230909301359129678570046467104848728060931804684709489865287992339959676918108469001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (941321127522463054436632852230909301359129678570046467104848728060931804684709489865287992339959676918108469001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (79608060844538114066520197804667903931649901815844927946224143382552035890346102992124932770092496649 : Int) * 941321127522463054436632852230909301359129678570046467104848728060931804684709489865287992339959676918108469001 = (79608060844538114066520197804667903931649901815844927946224143382552035890346102992124932770092496649 : Int) * 941321127522463054436632852230909301359129678570046467104848728060931804684709489865287992339959676918108469001 := rfl
  have hBridge19 : (q11EdgeS000G012082P07LogP4 * (q11EdgeS000G012082P07LogY ^ 2)) = q11EdgeS000G012082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P07LogY ^ 2) 4 q11EdgeS000G012082P07LogP4 q11EdgeS000G012082P07LogP5 q11EdgeS000G012082P07LogP4_exact hBridge19
theorem q11EdgeS000G012082P07LogP6_exact : (q11EdgeS000G012082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G012082P07LogP6 := by
  have hBridge1 : q11EdgeS000G012082P07LogP6 = N3.frac (12054479263109633194466765052316176939913904450927489019767458381478472348628365170713333189425425629481932677195386748721) (14739588790257965977399965990947385341348536002220503746990425731858902751913837447385775031436090669876425297178502679375388317482801) := rfl
  have hBridge2 : q11EdgeS000G012082P07LogP5 = N3.frac (79608060844538114066520197804667903931649901815844927946224143382552035890346102992124932770092496649) (941321127522463054436632852230909301359129678570046467104848728060931804684709489865287992339959676918108469001) := rfl
  have hBridge3 : q11EdgeS000G012082P07LogY = N3.frac (-12305399123) (125133554349) := rfl
  have hInt4 : (125133554349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (125133554349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15658406424014136813801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12305399123 : Int) * (-12305399123 : Int) * (15658406424014136813801 : Int) = (151422847576329169129 : Int) * 125133554349 * 125133554349 := rfl
  have hBridge8 : (q11EdgeS000G012082P07LogY * q11EdgeS000G012082P07LogY) = N3.frac (151422847576329169129) (15658406424014136813801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P07LogY ^ 2) = (q11EdgeS000G012082P07LogY * q11EdgeS000G012082P07LogY) := pow_two q11EdgeS000G012082P07LogY
  have hBridge10 : (q11EdgeS000G012082P07LogY ^ 2) = N3.frac (151422847576329169129) (15658406424014136813801) := hBridge9.trans hBridge8
  have hInt11 : (941321127522463054436632852230909301359129678570046467104848728060931804684709489865287992339959676918108469001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15658406424014136813801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14739588790257965977399965990947385341348536002220503746990425731858902751913837447385775031436090669876425297178502679375388317482801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79608060844538114066520197804667903931649901815844927946224143382552035890346102992124932770092496649 : Int) * (151422847576329169129 : Int) * (14739588790257965977399965990947385341348536002220503746990425731858902751913837447385775031436090669876425297178502679375388317482801 : Int) = (12054479263109633194466765052316176939913904450927489019767458381478472348628365170713333189425425629481932677195386748721 : Int) * 941321127522463054436632852230909301359129678570046467104848728060931804684709489865287992339959676918108469001 * 15658406424014136813801 := rfl
  have hBridge15 : (q11EdgeS000G012082P07LogP5 * (q11EdgeS000G012082P07LogY ^ 2)) = N3.frac (12054479263109633194466765052316176939913904450927489019767458381478472348628365170713333189425425629481932677195386748721) (14739588790257965977399965990947385341348536002220503746990425731858902751913837447385775031436090669876425297178502679375388317482801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14739588790257965977399965990947385341348536002220503746990425731858902751913837447385775031436090669876425297178502679375388317482801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14739588790257965977399965990947385341348536002220503746990425731858902751913837447385775031436090669876425297178502679375388317482801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12054479263109633194466765052316176939913904450927489019767458381478472348628365170713333189425425629481932677195386748721 : Int) * 14739588790257965977399965990947385341348536002220503746990425731858902751913837447385775031436090669876425297178502679375388317482801 = (12054479263109633194466765052316176939913904450927489019767458381478472348628365170713333189425425629481932677195386748721 : Int) * 14739588790257965977399965990947385341348536002220503746990425731858902751913837447385775031436090669876425297178502679375388317482801 := rfl
  have hBridge19 : (q11EdgeS000G012082P07LogP5 * (q11EdgeS000G012082P07LogY ^ 2)) = q11EdgeS000G012082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P07LogY ^ 2) 5 q11EdgeS000G012082P07LogP5 q11EdgeS000G012082P07LogP6 q11EdgeS000G012082P07LogP5_exact hBridge19
def q11EdgeS000G012082P07LogPositive : QI := ⟨((545174421365 : Rat) / 1099511627776), ((545174421367 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G012082P07LogPositive_exact : logPos q11EdgeS000G012082P07LogArgument q11EdgeS000G012082P07LogK = q11EdgeS000G012082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G012082P07LogArgument q11EdgeS000G012082P07LogK q11EdgeS000G012082P07LogDown q11EdgeS000G012082P07LogUp q11EdgeS000G012082P07LogY q11EdgeS000G012082P07LogH0 q11EdgeS000G012082P07LogP6 q11EdgeS000G012082P07LogPositive
    q11EdgeS000G012082P07LogDown_exact q11EdgeS000G012082P07LogUp_exact q11EdgeS000G012082P07LogY_exact q11EdgeS000G012082P07LogH0_exact q11EdgeS000G012082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082P07LogDown = N3.frac (56414077613) (68719476736) := rfl
  have hBridge5 : q11EdgeS000G012082P07LogUp = N3.frac (902625241809) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G012082P07LogY = N3.frac (-12305399123) (125133554349) := rfl
  have hBridge7 : q11EdgeS000G012082P07LogH0 = N3.frac (363583670063171971741631991137627213663215226011902154005430550545567659348318555110928772022211873715592320888172) (362408634096148275958103648108900081023264926249467889835366760303458744803613153598135877050884475613471760565385) := rfl
  have hBridge8 : q11EdgeS000G012082P07LogP6 = N3.frac (12054479263109633194466765052316176939913904450927489019767458381478472348628365170713333189425425629481932677195386748721) (14739588790257965977399965990947385341348536002220503746990425731858902751913837447385775031436090669876425297178502679375388317482801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (56414077613 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56414077612 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G012082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (125133554349 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125133554348 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-12305399123 : Int) * 1 < (0 : Int) * 125133554349 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12305399122 rfl
  have hBridge16 : q11EdgeS000G012082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G012082P07LogY) = N3.frac (12305399123) (125133554349) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-12305399123) (125133554349))
  have hInt18 : (125133554349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (362408634096148275958103648108900081023264926249467889835366760303458744803613153598135877050884475613471760565385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (45349480511217224781166012897610219359335225182263266925044211162780910575562247887343620676033634367698733667285318865609365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-12305399123 : Int) * (363583670063171971741631991137627213663215226011902154005430550545567659348318555110928772022211873715592320888172 : Int) * (45349480511217224781166012897610219359335225182263266925044211162780910575562247887343620676033634367698733667285318865609365 : Int) = (-4474042174732477735667659086333701687312262259527107553460236033920835446881961899586650078957592927340036496882846309873156 : Int) * 125133554349 * 362408634096148275958103648108900081023264926249467889835366760303458744803613153598135877050884475613471760565385 := rfl
  have hBridge22 : (q11EdgeS000G012082P07LogY * q11EdgeS000G012082P07LogH0) = N3.frac (-4474042174732477735667659086333701687312262259527107553460236033920835446881961899586650078957592927340036496882846309873156) (45349480511217224781166012897610219359335225182263266925044211162780910575562247887343620676033634367698733667285318865609365) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (45349480511217224781166012897610219359335225182263266925044211162780910575562247887343620676033634367698733667285318865609365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (45349480511217224781166012897610219359335225182263266925044211162780910575562247887343620676033634367698733667285318865609365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-4474042174732477735667659086333701687312262259527107553460236033920835446881961899586650078957592927340036496882846309873156 : Int) * (45349480511217224781166012897610219359335225182263266925044211162780910575562247887343620676033634367698733667285318865609365 : Int) = (-8948084349464955471335318172667403374624524519054215106920472067841670893763923799173300157915185854680072993765692619746312 : Int) * 1 * 45349480511217224781166012897610219359335225182263266925044211162780910575562247887343620676033634367698733667285318865609365 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G012082P07LogY * q11EdgeS000G012082P07LogH0)) = N3.frac (-8948084349464955471335318172667403374624524519054215106920472067841670893763923799173300157915185854680072993765692619746312) (45349480511217224781166012897610219359335225182263266925044211162780910575562247887343620676033634367698733667285318865609365) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (125133554349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (14739588790257965977399965990947385341348536002220503746990425731858902751913837447385775031436090669876425297178502679375388317482801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1844417134967656347363171550038966285611082946785442590306184583500214108306115841987599307865695235359073482038324641384062275398713745806251549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12305399123 : Int) * (12054479263109633194466765052316176939913904450927489019767458381478472348628365170713333189425425629481932677195386748721 : Int) * (1844417134967656347363171550038966285611082946785442590306184583500214108306115841987599307865695235359073482038324641384062275398713745806251549 : Int) = (148335178552490966564043019127418532835129383525948919920438612031384193082191235024619595513562425414928697310305154197357214771683 : Int) * 125133554349 * 14739588790257965977399965990947385341348536002220503746990425731858902751913837447385775031436090669876425297178502679375388317482801 := rfl
  have hBridge32 : ((-q11EdgeS000G012082P07LogY) * q11EdgeS000G012082P07LogP6) = N3.frac (148335178552490966564043019127418532835129383525948919920438612031384193082191235024619595513562425414928697310305154197357214771683) (1844417134967656347363171550038966285611082946785442590306184583500214108306115841987599307865695235359073482038324641384062275398713745806251549) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (125133554349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (125133554349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (15658406424014136813801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-12305399123 : Int) * (-12305399123 : Int) * (15658406424014136813801 : Int) = (151422847576329169129 : Int) * 125133554349 * 125133554349 := rfl
  have hBridge37 : (q11EdgeS000G012082P07LogY * q11EdgeS000G012082P07LogY) = N3.frac (151422847576329169129) (15658406424014136813801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G012082P07LogY ^ 2) = (q11EdgeS000G012082P07LogY * q11EdgeS000G012082P07LogY) := pow_two q11EdgeS000G012082P07LogY
  have hBridge39 : (q11EdgeS000G012082P07LogY ^ 2) = N3.frac (151422847576329169129) (15658406424014136813801) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (15658406424014136813801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (15658406424014136813801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 15658406424014136813801 - (151422847576329169129 : Int) * 1) * (15658406424014136813801 : Int) = (15506983576437807644672 : Int) * 1 * 15658406424014136813801 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G012082P07LogY ^ 2)) = N3.frac (15506983576437807644672) (15658406424014136813801) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1844417134967656347363171550038966285611082946785442590306184583500214108306115841987599307865695235359073482038324641384062275398713745806251549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (15658406424014136813801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1826580907759563474544302170882713049318151904454145190824659813968304126857698196891762565509889100078941022639391955165398931531288735045910528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (15506983576437807644672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (148335178552490966564043019127418532835129383525948919920438612031384193082191235024619595513562425414928697310305154197357214771683 : Int) * 15658406424014136813801 * (1826580907759563474544302170882713049318151904454145190824659813968304126857698196891762565509889100078941022639391955165398931531288735045910528 : Int) = (148335178552490966564043019127418532835129383525948919920438612031384193082191235024619595513562425414928697310305154197357214771683 : Int) * 1844417134967656347363171550038966285611082946785442590306184583500214108306115841987599307865695235359073482038324641384062275398713745806251549 * (15506983576437807644672 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G012082P07LogY) * q11EdgeS000G012082P07LogP6) / ((1 : Rat) - (q11EdgeS000G012082P07LogY ^ 2))) = N3.frac (148335178552490966564043019127418532835129383525948919920438612031384193082191235024619595513562425414928697310305154197357214771683) (1826580907759563474544302170882713049318151904454145190824659813968304126857698196891762565509889100078941022639391955165398931531288735045910528) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1826580907759563474544302170882713049318151904454145190824659813968304126857698196891762565509889100078941022639391955165398931531288735045910528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (913290453879781737272151085441356524659075952227072595412329906984152063428849098445881282754944550039470511319695977582699465765644367522955264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (148335178552490966564043019127418532835129383525948919920438612031384193082191235024619595513562425414928697310305154197357214771683 : Int) * (913290453879781737272151085441356524659075952227072595412329906984152063428849098445881282754944550039470511319695977582699465765644367522955264 : Int) = (148335178552490966564043019127418532835129383525948919920438612031384193082191235024619595513562425414928697310305154197357214771683 : Int) * 1 * 1826580907759563474544302170882713049318151904454145190824659813968304126857698196891762565509889100078941022639391955165398931531288735045910528 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G012082P07LogY) * q11EdgeS000G012082P07LogP6) / ((1 : Rat) - (q11EdgeS000G012082P07LogY ^ 2)))) = N3.frac (148335178552490966564043019127418532835129383525948919920438612031384193082191235024619595513562425414928697310305154197357214771683) (913290453879781737272151085441356524659075952227072595412329906984152063428849098445881282754944550039470511319695977582699465765644367522955264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G012082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G012082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G012082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G012082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((902625241809 : Int) * 68719476736 - (56414077613 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge71 : (q11EdgeS000G012082P07LogUp - q11EdgeS000G012082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (902625241808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (56414077613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 68719476736 * (902625241808 : Int) = (1 : Int) * 1099511627776 * (56414077613 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G012082P07LogUp - q11EdgeS000G012082P07LogDown) / q11EdgeS000G012082P07LogDown) = N3.frac (1) (902625241808) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (45349480511217224781166012897610219359335225182263266925044211162780910575562247887343620676033634367698733667285318865609365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (913290453879781737272151085441356524659075952227072595412329906984152063428849098445881282754944550039470511319695977582699465765644367522955264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (351616824743715968849778167894922261993744241607422949233747014188898544420106902901664293860653651765196146858082951369339294319773081496337776640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-8948084349464955471335318172667403374624524519054215106920472067841670893763923799173300157915185854680072993765692619746312 : Int) * 913290453879781737272151085441356524659075952227072595412329906984152063428849098445881282754944550039470511319695977582699465765644367522955264 - (148335178552490966564043019127418532835129383525948919920438612031384193082191235024619595513562425414928697310305154197357214771683 : Int) * 45349480511217224781166012897610219359335225182263266925044211162780910575562247887343620676033634367698733667285318865609365) * (351616824743715968849778167894922261993744241607422949233747014188898544420106902901664293860653651765196146858082951369339294319773081496337776640 : Int) = (-69378898523923733351209586617426372312750412016570284936978432231780389286249350166190467894399449510471495446676927484546501032496771615126322787 : Int) * 45349480511217224781166012897610219359335225182263266925044211162780910575562247887343620676033634367698733667285318865609365 * 913290453879781737272151085441356524659075952227072595412329906984152063428849098445881282754944550039470511319695977582699465765644367522955264 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G012082P07LogY * q11EdgeS000G012082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G012082P07LogY) * q11EdgeS000G012082P07LogP6) / ((1 : Rat) - (q11EdgeS000G012082P07LogY ^ 2))))) = N3.frac (-69378898523923733351209586617426372312750412016570284936978432231780389286249350166190467894399449510471495446676927484546501032496771615126322787) (351616824743715968849778167894922261993744241607422949233747014188898544420106902901664293860653651765196146858082951369339294319773081496337776640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G012082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (351616824743715968849778167894922261993744241607422949233747014188898544420106902901664293860653651765196146858082951369339294319773081496337776640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (33532793497439953694322411336414552878736900482885641978621198099984983865748110094229154001298299004096617399032874237951211387612636708864000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-69378898523923733351209586617426372312750412016570284936978432231780389286249350166190467894399449510471495446676927484546501032496771615126322787 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 351616824743715968849778167894922261993744241607422949233747014188898544420106902901664293860653651765196146858082951369339294319773081496337776640) * (33532793497439953694322411336414552878736900482885641978621198099984983865748110094229154001298299004096617399032874237951211387612636708864000000000000000000000 : Int) = (16626673906767216196568021200986719104878254721651292617502872489867380047126309358632052734689133674367976991119657053693160999336358363028731925790814294150413 : Int) * 351616824743715968849778167894922261993744241607422949233747014188898544420106902901664293860653651765196146858082951369339294319773081496337776640 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G012082P07LogY * q11EdgeS000G012082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G012082P07LogY) * q11EdgeS000G012082P07LogP6) / ((1 : Rat) - (q11EdgeS000G012082P07LogY ^ 2))))) + ((q11EdgeS000G012082P07LogK : Rat) * L2.lo)) = N3.frac (16626673906767216196568021200986719104878254721651292617502872489867380047126309358632052734689133674367976991119657053693160999336358363028731925790814294150413) (33532793497439953694322411336414552878736900482885641978621198099984983865748110094229154001298299004096617399032874237951211387612636708864000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (45349480511217224781166012897610219359335225182263266925044211162780910575562247887343620676033634367698733667285318865609365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (913290453879781737272151085441356524659075952227072595412329906984152063428849098445881282754944550039470511319695977582699465765644367522955264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (117205608247905322949926055964974087331248080535807649744582338062966181473368967633888097953551217255065382286027650456446431439924360498779258880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-8948084349464955471335318172667403374624524519054215106920472067841670893763923799173300157915185854680072993765692619746312 : Int) * 913290453879781737272151085441356524659075952227072595412329906984152063428849098445881282754944550039470511319695977582699465765644367522955264 + (148335178552490966564043019127418532835129383525948919920438612031384193082191235024619595513562425414928697310305154197357214771683 : Int) * 45349480511217224781166012897610219359335225182263266925044211162780910575562247887343620676033634367698733667285318865609365) * (117205608247905322949926055964974087331248080535807649744582338062966181473368967633888097953551217255065382286027650456446431439924360498779258880 : Int) = (-23126299507936505087908056191057353062674099915429078437221150521147217184995061445839060214476830807308684126369144129205855354588268853250708959 : Int) * 45349480511217224781166012897610219359335225182263266925044211162780910575562247887343620676033634367698733667285318865609365 * 913290453879781737272151085441356524659075952227072595412329906984152063428849098445881282754944550039470511319695977582699465765644367522955264 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G012082P07LogY * q11EdgeS000G012082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G012082P07LogY) * q11EdgeS000G012082P07LogP6) / ((1 : Rat) - (q11EdgeS000G012082P07LogY ^ 2))))) = N3.frac (-23126299507936505087908056191057353062674099915429078437221150521147217184995061445839060214476830807308684126369144129205855354588268853250708959) (117205608247905322949926055964974087331248080535807649744582338062966181473368967633888097953551217255065382286027650456446431439924360498779258880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (117205608247905322949926055964974087331248080535807649744582338062966181473368967633888097953551217255065382286027650456446431439924360498779258880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (902625241808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (117205608247905322949926055964974087331248080535807649744582338062966181473368967633888097953551217255065382286027650456446431439924360498779258880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-23126299507936505087908056191057353062674099915429078437221150521147217184995061445839060214476830807308684126369144129205855354588268853250708959 : Int) * 902625241808 + (1 : Int) * 117205608247905322949926055964974087331248080535807649744582338062966181473368967633888097953551217255065382286027650456446431439924360498779258880) * (117205608247905322949926055964974087331248080535807649744582338062966181473368967633888097953551217255065382286027650456446431439924360498779258880 : Int) = (-23126299507806655397450544629999360541246133189626591194248739607343761604796220016948966620151240178563488212632285662618118961502452825393157599 : Int) * 117205608247905322949926055964974087331248080535807649744582338062966181473368967633888097953551217255065382286027650456446431439924360498779258880 * 902625241808 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G012082P07LogY * q11EdgeS000G012082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G012082P07LogY) * q11EdgeS000G012082P07LogP6) / ((1 : Rat) - (q11EdgeS000G012082P07LogY ^ 2))))) + ((q11EdgeS000G012082P07LogUp - q11EdgeS000G012082P07LogDown) / q11EdgeS000G012082P07LogDown)) = N3.frac (-23126299507806655397450544629999360541246133189626591194248739607343761604796220016948966620151240178563488212632285662618118961502452825393157599) (117205608247905322949926055964974087331248080535807649744582338062966181473368967633888097953551217255065382286027650456446431439924360498779258880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G012082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (117205608247905322949926055964974087331248080535807649744582338062966181473368967633888097953551217255065382286027650456446431439924360498779258880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (11177597832479984564774137112138184292912300160961880659540399366661661288582703364743051333766099668032205799677624745983737129204212236288000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-23126299507806655397450544629999360541246133189626591194248739607343761604796220016948966620151240178563488212632285662618118961502452825393157599 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 117205608247905322949926055964974087331248080535807649744582338062966181473368967633888097953551217255065382286027650456446431439924360498779258880) * (11177597832479984564774137112138184292912300160961880659540399366661661288582703364743051333766099668032205799677624745983737129204212236288000000000000000000000 : Int) = (5542224635605086392228910558720604781437873803637431198537600132328933284252472138401734029822660007318606488451753593946804687984743409443802686134976131901009 : Int) * 117205608247905322949926055964974087331248080535807649744582338062966181473368967633888097953551217255065382286027650456446431439924360498779258880 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G012082P07LogY * q11EdgeS000G012082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G012082P07LogY) * q11EdgeS000G012082P07LogP6) / ((1 : Rat) - (q11EdgeS000G012082P07LogY ^ 2))))) + ((q11EdgeS000G012082P07LogUp - q11EdgeS000G012082P07LogDown) / q11EdgeS000G012082P07LogDown)) + ((q11EdgeS000G012082P07LogK : Rat) * L2.hi)) = N3.frac (5542224635605086392228910558720604781437873803637431198537600132328933284252472138401734029822660007318606488451753593946804687984743409443802686134976131901009) (11177597832479984564774137112138184292912300160961880659540399366661661288582703364743051333766099668032205799677624745983737129204212236288000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (33532793497439953694322411336414552878736900482885641978621198099984983865748110094229154001298299004096617399032874237951211387612636708864000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (545174421365 : Int) * 33532793497439953694322411336414552878736900482885641978621198099984983865748110094229154001298299004096617399032874237951211387612636708864000000000000000000000 ≤ (16626673906767216196568021200986719104878254721651292617502872489867380047126309358632052734689133674367976991119657053693160999336358363028731925790814294150413 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11505778066001889322865760931782778478001585363709705007502107782185230521176200595047009326461154442550300609180691476640292956902610704037460629849072612671488 rfl
  have hInt115 : (16626673906767216196568021200986719104878254721651292617502872489867380047126309358632052734689133674367976991119657053693160999336358363028731925790814294150413 : Int) * 1099511627776 < ((545174421365 : Int)+1) * 33532793497439953694322411336414552878736900482885641978621198099984983865748110094229154001298299004096617399032874237951211387612636708864000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22027015431438064371456650404631774400735315119175936971119090317799753344571909499182144674837144561546316789852182761310918430710026004826539370150927387328511 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G012082P07LogY * q11EdgeS000G012082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G012082P07LogY) * q11EdgeS000G012082P07LogP6) / ((1 : Rat) - (q11EdgeS000G012082P07LogY ^ 2))))) + ((q11EdgeS000G012082P07LogK : Rat) * L2.lo))) = N3.frac (545174421365) 1099511627776 := root129_rdn_cert (545174421365 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (11177597832479984564774137112138184292912300160961880659540399366661661288582703364743051333766099668032205799677624745983737129204212236288000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((545174421367 : Int)-1) * 11177597832479984564774137112138184292912300160961880659540399366661661288582703364743051333766099668032205799677624745983737129204212236288000000000000000000000 < (5542224635605086392228910558720604781437873803637431198537600132328933284252472138401734029822660007318606488451753593946804687984743409443802686134976131901009 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10265599947365098634124918307592240417358616279199680017254373130784099136363885996157109150954608477704559893142740979896629203076274498220832833386486886825983 rfl
  have hInt119 : (5542224635605086392228910558720604781437873803637431198537600132328933284252472138401734029822660007318606488451753593946804687984743409443802686134976131901009 : Int) * 1099511627776 ≤ (545174421367 : Int) * 11177597832479984564774137112138184292912300160961880659540399366661661288582703364743051333766099668032205799677624745983737129204212236288000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 911997885114885930649218804545943875553683881762200642286026235877562152218817368585942182811491190327645906534883766087107926127937738067167166613513113174016 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G012082P07LogY * q11EdgeS000G012082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G012082P07LogY) * q11EdgeS000G012082P07LogP6) / ((1 : Rat) - (q11EdgeS000G012082P07LogY ^ 2))))) + ((q11EdgeS000G012082P07LogUp - q11EdgeS000G012082P07LogDown) / q11EdgeS000G012082P07LogDown)) + ((q11EdgeS000G012082P07LogK : Rat) * L2.hi))) = N3.frac (545174421367) 1099511627776 := root129_rup_cert (545174421367 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G012082P07LogPositive.lo = N3.frac (545174421365) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G012082P07LogPositive.hi = N3.frac (545174421367) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (545174421365 : Int) * 1099511627776 = (545174421365 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G012082P07LogY * q11EdgeS000G012082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G012082P07LogY) * q11EdgeS000G012082P07LogP6) / ((1 : Rat) - (q11EdgeS000G012082P07LogY ^ 2))))) + ((q11EdgeS000G012082P07LogK : Rat) * L2.lo))) = q11EdgeS000G012082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (545174421367 : Int) * 1099511627776 = (545174421367 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G012082P07LogY * q11EdgeS000G012082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G012082P07LogY) * q11EdgeS000G012082P07LogP6) / ((1 : Rat) - (q11EdgeS000G012082P07LogY ^ 2))))) + ((q11EdgeS000G012082P07LogUp - q11EdgeS000G012082P07LogDown) / q11EdgeS000G012082P07LogDown)) + ((q11EdgeS000G012082P07LogK : Rat) * L2.hi))) = q11EdgeS000G012082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G012082P07LogValue : QI := ⟨((545174421365 : Rat) / 1099511627776), ((545174421367 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G012082P07LogValue_exact : logI q11EdgeS000G012082P07LogArgument = q11EdgeS000G012082P07LogValue := by
  refine q11LogI082_exact q11EdgeS000G012082P07LogArgument q11EdgeS000G012082P07LogK q11EdgeS000G012082P07LogPositive q11EdgeS000G012082P07LogValue q11EdgeS000G012082P07LogK_exact q11EdgeS000G012082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082P07LogArgument = N3.frac (40091982816540663660175931445564585145049) (24418551158090553411452749533374906640625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24418551158090553411452749533374906640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24418551158090553411452749533374906640624 rfl
  have hInt7 : (0 : Int) * 24418551158090553411452749533374906640625 < (40091982816540663660175931445564585145049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40091982816540663660175931445564585145048 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G012082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G012082P07LogPositive.lo = N3.frac (545174421365) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G012082P07LogPositive.hi = N3.frac (545174421367) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G012082P07LogValue.lo = N3.frac (545174421365) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G012082P07LogValue.hi = N3.frac (545174421367) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (545174421365 : Int) * 1099511627776 = (545174421365 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G012082P07LogPositive.lo = q11EdgeS000G012082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (545174421367 : Int) * 1099511627776 = (545174421367 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G012082P07LogPositive.hi = q11EdgeS000G012082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G012082P07AtanMagnitude : Rat := ((200200434244073492507 : Rat) / 3430589603125000000)
def q11EdgeS000G012082P07AtanReduced : Rat := ((3430589603125000000 : Rat) / 200200434244073492507)
def q11EdgeS000G012082P07AtanRatio : Rat := ((3430589603125000000 : Rat) / 200200434244073492507)
def q11EdgeS000G012082P07AtanDown : Rat := ((18840983901 : Rat) / 1099511627776)
def q11EdgeS000G012082P07AtanUp : Rat := ((9420491951 : Rat) / 549755813888)
def q11EdgeS000G012082P07AtanIndex : Nat := 0
theorem q11EdgeS000G012082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G012082P07AtanArgument = q11EdgeS000G012082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS000G012082P07AtanArgument = N3.frac (200200434244073492507) (3430589603125000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3430589603125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3430589603124999999 rfl
  have hInt5 : (0 : Int) * 3430589603125000000 ≤ (200200434244073492507 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 200200434244073492507 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G012082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G012082P07AtanMagnitude = N3.frac (200200434244073492507) (3430589603125000000) := rfl
  have hInt8 : (3430589603125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3430589603125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200200434244073492507 : Int) * 3430589603125000000 = (200200434244073492507 : Int) * 3430589603125000000 := rfl
  have hBridge11 : q11EdgeS000G012082P07AtanArgument = q11EdgeS000G012082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G012082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS000G012082P07AtanMagnitude = q11EdgeS000G012082P07AtanReduced := by
  have hBridge1 : q11EdgeS000G012082P07AtanMagnitude = N3.frac (200200434244073492507) (3430589603125000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3430589603125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3430589603124999999 rfl
  have hInt5 : (1 : Int) * 3430589603125000000 < (200200434244073492507 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 196769844640948492506 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G012082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3430589603125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (200200434244073492507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200200434244073492507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3430589603125000000 * (200200434244073492507 : Int) = (3430589603125000000 : Int) * 1 * (200200434244073492507 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G012082P07AtanMagnitude) = N3.frac (3430589603125000000) (200200434244073492507) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G012082P07AtanReduced = N3.frac (3430589603125000000) (200200434244073492507) := rfl
  have hInt14 : (200200434244073492507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (200200434244073492507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3430589603125000000 : Int) * 200200434244073492507 = (3430589603125000000 : Int) * 200200434244073492507 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G012082P07AtanMagnitude) = q11EdgeS000G012082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G012082P07AtanIndex_exact : atIdx q11EdgeS000G012082P07AtanReduced = q11EdgeS000G012082P07AtanIndex := by
  have hBridge1 : q11EdgeS000G012082P07AtanReduced = N3.frac (3430589603125000000) (200200434244073492507) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (200200434244073492507 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200200434244073492506 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (3430589603125000000 : Int) * 8 < (1 : Int) * 200200434244073492507 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 172755717419073492506 rfl
  have hBridge13 : q11EdgeS000G012082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G012082P07AtanIndex]
theorem q11EdgeS000G012082P07AtanRatio_exact : (q11EdgeS000G012082P07AtanReduced - (q11EdgeS000G012082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS000G012082P07AtanReduced * ((q11EdgeS000G012082P07AtanIndex : Rat) / 4)) = q11EdgeS000G012082P07AtanRatio := by
  have hBridge1 : q11EdgeS000G012082P07AtanReduced = N3.frac (3430589603125000000) (200200434244073492507) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G012082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G012082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G012082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G012082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (200200434244073492507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (200200434244073492507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3430589603125000000 : Int) * 1 - (0 : Int) * 200200434244073492507) * (200200434244073492507 : Int) = (3430589603125000000 : Int) * 200200434244073492507 * 1 := rfl
  have hBridge16 : (q11EdgeS000G012082P07AtanReduced - ((q11EdgeS000G012082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (3430589603125000000) (200200434244073492507) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (200200434244073492507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3430589603125000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 200200434244073492507 * 1 := rfl
  have hBridge22 : (q11EdgeS000G012082P07AtanReduced * ((q11EdgeS000G012082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G012082P07AtanReduced * ((q11EdgeS000G012082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (200200434244073492507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (200200434244073492507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (3430589603125000000 : Int) * 1 * (200200434244073492507 : Int) = (3430589603125000000 : Int) * 200200434244073492507 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G012082P07AtanReduced - ((q11EdgeS000G012082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G012082P07AtanReduced * ((q11EdgeS000G012082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3430589603125000000) (200200434244073492507) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G012082P07AtanRatio = N3.frac (3430589603125000000) (200200434244073492507) := rfl
  have hInt35 : (200200434244073492507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (200200434244073492507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3430589603125000000 : Int) * 200200434244073492507 = (3430589603125000000 : Int) * 200200434244073492507 := rfl
  have hBridge38 : ((q11EdgeS000G012082P07AtanReduced - ((q11EdgeS000G012082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G012082P07AtanReduced * ((q11EdgeS000G012082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G012082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G012082P07AtanDown_exact : rdn q11EdgeS000G012082P07AtanRatio = q11EdgeS000G012082P07AtanDown := by
  have hBridge1 : q11EdgeS000G012082P07AtanRatio = N3.frac (3430589603125000000) (200200434244073492507) := rfl
  have hInt2 : 0 < (200200434244073492507 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (18840983901 : Int) * 200200434244073492507 ≤ (3430589603125000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 197592789414768870193 rfl
  have hInt4 : (3430589603125000000 : Int) * 1099511627776 < ((18840983901 : Int)+1) * 200200434244073492507 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2607644829304622313 rfl
  have hBridge5 : (rdn q11EdgeS000G012082P07AtanRatio) = N3.frac (18840983901) 1099511627776 := root129_rdn_cert (18840983901 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G012082P07AtanDown = N3.frac (18840983901) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (18840983901 : Int) * 1099511627776 = (18840983901 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G012082P07AtanRatio) = q11EdgeS000G012082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G012082P07AtanUp_exact : rup q11EdgeS000G012082P07AtanRatio = q11EdgeS000G012082P07AtanUp := by
  have hBridge1 : q11EdgeS000G012082P07AtanRatio = N3.frac (3430589603125000000) (200200434244073492507) := rfl
  have hInt2 : 0 < (200200434244073492507 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((18840983902 : Int)-1) * 200200434244073492507 < (3430589603125000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197592789414768870192 rfl
  have hInt4 : (3430589603125000000 : Int) * 1099511627776 ≤ (18840983902 : Int) * 200200434244073492507 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2607644829304622314 rfl
  have hBridge5 : (rup q11EdgeS000G012082P07AtanRatio) = N3.frac (18840983902) 1099511627776 := root129_rup_cert (18840983902 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G012082P07AtanUp = N3.frac (9420491951) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (18840983902 : Int) * 549755813888 = (9420491951 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G012082P07AtanRatio) = q11EdgeS000G012082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G012082P07AtanH0 : Rat := ((994068912943440894316904630172148957317317577558060195232212881609679141784637003803812794917202752257227430414829537879717 : Rat) / (385 * 2 ^ 400))
def q11EdgeS000G012082P07AtanH1 : Rat := ((822210155988062877315639355414008489367292896699807598555026319885723701985790441502899073439633929 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS000G012082P07AtanH2 : Rat := ((136018696076347978635970001718264399229013928008002364055708404723857878677 : Rat) / (385 * 2 ^ 240))
def q11EdgeS000G012082P07AtanH3 : Rat := ((16072847295564146510008070007460948198228029061815 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G012082P07AtanH4 : Rat := ((13294989171691701251167727 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G012082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G012082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G012082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G012082P07AtanP1 : Rat := ((354982674357741177801 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G012082P07AtanP2 : Rat := ((126012699094174115919395590042446695195601 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G012082P07AtanP3 : Rat := ((44732324927487236882485869063447983724827624340108349814053401 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G012082P07AtanP4 : Rat := ((15879200332998870054752573609092223150044740773137660883851215532208257015649751201 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G012082P07AtanP5 : Rat := ((5636841000870273160679642167926723126960186571411758140682702054672680705632295443961554757938354289001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G012082P07AtanP6 : Rat := ((2000980893418296032416790220643919322463299478359800660712360113500982078899326588626395007716392525136966086572837679666801 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G012082P07AtanH6_exact : hsum (-q11EdgeS000G012082P07AtanDown ^ 2) 6 0 = q11EdgeS000G012082P07AtanH6 := by
  have hBridge1 : q11EdgeS000G012082P07AtanDown = N3.frac (18840983901) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18840983901 : Int) * (18840983901 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (354982674357741177801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G012082P07AtanDown * q11EdgeS000G012082P07AtanDown) = N3.frac (354982674357741177801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P07AtanDown ^ 2) = (q11EdgeS000G012082P07AtanDown * q11EdgeS000G012082P07AtanDown) := pow_two q11EdgeS000G012082P07AtanDown
  have hBridge8 : (q11EdgeS000G012082P07AtanDown ^ 2) = N3.frac (354982674357741177801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082P07AtanDown ^ 2)) = N3.frac (-354982674357741177801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (354982674357741177801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G012082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G012082P07AtanH5_exact : hsum (-q11EdgeS000G012082P07AtanDown ^ 2) 5 1 = q11EdgeS000G012082P07AtanH5 := by
  have hBridge1 : q11EdgeS000G012082P07AtanDown = N3.frac (18840983901) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18840983901 : Int) * (18840983901 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (354982674357741177801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G012082P07AtanDown * q11EdgeS000G012082P07AtanDown) = N3.frac (354982674357741177801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P07AtanDown ^ 2) = (q11EdgeS000G012082P07AtanDown * q11EdgeS000G012082P07AtanDown) := pow_two q11EdgeS000G012082P07AtanDown
  have hBridge8 : (q11EdgeS000G012082P07AtanDown ^ 2) = N3.frac (354982674357741177801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082P07AtanDown ^ 2)) = N3.frac (-354982674357741177801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (354982674357741177801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G012082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-354982674357741177801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G012082P07AtanDown ^ 2)) * q11EdgeS000G012082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G012082P07AtanDown ^ 2)) * q11EdgeS000G012082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G012082P07AtanDown ^ 2)) * q11EdgeS000G012082P07AtanH6)) = q11EdgeS000G012082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G012082P07AtanDown ^ 2) 5 0 q11EdgeS000G012082P07AtanH6 q11EdgeS000G012082P07AtanH5 q11EdgeS000G012082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d08f31ed39ee5037 : q11EdgeS000G012082P07AtanH4 = N3.frac (13294989171691701251167727) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G012082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P07AtanH4_exact : hsum (-q11EdgeS000G012082P07AtanDown ^ 2) 4 2 = q11EdgeS000G012082P07AtanH4 := by
  have hBridge1 : q11EdgeS000G012082P07AtanDown = N3.frac (18840983901) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18840983901 : Int) * (18840983901 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (354982674357741177801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G012082P07AtanDown * q11EdgeS000G012082P07AtanDown) = N3.frac (354982674357741177801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P07AtanDown ^ 2) = (q11EdgeS000G012082P07AtanDown * q11EdgeS000G012082P07AtanDown) := pow_two q11EdgeS000G012082P07AtanDown
  have hBridge8 : (q11EdgeS000G012082P07AtanDown ^ 2) = N3.frac (354982674357741177801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082P07AtanDown ^ 2)) = N3.frac (-354982674357741177801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (354982674357741177801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082P07AtanH4 = N3.frac (13294989171691701251167727) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d08f31ed39ee5037
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G012082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-354982674357741177801 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-354982674357741177801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G012082P07AtanDown ^ 2)) * q11EdgeS000G012082P07AtanH5) = N3.frac (-354982674357741177801) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-354982674357741177801 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13294989171691701251167727 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G012082P07AtanDown ^ 2)) * q11EdgeS000G012082P07AtanH5)) = N3.frac (13294989171691701251167727) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13294989171691701251167727 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13294989171691701251167727 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G012082P07AtanDown ^ 2)) * q11EdgeS000G012082P07AtanH5)) = q11EdgeS000G012082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G012082P07AtanDown ^ 2) 4 1 q11EdgeS000G012082P07AtanH5 q11EdgeS000G012082P07AtanH4 q11EdgeS000G012082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_78c5c8249a9dd396 : q11EdgeS000G012082P07AtanH3 = N3.frac (16072847295564146510008070007460948198228029061815) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G012082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P07AtanH3_exact : hsum (-q11EdgeS000G012082P07AtanDown ^ 2) 3 3 = q11EdgeS000G012082P07AtanH3 := by
  have hBridge1 : q11EdgeS000G012082P07AtanDown = N3.frac (18840983901) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18840983901 : Int) * (18840983901 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (354982674357741177801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G012082P07AtanDown * q11EdgeS000G012082P07AtanDown) = N3.frac (354982674357741177801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P07AtanDown ^ 2) = (q11EdgeS000G012082P07AtanDown * q11EdgeS000G012082P07AtanDown) := pow_two q11EdgeS000G012082P07AtanDown
  have hBridge8 : (q11EdgeS000G012082P07AtanDown ^ 2) = N3.frac (354982674357741177801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082P07AtanDown ^ 2)) = N3.frac (-354982674357741177801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (354982674357741177801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082P07AtanH3 = N3.frac (16072847295564146510008070007460948198228029061815) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_78c5c8249a9dd396
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G012082P07AtanH4 = N3.frac (13294989171691701251167727) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d08f31ed39ee5037
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-354982674357741177801 : Int) * (13294989171691701251167727 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-524387867969370033209021774023573998175558703 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G012082P07AtanDown ^ 2)) * q11EdgeS000G012082P07AtanH4) = N3.frac (-524387867969370033209021774023573998175558703) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-524387867969370033209021774023573998175558703 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16072847295564146510008070007460948198228029061815 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G012082P07AtanDown ^ 2)) * q11EdgeS000G012082P07AtanH4)) = N3.frac (16072847295564146510008070007460948198228029061815) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16072847295564146510008070007460948198228029061815 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16072847295564146510008070007460948198228029061815 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G012082P07AtanDown ^ 2)) * q11EdgeS000G012082P07AtanH4)) = q11EdgeS000G012082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G012082P07AtanDown ^ 2) 3 2 q11EdgeS000G012082P07AtanH4 q11EdgeS000G012082P07AtanH3 q11EdgeS000G012082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7f7f3887c836c53f : q11EdgeS000G012082P07AtanH2 = N3.frac (136018696076347978635970001718264399229013928008002364055708404723857878677) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G012082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P07AtanH2_exact : hsum (-q11EdgeS000G012082P07AtanDown ^ 2) 2 4 = q11EdgeS000G012082P07AtanH2 := by
  have hBridge1 : q11EdgeS000G012082P07AtanDown = N3.frac (18840983901) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18840983901 : Int) * (18840983901 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (354982674357741177801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G012082P07AtanDown * q11EdgeS000G012082P07AtanDown) = N3.frac (354982674357741177801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P07AtanDown ^ 2) = (q11EdgeS000G012082P07AtanDown * q11EdgeS000G012082P07AtanDown) := pow_two q11EdgeS000G012082P07AtanDown
  have hBridge8 : (q11EdgeS000G012082P07AtanDown ^ 2) = N3.frac (354982674357741177801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082P07AtanDown ^ 2)) = N3.frac (-354982674357741177801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (354982674357741177801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082P07AtanH2 = N3.frac (136018696076347978635970001718264399229013928008002364055708404723857878677) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7f7f3887c836c53f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G012082P07AtanH3 = N3.frac (16072847295564146510008070007460948198228029061815) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_78c5c8249a9dd396
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-354982674357741177801 : Int) * (16072847295564146510008070007460948198228029061815 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-5705582317522948388781167788065297940466410284059143931054555134768815 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G012082P07AtanDown ^ 2)) * q11EdgeS000G012082P07AtanH3) = N3.frac (-5705582317522948388781167788065297940466410284059143931054555134768815) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-5705582317522948388781167788065297940466410284059143931054555134768815 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136018696076347978635970001718264399229013928008002364055708404723857878677 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G012082P07AtanDown ^ 2)) * q11EdgeS000G012082P07AtanH3)) = N3.frac (136018696076347978635970001718264399229013928008002364055708404723857878677) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136018696076347978635970001718264399229013928008002364055708404723857878677 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136018696076347978635970001718264399229013928008002364055708404723857878677 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G012082P07AtanDown ^ 2)) * q11EdgeS000G012082P07AtanH3)) = q11EdgeS000G012082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G012082P07AtanDown ^ 2) 2 3 q11EdgeS000G012082P07AtanH3 q11EdgeS000G012082P07AtanH2 q11EdgeS000G012082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b0d47e436f9b986d : q11EdgeS000G012082P07AtanH1 = N3.frac (822210155988062877315639355414008489367292896699807598555026319885723701985790441502899073439633929) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G012082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P07AtanH1_exact : hsum (-q11EdgeS000G012082P07AtanDown ^ 2) 1 5 = q11EdgeS000G012082P07AtanH1 := by
  have hBridge1 : q11EdgeS000G012082P07AtanDown = N3.frac (18840983901) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18840983901 : Int) * (18840983901 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (354982674357741177801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G012082P07AtanDown * q11EdgeS000G012082P07AtanDown) = N3.frac (354982674357741177801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P07AtanDown ^ 2) = (q11EdgeS000G012082P07AtanDown * q11EdgeS000G012082P07AtanDown) := pow_two q11EdgeS000G012082P07AtanDown
  have hBridge8 : (q11EdgeS000G012082P07AtanDown ^ 2) = N3.frac (354982674357741177801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082P07AtanDown ^ 2)) = N3.frac (-354982674357741177801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (354982674357741177801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082P07AtanH1 = N3.frac (822210155988062877315639355414008489367292896699807598555026319885723701985790441502899073439633929) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b0d47e436f9b986d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G012082P07AtanH2 = N3.frac (136018696076347978635970001718264399229013928008002364055708404723857878677) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7f7f3887c836c53f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-354982674357741177801 : Int) * (136018696076347978635970001718264399229013928008002364055708404723857878677 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-48284280495834802148000487089691584916114802501239291528233041943630813252056751980443343649277 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G012082P07AtanDown ^ 2)) * q11EdgeS000G012082P07AtanH2) = N3.frac (-48284280495834802148000487089691584916114802501239291528233041943630813252056751980443343649277) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-48284280495834802148000487089691584916114802501239291528233041943630813252056751980443343649277 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822210155988062877315639355414008489367292896699807598555026319885723701985790441502899073439633929 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G012082P07AtanDown ^ 2)) * q11EdgeS000G012082P07AtanH2)) = N3.frac (822210155988062877315639355414008489367292896699807598555026319885723701985790441502899073439633929) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822210155988062877315639355414008489367292896699807598555026319885723701985790441502899073439633929 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822210155988062877315639355414008489367292896699807598555026319885723701985790441502899073439633929 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G012082P07AtanDown ^ 2)) * q11EdgeS000G012082P07AtanH2)) = q11EdgeS000G012082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G012082P07AtanDown ^ 2) 1 4 q11EdgeS000G012082P07AtanH2 q11EdgeS000G012082P07AtanH1 q11EdgeS000G012082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3baac44284bff858 : q11EdgeS000G012082P07AtanH0 = N3.frac (994068912943440894316904630172148957317317577558060195232212881609679141784637003803812794917202752257227430414829537879717) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G012082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P07AtanH0_exact : hsum (-q11EdgeS000G012082P07AtanDown ^ 2) 0 6 = q11EdgeS000G012082P07AtanH0 := by
  have hBridge1 : q11EdgeS000G012082P07AtanDown = N3.frac (18840983901) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18840983901 : Int) * (18840983901 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (354982674357741177801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G012082P07AtanDown * q11EdgeS000G012082P07AtanDown) = N3.frac (354982674357741177801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P07AtanDown ^ 2) = (q11EdgeS000G012082P07AtanDown * q11EdgeS000G012082P07AtanDown) := pow_two q11EdgeS000G012082P07AtanDown
  have hBridge8 : (q11EdgeS000G012082P07AtanDown ^ 2) = N3.frac (354982674357741177801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082P07AtanDown ^ 2)) = N3.frac (-354982674357741177801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (354982674357741177801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082P07AtanH0 = N3.frac (994068912943440894316904630172148957317317577558060195232212881609679141784637003803812794917202752257227430414829537879717) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3baac44284bff858
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G012082P07AtanH1 = N3.frac (822210155988062877315639355414008489367292896699807598555026319885723701985790441502899073439633929) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b0d47e436f9b986d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-354982674357741177801 : Int) * (822210155988062877315639355414008489367292896699807598555026319885723701985790441502899073439633929 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-97290120018912700624251049010614299619152681190857207590970658470192691846856128600666095650312845595290794678247070043 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G012082P07AtanDown ^ 2)) * q11EdgeS000G012082P07AtanH1) = N3.frac (-97290120018912700624251049010614299619152681190857207590970658470192691846856128600666095650312845595290794678247070043) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-97290120018912700624251049010614299619152681190857207590970658470192691846856128600666095650312845595290794678247070043 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (994068912943440894316904630172148957317317577558060195232212881609679141784637003803812794917202752257227430414829537879717 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G012082P07AtanDown ^ 2)) * q11EdgeS000G012082P07AtanH1)) = N3.frac (994068912943440894316904630172148957317317577558060195232212881609679141784637003803812794917202752257227430414829537879717) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (994068912943440894316904630172148957317317577558060195232212881609679141784637003803812794917202752257227430414829537879717 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (994068912943440894316904630172148957317317577558060195232212881609679141784637003803812794917202752257227430414829537879717 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G012082P07AtanDown ^ 2)) * q11EdgeS000G012082P07AtanH1)) = q11EdgeS000G012082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G012082P07AtanDown ^ 2) 0 5 q11EdgeS000G012082P07AtanH1 q11EdgeS000G012082P07AtanH0 q11EdgeS000G012082P07AtanH1_exact hBridge33
theorem q11EdgeS000G012082P07AtanP0_exact : (q11EdgeS000G012082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G012082P07AtanP0 := by
  have hBridge1 : q11EdgeS000G012082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G012082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d6d9bd711136b606 : q11EdgeS000G012082P07AtanP1 = N3.frac (354982674357741177801) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G012082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P07AtanP1_exact : (q11EdgeS000G012082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G012082P07AtanP1 := by
  have hBridge1 : q11EdgeS000G012082P07AtanP1 = N3.frac (354982674357741177801) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d6d9bd711136b606
  have hBridge2 : q11EdgeS000G012082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G012082P07AtanDown = N3.frac (18840983901) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18840983901 : Int) * (18840983901 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (354982674357741177801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G012082P07AtanDown * q11EdgeS000G012082P07AtanDown) = N3.frac (354982674357741177801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P07AtanDown ^ 2) = (q11EdgeS000G012082P07AtanDown * q11EdgeS000G012082P07AtanDown) := pow_two q11EdgeS000G012082P07AtanDown
  have hBridge10 : (q11EdgeS000G012082P07AtanDown ^ 2) = N3.frac (354982674357741177801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (354982674357741177801 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (354982674357741177801 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082P07AtanP0 * (q11EdgeS000G012082P07AtanDown ^ 2)) = N3.frac (354982674357741177801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (354982674357741177801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (354982674357741177801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G012082P07AtanP0 * (q11EdgeS000G012082P07AtanDown ^ 2)) = q11EdgeS000G012082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P07AtanDown ^ 2) 0 q11EdgeS000G012082P07AtanP0 q11EdgeS000G012082P07AtanP1 q11EdgeS000G012082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_456008669fb3e7cc : q11EdgeS000G012082P07AtanP2 = N3.frac (126012699094174115919395590042446695195601) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G012082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P07AtanP2_exact : (q11EdgeS000G012082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G012082P07AtanP2 := by
  have hBridge1 : q11EdgeS000G012082P07AtanP2 = N3.frac (126012699094174115919395590042446695195601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_456008669fb3e7cc
  have hBridge2 : q11EdgeS000G012082P07AtanP1 = N3.frac (354982674357741177801) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d6d9bd711136b606
  have hBridge3 : q11EdgeS000G012082P07AtanDown = N3.frac (18840983901) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18840983901 : Int) * (18840983901 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (354982674357741177801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G012082P07AtanDown * q11EdgeS000G012082P07AtanDown) = N3.frac (354982674357741177801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P07AtanDown ^ 2) = (q11EdgeS000G012082P07AtanDown * q11EdgeS000G012082P07AtanDown) := pow_two q11EdgeS000G012082P07AtanDown
  have hBridge10 : (q11EdgeS000G012082P07AtanDown ^ 2) = N3.frac (354982674357741177801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (354982674357741177801 : Int) * (354982674357741177801 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (126012699094174115919395590042446695195601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082P07AtanP1 * (q11EdgeS000G012082P07AtanDown ^ 2)) = N3.frac (126012699094174115919395590042446695195601) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (126012699094174115919395590042446695195601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (126012699094174115919395590042446695195601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G012082P07AtanP1 * (q11EdgeS000G012082P07AtanDown ^ 2)) = q11EdgeS000G012082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P07AtanDown ^ 2) 1 q11EdgeS000G012082P07AtanP1 q11EdgeS000G012082P07AtanP2 q11EdgeS000G012082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_68b81fc6eefdd0c3 : q11EdgeS000G012082P07AtanP3 = N3.frac (44732324927487236882485869063447983724827624340108349814053401) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G012082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P07AtanP3_exact : (q11EdgeS000G012082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G012082P07AtanP3 := by
  have hBridge1 : q11EdgeS000G012082P07AtanP3 = N3.frac (44732324927487236882485869063447983724827624340108349814053401) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_68b81fc6eefdd0c3
  have hBridge2 : q11EdgeS000G012082P07AtanP2 = N3.frac (126012699094174115919395590042446695195601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_456008669fb3e7cc
  have hBridge3 : q11EdgeS000G012082P07AtanDown = N3.frac (18840983901) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18840983901 : Int) * (18840983901 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (354982674357741177801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G012082P07AtanDown * q11EdgeS000G012082P07AtanDown) = N3.frac (354982674357741177801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P07AtanDown ^ 2) = (q11EdgeS000G012082P07AtanDown * q11EdgeS000G012082P07AtanDown) := pow_two q11EdgeS000G012082P07AtanDown
  have hBridge10 : (q11EdgeS000G012082P07AtanDown ^ 2) = N3.frac (354982674357741177801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (126012699094174115919395590042446695195601 : Int) * (354982674357741177801 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (44732324927487236882485869063447983724827624340108349814053401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082P07AtanP2 * (q11EdgeS000G012082P07AtanDown ^ 2)) = N3.frac (44732324927487236882485869063447983724827624340108349814053401) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (44732324927487236882485869063447983724827624340108349814053401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (44732324927487236882485869063447983724827624340108349814053401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G012082P07AtanP2 * (q11EdgeS000G012082P07AtanDown ^ 2)) = q11EdgeS000G012082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P07AtanDown ^ 2) 2 q11EdgeS000G012082P07AtanP2 q11EdgeS000G012082P07AtanP3 q11EdgeS000G012082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ee742599040e19c6 : q11EdgeS000G012082P07AtanP4 = N3.frac (15879200332998870054752573609092223150044740773137660883851215532208257015649751201) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G012082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P07AtanP4_exact : (q11EdgeS000G012082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G012082P07AtanP4 := by
  have hBridge1 : q11EdgeS000G012082P07AtanP4 = N3.frac (15879200332998870054752573609092223150044740773137660883851215532208257015649751201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ee742599040e19c6
  have hBridge2 : q11EdgeS000G012082P07AtanP3 = N3.frac (44732324927487236882485869063447983724827624340108349814053401) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_68b81fc6eefdd0c3
  have hBridge3 : q11EdgeS000G012082P07AtanDown = N3.frac (18840983901) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18840983901 : Int) * (18840983901 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (354982674357741177801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G012082P07AtanDown * q11EdgeS000G012082P07AtanDown) = N3.frac (354982674357741177801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P07AtanDown ^ 2) = (q11EdgeS000G012082P07AtanDown * q11EdgeS000G012082P07AtanDown) := pow_two q11EdgeS000G012082P07AtanDown
  have hBridge10 : (q11EdgeS000G012082P07AtanDown ^ 2) = N3.frac (354982674357741177801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (44732324927487236882485869063447983724827624340108349814053401 : Int) * (354982674357741177801 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (15879200332998870054752573609092223150044740773137660883851215532208257015649751201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082P07AtanP3 * (q11EdgeS000G012082P07AtanDown ^ 2)) = N3.frac (15879200332998870054752573609092223150044740773137660883851215532208257015649751201) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15879200332998870054752573609092223150044740773137660883851215532208257015649751201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (15879200332998870054752573609092223150044740773137660883851215532208257015649751201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G012082P07AtanP3 * (q11EdgeS000G012082P07AtanDown ^ 2)) = q11EdgeS000G012082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P07AtanDown ^ 2) 3 q11EdgeS000G012082P07AtanP3 q11EdgeS000G012082P07AtanP4 q11EdgeS000G012082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6abdf6aec87ed3a5 : q11EdgeS000G012082P07AtanP5 = N3.frac (5636841000870273160679642167926723126960186571411758140682702054672680705632295443961554757938354289001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G012082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P07AtanP5_exact : (q11EdgeS000G012082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G012082P07AtanP5 := by
  have hBridge1 : q11EdgeS000G012082P07AtanP5 = N3.frac (5636841000870273160679642167926723126960186571411758140682702054672680705632295443961554757938354289001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6abdf6aec87ed3a5
  have hBridge2 : q11EdgeS000G012082P07AtanP4 = N3.frac (15879200332998870054752573609092223150044740773137660883851215532208257015649751201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ee742599040e19c6
  have hBridge3 : q11EdgeS000G012082P07AtanDown = N3.frac (18840983901) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18840983901 : Int) * (18840983901 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (354982674357741177801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G012082P07AtanDown * q11EdgeS000G012082P07AtanDown) = N3.frac (354982674357741177801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P07AtanDown ^ 2) = (q11EdgeS000G012082P07AtanDown * q11EdgeS000G012082P07AtanDown) := pow_two q11EdgeS000G012082P07AtanDown
  have hBridge10 : (q11EdgeS000G012082P07AtanDown ^ 2) = N3.frac (354982674357741177801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15879200332998870054752573609092223150044740773137660883851215532208257015649751201 : Int) * (354982674357741177801 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (5636841000870273160679642167926723126960186571411758140682702054672680705632295443961554757938354289001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082P07AtanP4 * (q11EdgeS000G012082P07AtanDown ^ 2)) = N3.frac (5636841000870273160679642167926723126960186571411758140682702054672680705632295443961554757938354289001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5636841000870273160679642167926723126960186571411758140682702054672680705632295443961554757938354289001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (5636841000870273160679642167926723126960186571411758140682702054672680705632295443961554757938354289001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G012082P07AtanP4 * (q11EdgeS000G012082P07AtanDown ^ 2)) = q11EdgeS000G012082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P07AtanDown ^ 2) 4 q11EdgeS000G012082P07AtanP4 q11EdgeS000G012082P07AtanP5 q11EdgeS000G012082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9256b76ef8cac8b1 : q11EdgeS000G012082P07AtanP6 = N3.frac (2000980893418296032416790220643919322463299478359800660712360113500982078899326588626395007716392525136966086572837679666801) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G012082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P07AtanP6_exact : (q11EdgeS000G012082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G012082P07AtanP6 := by
  have hBridge1 : q11EdgeS000G012082P07AtanP6 = N3.frac (2000980893418296032416790220643919322463299478359800660712360113500982078899326588626395007716392525136966086572837679666801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9256b76ef8cac8b1
  have hBridge2 : q11EdgeS000G012082P07AtanP5 = N3.frac (5636841000870273160679642167926723126960186571411758140682702054672680705632295443961554757938354289001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6abdf6aec87ed3a5
  have hBridge3 : q11EdgeS000G012082P07AtanDown = N3.frac (18840983901) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18840983901 : Int) * (18840983901 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (354982674357741177801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G012082P07AtanDown * q11EdgeS000G012082P07AtanDown) = N3.frac (354982674357741177801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P07AtanDown ^ 2) = (q11EdgeS000G012082P07AtanDown * q11EdgeS000G012082P07AtanDown) := pow_two q11EdgeS000G012082P07AtanDown
  have hBridge10 : (q11EdgeS000G012082P07AtanDown ^ 2) = N3.frac (354982674357741177801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5636841000870273160679642167926723126960186571411758140682702054672680705632295443961554757938354289001 : Int) * (354982674357741177801 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2000980893418296032416790220643919322463299478359800660712360113500982078899326588626395007716392525136966086572837679666801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082P07AtanP5 * (q11EdgeS000G012082P07AtanDown ^ 2)) = N3.frac (2000980893418296032416790220643919322463299478359800660712360113500982078899326588626395007716392525136966086572837679666801) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2000980893418296032416790220643919322463299478359800660712360113500982078899326588626395007716392525136966086572837679666801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2000980893418296032416790220643919322463299478359800660712360113500982078899326588626395007716392525136966086572837679666801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G012082P07AtanP5 * (q11EdgeS000G012082P07AtanDown ^ 2)) = q11EdgeS000G012082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P07AtanDown ^ 2) 5 q11EdgeS000G012082P07AtanP5 q11EdgeS000G012082P07AtanP6 q11EdgeS000G012082P07AtanP5_exact hBridge19
def q11EdgeS000G012082P07AtanSeries : QI := ⟨((294349346821358876942901526884161119318264993291572795764562578177318444164484161433791536721250103893073170273786490935935481090470639984553693078967672913011 : Rat) / (5005 * 2 ^ 520)), ((294349346836983228437262097347801322541932115679219849136392975654282566148052366056453907282746334366429106981135344244399846021272325494208127009293236683661 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G012082P07AtanShifted : QI := ⟨((294349346821358876942901526884161119318264993291572795764562578177318444164484161433791536721250103893073170273786490935935481090470639984553693078967672913011 : Rat) / (5005 * 2 ^ 520)), ((294349346836983228437262097347801322541932115679219849136392975654282566148052366056453907282746334366429106981135344244399846021272325494208127009293236683661 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G012082P07AtanPositive : QI := ⟨((509082909056534430678681260518382747694343949173613356656837157416538914479851841198283578526409687011352272949526108561713762249644787019704435782917536219594827083864312423 : Rat) / (95462799072265625 * 2 ^ 520)), ((509082909056832441534933098271412083808891262027162417211397136028866628082272961434789496640952827457548628086609644775161672272897037495508648788082102608227693610067326361 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS000G012082P07AtanValue : QI := ⟨((854134843037 : Rat) / 549755813888), ((427067421519 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_487eee410735da16 : q11EdgeS000G012082P07AtanSeries.lo = N3.frac (294349346821358876942901526884161119318264993291572795764562578177318444164484161433791536721250103893073170273786490935935481090470639984553693078967672913011) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G012082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_74264257d0e9d4ab : q11EdgeS000G012082P07AtanSeries.hi = N3.frac (294349346836983228437262097347801322541932115679219849136392975654282566148052366056453907282746334366429106981135344244399846021272325494208127009293236683661) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G012082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P07AtanSeries_exact : atser q11EdgeS000G012082P07AtanRatio = q11EdgeS000G012082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G012082P07AtanRatio q11EdgeS000G012082P07AtanDown q11EdgeS000G012082P07AtanUp q11EdgeS000G012082P07AtanH0 q11EdgeS000G012082P07AtanP6 q11EdgeS000G012082P07AtanSeries
    q11EdgeS000G012082P07AtanDown_exact q11EdgeS000G012082P07AtanUp_exact q11EdgeS000G012082P07AtanH0_exact q11EdgeS000G012082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082P07AtanDown = N3.frac (18840983901) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G012082P07AtanUp = N3.frac (9420491951) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G012082P07AtanH0 = N3.frac (994068912943440894316904630172148957317317577558060195232212881609679141784637003803812794917202752257227430414829537879717) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3baac44284bff858
  have hBridge7 : q11EdgeS000G012082P07AtanP6 = N3.frac (2000980893418296032416790220643919322463299478359800660712360113500982078899326588626395007716392525136966086572837679666801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9256b76ef8cac8b1
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (18840983901 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18840983901 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G012082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (18840983901 : Int) * (994068912943440894316904630172148957317317577558060195232212881609679141784637003803812794917202752257227430414829537879717 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (18729236385251940413369842529225817363389516627275731031159039859012783676139842197796512631452831683231313427341401074851017671436017 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G012082P07AtanDown * q11EdgeS000G012082P07AtanH0) = N3.frac (18729236385251940413369842529225817363389516627275731031159039859012783676139842197796512631452831683231313427341401074851017671436017) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (18840983901 : Int) * (2000980893418296032416790220643919322463299478359800660712360113500982078899326588626395007716392525136966086572837679666801 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (37700448799102712405616918669246321808073853135118702134050740090186536096231724056051158044051322339902315857101806986488392685170701 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G012082P07AtanDown * q11EdgeS000G012082P07AtanP6) = N3.frac (37700448799102712405616918669246321808073853135118702134050740090186536096231724056051158044051322339902315857101806986488392685170701) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (37700448799102712405616918669246321808073853135118702134050740090186536096231724056051158044051322339902315857101806986488392685170701 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (37700448799102712405616918669246321808073853135118702134050740090186536096231724056051158044051322339902315857101806986488392685170701 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G012082P07AtanDown * q11EdgeS000G012082P07AtanP6) / (13 : Rat)) = N3.frac (37700448799102712405616918669246321808073853135118702134050740090186536096231724056051158044051322339902315857101806986488392685170701) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((18729236385251940413369842529225817363389516627275731031159039859012783676139842197796512631452831683231313427341401074851017671436017 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (37700448799102712405616918669246321808073853135118702134050740090186536096231724056051158044051322339902315857101806986488392685170701 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (294349346821358876942901526884161119318264993291572795764562578177318444164484161433791536721250103893073170273786490935935481090470639984553693078967672913011 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G012082P07AtanDown * q11EdgeS000G012082P07AtanH0) - ((q11EdgeS000G012082P07AtanDown * q11EdgeS000G012082P07AtanP6) / (13 : Rat))) = N3.frac (294349346821358876942901526884161119318264993291572795764562578177318444164484161433791536721250103893073170273786490935935481090470639984553693078967672913011) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((18729236385251940413369842529225817363389516627275731031159039859012783676139842197796512631452831683231313427341401074851017671436017 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (37700448799102712405616918669246321808073853135118702134050740090186536096231724056051158044051322339902315857101806986488392685170701 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (294349346821358876942930556229736428406817318318948115432354795044232485565127380503660980354044202320596329665480410454137205873680608375933289141335254352781 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G012082P07AtanDown * q11EdgeS000G012082P07AtanH0) + ((q11EdgeS000G012082P07AtanDown * q11EdgeS000G012082P07AtanP6) / (13 : Rat))) = N3.frac (294349346821358876942930556229736428406817318318948115432354795044232485565127380503660980354044202320596329665480410454137205873680608375933289141335254352781) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((9420491951 : Int) * 1099511627776 - (18840983901 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G012082P07AtanUp - q11EdgeS000G012082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((294349346821358876942930556229736428406817318318948115432354795044232485565127380503660980354044202320596329665480410454137205873680608375933289141335254352781 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (294349346836983228437262097347801322541932115679219849136392975654282566148052366056453907282746334366429106981135344244399846021272325494208127009293236683661 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G012082P07AtanDown * q11EdgeS000G012082P07AtanH0) + ((q11EdgeS000G012082P07AtanDown * q11EdgeS000G012082P07AtanP6) / (13 : Rat))) + (q11EdgeS000G012082P07AtanUp - q11EdgeS000G012082P07AtanDown)) = N3.frac (294349346836983228437262097347801322541932115679219849136392975654282566148052366056453907282746334366429106981135344244399846021272325494208127009293236683661) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G012082P07AtanSeries.lo = N3.frac (294349346821358876942901526884161119318264993291572795764562578177318444164484161433791536721250103893073170273786490935935481090470639984553693078967672913011) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_487eee410735da16
  have hBridge52 : q11EdgeS000G012082P07AtanSeries.hi = N3.frac (294349346836983228437262097347801322541932115679219849136392975654282566148052366056453907282746334366429106981135344244399846021272325494208127009293236683661) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_74264257d0e9d4ab
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (294349346821358876942901526884161119318264993291572795764562578177318444164484161433791536721250103893073170273786490935935481090470639984553693078967672913011 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (294349346821358876942901526884161119318264993291572795764562578177318444164484161433791536721250103893073170273786490935935481090470639984553693078967672913011 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G012082P07AtanDown * q11EdgeS000G012082P07AtanH0) - ((q11EdgeS000G012082P07AtanDown * q11EdgeS000G012082P07AtanP6) / (13 : Rat))) = q11EdgeS000G012082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (294349346836983228437262097347801322541932115679219849136392975654282566148052366056453907282746334366429106981135344244399846021272325494208127009293236683661 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (294349346836983228437262097347801322541932115679219849136392975654282566148052366056453907282746334366429106981135344244399846021272325494208127009293236683661 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G012082P07AtanDown * q11EdgeS000G012082P07AtanH0) + ((q11EdgeS000G012082P07AtanDown * q11EdgeS000G012082P07AtanP6) / (13 : Rat))) + (q11EdgeS000G012082P07AtanUp - q11EdgeS000G012082P07AtanDown)) = q11EdgeS000G012082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c7770a1c7ee20056 : q11EdgeS000G012082P07AtanShifted.lo = N3.frac (294349346821358876942901526884161119318264993291572795764562578177318444164484161433791536721250103893073170273786490935935481090470639984553693078967672913011) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G012082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a21e60df79aeff19 : q11EdgeS000G012082P07AtanShifted.hi = N3.frac (294349346836983228437262097347801322541932115679219849136392975654282566148052366056453907282746334366429106981135344244399846021272325494208127009293236683661) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G012082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P07AtanShifted_exact : atanS q11EdgeS000G012082P07AtanReduced = q11EdgeS000G012082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G012082P07AtanReduced q11EdgeS000G012082P07AtanRatio q11EdgeS000G012082P07AtanIndex q11EdgeS000G012082P07AtanSeries q11EdgeS000G012082P07AtanShifted
    q11EdgeS000G012082P07AtanIndex_exact q11EdgeS000G012082P07AtanRatio_exact q11EdgeS000G012082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082P07AtanSeries.lo = N3.frac (294349346821358876942901526884161119318264993291572795764562578177318444164484161433791536721250103893073170273786490935935481090470639984553693078967672913011) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_487eee410735da16
  have hBridge5 : q11EdgeS000G012082P07AtanSeries.hi = N3.frac (294349346836983228437262097347801322541932115679219849136392975654282566148052366056453907282746334366429106981135344244399846021272325494208127009293236683661) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_74264257d0e9d4ab
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (294349346821358876942901526884161119318264993291572795764562578177318444164484161433791536721250103893073170273786490935935481090470639984553693078967672913011 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (294349346821358876942901526884161119318264993291572795764562578177318444164484161433791536721250103893073170273786490935935481090470639984553693078967672913011 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G012082P07AtanSeries.lo) = N3.frac (294349346821358876942901526884161119318264993291572795764562578177318444164484161433791536721250103893073170273786490935935481090470639984553693078967672913011) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (294349346836983228437262097347801322541932115679219849136392975654282566148052366056453907282746334366429106981135344244399846021272325494208127009293236683661 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (294349346836983228437262097347801322541932115679219849136392975654282566148052366056453907282746334366429106981135344244399846021272325494208127009293236683661 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G012082P07AtanSeries.hi) = N3.frac (294349346836983228437262097347801322541932115679219849136392975654282566148052366056453907282746334366429106981135344244399846021272325494208127009293236683661) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G012082P07AtanShifted.lo = N3.frac (294349346821358876942901526884161119318264993291572795764562578177318444164484161433791536721250103893073170273786490935935481090470639984553693078967672913011) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c7770a1c7ee20056
  have hBridge17 : q11EdgeS000G012082P07AtanShifted.hi = N3.frac (294349346836983228437262097347801322541932115679219849136392975654282566148052366056453907282746334366429106981135344244399846021272325494208127009293236683661) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a21e60df79aeff19
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (294349346821358876942901526884161119318264993291572795764562578177318444164484161433791536721250103893073170273786490935935481090470639984553693078967672913011 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (294349346821358876942901526884161119318264993291572795764562578177318444164484161433791536721250103893073170273786490935935481090470639984553693078967672913011 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G012082P07AtanSeries.lo) = q11EdgeS000G012082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (294349346836983228437262097347801322541932115679219849136392975654282566148052366056453907282746334366429106981135344244399846021272325494208127009293236683661 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (294349346836983228437262097347801322541932115679219849136392975654282566148052366056453907282746334366429106981135344244399846021272325494208127009293236683661 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G012082P07AtanSeries.hi) = q11EdgeS000G012082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G012082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_3f8857ea935c83fc : q11EdgeS000G012082P07AtanPositive.lo = N3.frac (509082909056534430678681260518382747694343949173613356656837157416538914479851841198283578526409687011352272949526108561713762249644787019704435782917536219594827083864312423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G012082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_219e23fd6040dff6 : q11EdgeS000G012082P07AtanPositive.hi = N3.frac (509082909056832441534933098271412083808891262027162417211397136028866628082272961434789496640952827457548628086609644775161672272897037495508648788082102608227693610067326361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G012082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P07AtanPositive_exact : atanP q11EdgeS000G012082P07AtanMagnitude = q11EdgeS000G012082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G012082P07AtanMagnitude q11EdgeS000G012082P07AtanReduced q11EdgeS000G012082P07AtanShifted q11EdgeS000G012082P07AtanPositive
    q11EdgeS000G012082P07AtanReduced_exact q11EdgeS000G012082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082P07AtanMagnitude = N3.frac (200200434244073492507) (3430589603125000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3430589603125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3430589603124999999 rfl
  have hInt7 : (1 : Int) * 3430589603125000000 < (200200434244073492507 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 196769844640948492506 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G012082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G012082P07AtanShifted.lo = N3.frac (294349346821358876942901526884161119318264993291572795764562578177318444164484161433791536721250103893073170273786490935935481090470639984553693078967672913011) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c7770a1c7ee20056
  have hBridge24 : q11EdgeS000G012082P07AtanShifted.hi = N3.frac (294349346836983228437262097347801322541932115679219849136392975654282566148052366056453907282746334366429106981135344244399846021272325494208127009293236683661) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a21e60df79aeff19
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (294349346836983228437262097347801322541932115679219849136392975654282566148052366056453907282746334366429106981135344244399846021272325494208127009293236683661 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (509082909056534430678681260518382747694343949173613356656837157416538914479851841198283578526409687011352272949526108561713762249644787019704435782917536219594827083864312423 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G012082P07AtanShifted.hi) = N3.frac (509082909056534430678681260518382747694343949173613356656837157416538914479851841198283578526409687011352272949526108561713762249644787019704435782917536219594827083864312423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (294349346821358876942901526884161119318264993291572795764562578177318444164484161433791536721250103893073170273786490935935481090470639984553693078967672913011 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (509082909056832441534933098271412083808891262027162417211397136028866628082272961434789496640952827457548628086609644775161672272897037495508648788082102608227693610067326361 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G012082P07AtanShifted.lo) = N3.frac (509082909056832441534933098271412083808891262027162417211397136028866628082272961434789496640952827457548628086609644775161672272897037495508648788082102608227693610067326361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G012082P07AtanPositive.lo = N3.frac (509082909056534430678681260518382747694343949173613356656837157416538914479851841198283578526409687011352272949526108561713762249644787019704435782917536219594827083864312423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3f8857ea935c83fc
  have hBridge46 : q11EdgeS000G012082P07AtanPositive.hi = N3.frac (509082909056832441534933098271412083808891262027162417211397136028866628082272961434789496640952827457548628086609644775161672272897037495508648788082102608227693610067326361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_219e23fd6040dff6
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (509082909056534430678681260518382747694343949173613356656837157416538914479851841198283578526409687011352272949526108561713762249644787019704435782917536219594827083864312423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (509082909056534430678681260518382747694343949173613356656837157416538914479851841198283578526409687011352272949526108561713762249644787019704435782917536219594827083864312423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G012082P07AtanShifted.hi) = q11EdgeS000G012082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (509082909056832441534933098271412083808891262027162417211397136028866628082272961434789496640952827457548628086609644775161672272897037495508648788082102608227693610067326361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (509082909056832441534933098271412083808891262027162417211397136028866628082272961434789496640952827457548628086609644775161672272897037495508648788082102608227693610067326361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G012082P07AtanShifted.lo) = q11EdgeS000G012082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G012082P07AtanValue_exact : atanI q11EdgeS000G012082P07AtanArgument = q11EdgeS000G012082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G012082P07AtanArgument q11EdgeS000G012082P07AtanMagnitude q11EdgeS000G012082P07AtanPositive q11EdgeS000G012082P07AtanValue
    q11EdgeS000G012082P07AtanMagnitude_exact q11EdgeS000G012082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082P07AtanArgument = N3.frac (200200434244073492507) (3430589603125000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3430589603125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3430589603124999999 rfl
  have hInt7 : (0 : Int) * 3430589603125000000 ≤ (200200434244073492507 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 200200434244073492507 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G012082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G012082P07AtanPositive.lo = N3.frac (509082909056534430678681260518382747694343949173613356656837157416538914479851841198283578526409687011352272949526108561713762249644787019704435782917536219594827083864312423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3f8857ea935c83fc
  have hBridge10 : q11EdgeS000G012082P07AtanPositive.hi = N3.frac (509082909056832441534933098271412083808891262027162417211397136028866628082272961434789496640952827457548628086609644775161672272897037495508648788082102608227693610067326361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_219e23fd6040dff6
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1708269686074 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (509082909056534430678681260518382747694343949173613356656837157416538914479851841198283578526409687011352272949526108561713762249644787019704435782917536219594827083864312423 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 244482266798057521961223339034838376131056089686217682029221134114699574403829421177292738367510731342986820944068492157672940872138395077533274677408331768901416527748661248 rfl
  have hInt13 : (509082909056534430678681260518382747694343949173613356656837157416538914479851841198283578526409687011352272949526108561713762249644787019704435782917536219594827083864312423 : Int) * 1099511627776 < ((1708269686074 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 83184133052346279227096949617604299005829779122693103398056331831723418616278501766522597874312274787816936137100270950349706508104732767104910934288205831098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS000G012082P07AtanPositive.lo) = N3.frac (1708269686074) 1099511627776 := root129_rdn_cert (1708269686074 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1708269686076 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (509082909056832441534933098271412083808891262027162417211397136028866628082272961434789496640952827457548628086609644775161672272897037495508648788082102608227693610067326361 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 244482268600031394797638676768934849966625289897142240066133711522659387265757623012170572698025109705081587201254660100918223598656011220016173788652691647319828135344603135 rfl
  have hInt17 : (509082909056832441534933098271412083808891262027162417211397136028866628082272961434789496640952827457548628086609644775161672272897037495508648788082102608227693610067326361 : Int) * 1099511627776 ≤ (1708269686076 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 83184131250372406390681611883507825170260578911768545361143754423763605754350299931644763543797896425722169879914103007104423781587116624622011823043845952680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS000G012082P07AtanPositive.hi) = N3.frac (1708269686076) 1099511627776 := root129_rup_cert (1708269686076 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G012082P07AtanValue.lo = N3.frac (854134843037) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G012082P07AtanValue.hi = N3.frac (427067421519) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1708269686074 : Int) * 549755813888 = (854134843037 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G012082P07AtanPositive.lo) = q11EdgeS000G012082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1708269686076 : Int) * 274877906944 = (427067421519 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G012082P07AtanPositive.hi) = q11EdgeS000G012082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G012082P07 : EV := ⟨⟨((-255480923565 : Rat) / 274877906944), ((-1021923694257 : Rat) / 1099511627776)⟩, ⟨((545174421365 : Rat) / 2199023255552), ((545174421367 : Rat) / 2199023255552)⟩, ⟨((854134843037 : Rat) / 549755813888), ((427067421519 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS000G012082P07AtU_exact : edge q11EdgeS000G012082P07U q11EdgeS000G012082Y = q11EdgeS000G012082P07 := by
  refine q11Edge082_exact q11EdgeS000G012082P07U q11EdgeS000G012082Y q11EdgeS000G012082P07LogArgument q11EdgeS000G012082P07AtanArgument q11EdgeS000G012082P07LogValue q11EdgeS000G012082P07AtanValue q11EdgeS000G012082P07
    q11EdgeS000G012082P07LogArgument_exact q11EdgeS000G012082P07AtanArgument_exact q11EdgeS000G012082P07LogValue_exact q11EdgeS000G012082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082P07U = N3.frac (200200434244073492507) (156264363045739105625) := rfl
  have hBridge5 : q11EdgeS000G012082Y = N3.frac (5488943365000000) (250022980873182569) := rfl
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
  have hInt17 : 0 < (156264363045739105625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156264363045739105624 rfl
  have hInt18 : (0 : Int) * 156264363045739105625 ≤ (200200434244073492507 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 200200434244073492507 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G012082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250022980873182569 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250022980873182568 rfl
  have hInt22 : (0 : Int) * 250022980873182569 ≤ (5488943365000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5488943365000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G012082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G012082P07LogValue.lo = N3.frac (545174421365) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G012082P07LogValue.hi = N3.frac (545174421367) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (545174421365 : Int) * (2199023255552 : Int) = (545174421365 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P07LogValue.lo) = N3.frac (545174421365) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (545174421367 : Int) * (2199023255552 : Int) = (545174421367 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P07LogValue.hi) = N3.frac (545174421367) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G012082P07AtanValue.lo = N3.frac (854134843037) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G012082P07AtanValue.hi = N3.frac (427067421519) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((545174421365 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1653848834187 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1653848834187) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (156264363045739105625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (343628968351600850333524295680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (200200434244073492507 : Int) * (-1653848834187 : Int) * (343628968351600850333524295680000 : Int) = (-331101254778292098196651429936809 : Int) * 156264363045739105625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G012082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P07LogValue.lo) - (1 : Rat))) = N3.frac (-331101254778292098196651429936809) (343628968351600850333524295680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250022980873182569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2147681052197505314584526848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5488943365000000 : Int) * (854134843037 : Int) * (2147681052197505314584526848 : Int) = (73254652804738399992265625 : Int) * 250022980873182569 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G012082Y * q11EdgeS000G012082P07AtanValue.lo) = N3.frac (73254652804738399992265625) (2147681052197505314584526848) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (343628968351600850333524295680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2147681052197505314584526848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (343628968351600850333524295680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-331101254778292098196651429936809 : Int) * 2147681052197505314584526848 + (73254652804738399992265625 : Int) * 343628968351600850333524295680000) * (343628968351600850333524295680000 : Int) = (-319380510329533954197888929936809 : Int) * 343628968351600850333524295680000 * 2147681052197505314584526848 := rfl
  have hBridge57 : ((q11EdgeS000G012082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G012082Y * q11EdgeS000G012082P07AtanValue.lo)) = N3.frac (-319380510329533954197888929936809) (343628968351600850333524295680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((545174421367 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1653848834185 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1653848834185) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (156264363045739105625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (68725793670320170066704859136000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (200200434244073492507 : Int) * (-1653848834185 : Int) * (68725793670320170066704859136000 : Int) = (-66220250955578339465632656590359 : Int) * 156264363045739105625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G012082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P07LogValue.hi) - (1 : Rat))) = N3.frac (-66220250955578339465632656590359) (68725793670320170066704859136000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250022980873182569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (37028983658577677837664256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5488943365000000 : Int) * (427067421519 : Int) * (37028983658577677837664256 : Int) = (1263011255255589047109375 : Int) * 250022980873182569 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS000G012082Y * q11EdgeS000G012082P07AtanValue.hi) = N3.frac (1263011255255589047109375) (37028983658577677837664256) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (68725793670320170066704859136000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (37028983658577677837664256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (68725793670320170066704859136000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-66220250955578339465632656590359 : Int) * 37028983658577677837664256 + (1263011255255589047109375 : Int) * 68725793670320170066704859136000) * (68725793670320170066704859136000 : Int) = (-63876102065823966194197656590359 : Int) * 68725793670320170066704859136000 * 37028983658577677837664256 := rfl
  have hBridge77 : ((q11EdgeS000G012082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G012082Y * q11EdgeS000G012082P07AtanValue.hi)) = N3.frac (-63876102065823966194197656590359) (68725793670320170066704859136000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (343628968351600850333524295680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-1021923694260 : Int) * 343628968351600850333524295680000 ≤ (-319380510329533954197888929936809 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 265103410209815589098478387593216 rfl
  have hInt80 : (-319380510329533954197888929936809 : Int) * 1099511627776 < ((-1021923694260 : Int)+1) * 343628968351600850333524295680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78525558141785261235045908086783 rfl
  have hBridge81 : (rdn ((q11EdgeS000G012082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G012082Y * q11EdgeS000G012082P07AtanValue.lo))) = N3.frac (-1021923694260) 1099511627776 := root129_rdn_cert (-1021923694260 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (68725793670320170066704859136000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-1021923694257 : Int)-1) * 68725793670320170066704859136000 < (-63876102065823966194197656590359 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6635755363198809270343922876415 rfl
  have hInt84 : (-63876102065823966194197656590359 : Int) * 1099511627776 ≤ (-1021923694257 : Int) * 68725793670320170066704859136000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 62090038307121360796360936259584 rfl
  have hBridge85 : (rup ((q11EdgeS000G012082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G012082Y * q11EdgeS000G012082P07AtanValue.hi))) = N3.frac (-1021923694257) 1099511627776 := root129_rup_cert (-1021923694257 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G012082P07.g.lo = N3.frac (-255480923565) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-1021923694260 : Int) * 274877906944 = (-255480923565 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G012082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G012082Y * q11EdgeS000G012082P07AtanValue.lo))) = q11EdgeS000G012082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G012082P07.g.hi = N3.frac (-1021923694257) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-1021923694257 : Int) * 1099511627776 = (-1021923694257 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G012082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G012082Y * q11EdgeS000G012082P07AtanValue.hi))) = q11EdgeS000G012082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G012082P07.l.lo = N3.frac (545174421365) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (545174421365 : Int) * 2199023255552 = (545174421365 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P07LogValue.lo) = q11EdgeS000G012082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G012082P07.l.hi = N3.frac (545174421367) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (545174421367 : Int) * 2199023255552 = (545174421367 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P07LogValue.hi) = q11EdgeS000G012082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G012082P07.a.lo = N3.frac (854134843037) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (854134843037 : Int) * 549755813888 = (854134843037 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G012082P07AtanValue.lo = q11EdgeS000G012082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G012082P07.a.hi = N3.frac (427067421519) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (427067421519 : Int) * 274877906944 = (427067421519 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS000G012082P07AtanValue.hi = q11EdgeS000G012082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G012082P07_exact : edge (q11EdgeS000G012082X - pinnedEdge 7) q11EdgeS000G012082Y = q11EdgeS000G012082P07 := by
  rw [q11EdgeS000G012082P07U_exact]
  exact q11EdgeS000G012082P07AtU_exact

end Li2Lean.P0.Q11Data
end
