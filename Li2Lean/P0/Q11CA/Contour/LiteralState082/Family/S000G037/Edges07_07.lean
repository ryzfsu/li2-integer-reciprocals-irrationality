/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G037.Coordinates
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
def q11EdgeS000G037082P07U : Rat := ((200053827356275378907 : Rat) / 156379330805932105625)
def q11EdgeS000G037082P07LogArgument : Rat := ((40127506289798896895007765418326420514649 : Rat) / 24454495103311146055780021377146156640625)
def q11EdgeS000G037082P07AtanArgument : Rat := ((200053827356275378907 : Rat) / 10294292103125000000)
theorem q11EdgeS000G037082P07U_exact : q11EdgeS000G037082X - pinnedEdge 7 = q11EdgeS000G037082P07U := by
  have hBridge1 : q11EdgeS000G037082X = N3.frac (3007844596103591981881) (1251034646447456845000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (156379330805932105625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007844596103591981881 : Int) * 32 - (36 : Int) * 1251034646447456845000) * (156379330805932105625 : Int) = (200053827356275378907 : Int) * 1251034646447456845000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G037082X - pinnedEdge 7) = N3.frac (200053827356275378907) (156379330805932105625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G037082P07U = N3.frac (200053827356275378907) (156379330805932105625) := rfl
  have hInt9 : (156379330805932105625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (156379330805932105625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (200053827356275378907 : Int) * 156379330805932105625 = (200053827356275378907 : Int) * 156379330805932105625 := rfl
  have hBridge12 : (q11EdgeS000G037082X - pinnedEdge 7) = q11EdgeS000G037082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G037082P07LogArgument_exact : q11EdgeS000G037082P07U ^ 2 + q11EdgeS000G037082Y ^ 2 = q11EdgeS000G037082P07LogArgument := by
  have hBridge1 : q11EdgeS000G037082P07U = N3.frac (200053827356275378907) (156379330805932105625) := rfl
  have hInt2 : (156379330805932105625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (156379330805932105625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (24454495103311146055780021377146156640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200053827356275378907 : Int) * (200053827356275378907 : Int) * (24454495103311146055780021377146156640625 : Int) = (40021533839894435159372999793326420514649 : Int) * 156379330805932105625 * 156379330805932105625 := rfl
  have hBridge6 : (q11EdgeS000G037082P07U * q11EdgeS000G037082P07U) = N3.frac (40021533839894435159372999793326420514649) (24454495103311146055780021377146156640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P07U ^ 2) = (q11EdgeS000G037082P07U * q11EdgeS000G037082P07U) := pow_two q11EdgeS000G037082P07U
  have hBridge8 : (q11EdgeS000G037082P07U ^ 2) = N3.frac (40021533839894435159372999793326420514649) (24454495103311146055780021377146156640625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082Y = N3.frac (16470867365000000) (250206929289491369) := rfl
  have hInt10 : (250206929289491369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250206929289491369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62603507464476533902796854725494161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16470867365000000 : Int) * (16470867365000000 : Int) * (62603507464476533902796854725494161 : Int) = (271289471755422043225000000000000 : Int) * 250206929289491369 * 250206929289491369 := rfl
  have hBridge14 : (q11EdgeS000G037082Y * q11EdgeS000G037082Y) = N3.frac (271289471755422043225000000000000) (62603507464476533902796854725494161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G037082Y ^ 2) = (q11EdgeS000G037082Y * q11EdgeS000G037082Y) := pow_two q11EdgeS000G037082Y
  have hBridge16 : (q11EdgeS000G037082Y ^ 2) = N3.frac (271289471755422043225000000000000) (62603507464476533902796854725494161) := hBridge15.trans hBridge14
  have hInt17 : (24454495103311146055780021377146156640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62603507464476533902796854725494161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24454495103311146055780021377146156640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((40021533839894435159372999793326420514649 : Int) * 62603507464476533902796854725494161 + (271289471755422043225000000000000 : Int) * 24454495103311146055780021377146156640625) * (24454495103311146055780021377146156640625 : Int) = (40127506289798896895007765418326420514649 : Int) * 24454495103311146055780021377146156640625 * 62603507464476533902796854725494161 := rfl
  have hBridge21 : ((q11EdgeS000G037082P07U ^ 2) + (q11EdgeS000G037082Y ^ 2)) = N3.frac (40127506289798896895007765418326420514649) (24454495103311146055780021377146156640625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G037082P07LogArgument = N3.frac (40127506289798896895007765418326420514649) (24454495103311146055780021377146156640625) := rfl
  have hInt23 : (24454495103311146055780021377146156640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (24454495103311146055780021377146156640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40127506289798896895007765418326420514649 : Int) * 24454495103311146055780021377146156640625 = (40127506289798896895007765418326420514649 : Int) * 24454495103311146055780021377146156640625 := rfl
  have hBridge26 : ((q11EdgeS000G037082P07U ^ 2) + (q11EdgeS000G037082Y ^ 2)) = q11EdgeS000G037082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G037082P07AtanArgument_exact : q11EdgeS000G037082P07U / q11EdgeS000G037082Y = q11EdgeS000G037082P07AtanArgument := by
  have hBridge1 : q11EdgeS000G037082P07U = N3.frac (200053827356275378907) (156379330805932105625) := rfl
  have hBridge2 : q11EdgeS000G037082Y = N3.frac (16470867365000000) (250206929289491369) := rfl
  have hInt3 : (156379330805932105625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250206929289491369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10294292103125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (16470867365000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (200053827356275378907 : Int) * 250206929289491369 * (10294292103125000000 : Int) = (200053827356275378907 : Int) * 156379330805932105625 * (16470867365000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G037082P07U / q11EdgeS000G037082Y) = N3.frac (200053827356275378907) (10294292103125000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G037082P07AtanArgument = N3.frac (200053827356275378907) (10294292103125000000) := rfl
  have hInt10 : (10294292103125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10294292103125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200053827356275378907 : Int) * 10294292103125000000 = (200053827356275378907 : Int) * 10294292103125000000 := rfl
  have hBridge13 : (q11EdgeS000G037082P07U / q11EdgeS000G037082Y) = q11EdgeS000G037082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G037082P07LogK : Int := 1
def q11EdgeS000G037082P07LogDown : Rat := ((902097131281 : Rat) / 1099511627776)
def q11EdgeS000G037082P07LogUp : Rat := ((451048565641 : Rat) / 549755813888)
def q11EdgeS000G037082P07LogY : Rat := ((-197414496495 : Rat) / 2001608759057)
theorem q11EdgeS000G037082P07LogK_exact : logRed q11EdgeS000G037082P07LogArgument = q11EdgeS000G037082P07LogK := by
  have hBridge1 : q11EdgeS000G037082P07LogArgument = N3.frac (40127506289798896895007765418326420514649) (24454495103311146055780021377146156640625) := rfl
  have hInt2 : (24454495103311146055780021377146156640625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (6300510940677588167648266546240883519099 : Int) * 40127506289798896895007765418326420514649 + (-10338540678631891506750196186343872876770 : Int) * 24454495103311146055780021377146156640625 = 1 := rfl
  have hBridge4 : q11EdgeS000G037082P07LogArgument.num = (40127506289798896895007765418326420514649 : Int) ∧ q11EdgeS000G037082P07LogArgument.den = (24454495103311146055780021377146156640625 : Nat) := N3.canonical hInt2 (6300510940677588167648266546240883519099) (-10338540678631891506750196186343872876770) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 40127506289798896895007765418326420514649 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (40127506289798896895007765418326420514649 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 40127506289798896895007765418326420514649 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 24454495103311146055780021377146156640625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (24454495103311146055780021377146156640625 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 24454495103311146055780021377146156640625 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (24454495103311146055780021377146156640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24454495103311146055780021377146156640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40127506289798896895007765418326420514649 : Int) * 1 * (24454495103311146055780021377146156640625 : Int) = (40127506289798896895007765418326420514649 : Int) * 24454495103311146055780021377146156640625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS000G037082P07LogArgument / pow2z (0 : Int)) = N3.frac (40127506289798896895007765418326420514649) (24454495103311146055780021377146156640625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (24454495103311146055780021377146156640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24454495103311146055780021377146156640624 rfl
  have hInt41 : (4 : Int) * 24454495103311146055780021377146156640625 < (40127506289798896895007765418326420514649 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22564538456152106461903210746394634981446 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G037082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (134 : Int) - 134 = 0 := rfl
  have he : (Nat.log2 q11EdgeS000G037082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G037082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 40127506289798896895007765418326420514649 : Int) - (Nat.log2 24454495103311146055780021377146156640625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G037082P07LogArgument (0) he hBridge42
theorem q11EdgeS000G037082P07LogDown_exact : rdn (q11EdgeS000G037082P07LogArgument / pow2z q11EdgeS000G037082P07LogK) = q11EdgeS000G037082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G037082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G037082P07LogK]
  have hBridge8 : pow2z q11EdgeS000G037082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082P07LogArgument = N3.frac (40127506289798896895007765418326420514649) (24454495103311146055780021377146156640625) := rfl
  have hInt10 : (24454495103311146055780021377146156640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (48908990206622292111560042754292313281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40127506289798896895007765418326420514649 : Int) * 1 * (48908990206622292111560042754292313281250 : Int) = (40127506289798896895007765418326420514649 : Int) * 24454495103311146055780021377146156640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082P07LogArgument / pow2z q11EdgeS000G037082P07LogK) = N3.frac (40127506289798896895007765418326420514649) (48908990206622292111560042754292313281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (48908990206622292111560042754292313281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (902097131281 : Int) * 48908990206622292111560042754292313281250 ≤ (40127506289798896895007765418326420514649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43970346176069737031638441444240517509374 rfl
  have hInt18 : (40127506289798896895007765418326420514649 : Int) * 1099511627776 < ((902097131281 : Int)+1) * 48908990206622292111560042754292313281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4938644030552555079921601310051795771875 rfl
  have hBridge19 : (rdn (q11EdgeS000G037082P07LogArgument / pow2z q11EdgeS000G037082P07LogK)) = N3.frac (902097131281) 1099511627776 := root129_rdn_cert (902097131281 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G037082P07LogDown = N3.frac (902097131281) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (902097131281 : Int) * 1099511627776 = (902097131281 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G037082P07LogArgument / pow2z q11EdgeS000G037082P07LogK)) = q11EdgeS000G037082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G037082P07LogUp_exact : rup (q11EdgeS000G037082P07LogArgument / pow2z q11EdgeS000G037082P07LogK) = q11EdgeS000G037082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G037082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G037082P07LogK]
  have hBridge8 : pow2z q11EdgeS000G037082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082P07LogArgument = N3.frac (40127506289798896895007765418326420514649) (24454495103311146055780021377146156640625) := rfl
  have hInt10 : (24454495103311146055780021377146156640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (48908990206622292111560042754292313281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40127506289798896895007765418326420514649 : Int) * 1 * (48908990206622292111560042754292313281250 : Int) = (40127506289798896895007765418326420514649 : Int) * 24454495103311146055780021377146156640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082P07LogArgument / pow2z q11EdgeS000G037082P07LogK) = N3.frac (40127506289798896895007765418326420514649) (48908990206622292111560042754292313281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (48908990206622292111560042754292313281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((902097131282 : Int)-1) * 48908990206622292111560042754292313281250 < (40127506289798896895007765418326420514649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43970346176069737031638441444240517509373 rfl
  have hInt18 : (40127506289798896895007765418326420514649 : Int) * 1099511627776 ≤ (902097131282 : Int) * 48908990206622292111560042754292313281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4938644030552555079921601310051795771876 rfl
  have hBridge19 : (rup (q11EdgeS000G037082P07LogArgument / pow2z q11EdgeS000G037082P07LogK)) = N3.frac (902097131282) 1099511627776 := root129_rup_cert (902097131282 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G037082P07LogUp = N3.frac (451048565641) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (902097131282 : Int) * 549755813888 = (451048565641 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G037082P07LogArgument / pow2z q11EdgeS000G037082P07LogK)) = q11EdgeS000G037082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G037082P07LogY_exact : logCoordinate q11EdgeS000G037082P07LogDown = q11EdgeS000G037082P07LogY := by
  have hBridge1 : q11EdgeS000G037082P07LogDown = N3.frac (902097131281) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((902097131281 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-197414496495 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G037082P07LogDown - (1 : Rat)) = N3.frac (-197414496495) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((902097131281 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2001608759057 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G037082P07LogDown + (1 : Rat)) = N3.frac (2001608759057) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2001608759057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2001608759057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-197414496495 : Int) * 1099511627776 * (2001608759057 : Int) = (-197414496495 : Int) * 1099511627776 * (2001608759057 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G037082P07LogDown - (1 : Rat)) / (q11EdgeS000G037082P07LogDown + (1 : Rat))) = N3.frac (-197414496495) (2001608759057) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G037082P07LogDown = ((q11EdgeS000G037082P07LogDown - (1 : Rat)) / (q11EdgeS000G037082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G037082P07LogDown = N3.frac (-197414496495) (2001608759057) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G037082P07LogY = N3.frac (-197414496495) (2001608759057) := rfl
  have hInt23 : (2001608759057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2001608759057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-197414496495 : Int) * 2001608759057 = (-197414496495 : Int) * 2001608759057 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G037082P07LogDown = q11EdgeS000G037082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G037082P07LogH0 : Rat := ((79743780306617994451450419927278900026433256939795464010245254417306037613552028164628837485319415719553119456919691835141148 : Rat) / 79484537855272033588334497952743052243864381060986101692845698336411080870333920709874662544378655624734183770422482398136173)
def q11EdgeS000G037082P07LogH1 : Rat := ((19955806909434999167881809362639262991560627929933074633231996479353034018566230910647477851931794797 : Rat) / 59517615379191752872697079907085068108210188464062744513012180283113319178031076508785340812380848231)
def q11EdgeS000G037082P07LogH2 : Rat := ((4986500422279938420758941892040675974976412345797569305149553030316316158048 : Rat) / 24759158867095352867438349656422928834523973012858183900594055834023884720865)
def q11EdgeS000G037082P07LogH3 : Rat := ((177913470289173674877858634332730029112070120088311 : Rat) / 1235968767701105109010011905261158352792387780808077)
def q11EdgeS000G037082P07LogH4 : Rat := ((44421566218508107580386964 : Rat) / 396637324809036644473395651)
def q11EdgeS000G037082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G037082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G037082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G037082P07LogP1 : Rat := ((38972483426374367285025 : Rat) / 4006437624333703479529249)
def q11EdgeS000G037082P07LogP2 : Rat := ((1518854464419024743097887011855396989589250625 : Rat) / 16051542437676689727402752016378679906394646504001)
def q11EdgeS000G037082P07LogP3 : Rat := ((59193530441645157941658960222186978753859879489458727196405534390625 : Rat) / 64309503550897020434904804302397217752010319513917360780763781387075025249)
def q11EdgeS000G037082P07LogP4 : Rat := ((2306918884085602499336939489176631489240662896933277468196712482620616292129952549062890625 : Rat) / 257652014628535726721632380550151809992251898112825733822563551009148567870264400470932211309008001)
def q11EdgeS000G037082P07LogP5 : Rat := ((89906357976016193530041079918869301500197197979287251824711781820963090525689357574896929324738033721259775390625 : Rat) / 1032266725393143293354993479905753925244991961830988333673320757615728322991349619608761851225696826295249139875616654521249)
def q11EdgeS000G037082P07LogP6 : Rat := ((3503874046145972006999101356674551727242578381649860097541286358894622971833610218143093756578496972519137184505200408016979590087890625 : Rat) / 4135712246962836480186670758054775101318922834676043693305881176094127218302522966687047294990141523951491732584641383643126917986488109513987512001)
theorem q11EdgeS000G037082P07LogH6_exact : hsum (q11EdgeS000G037082P07LogY ^ 2) 6 0 = q11EdgeS000G037082P07LogH6 := by
  have hBridge1 : q11EdgeS000G037082P07LogY = N3.frac (-197414496495) (2001608759057) := rfl
  have hInt2 : (2001608759057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001608759057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4006437624333703479529249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197414496495 : Int) * (-197414496495 : Int) * (4006437624333703479529249 : Int) = (38972483426374367285025 : Int) * 2001608759057 * 2001608759057 := rfl
  have hBridge6 : (q11EdgeS000G037082P07LogY * q11EdgeS000G037082P07LogY) = N3.frac (38972483426374367285025) (4006437624333703479529249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P07LogY ^ 2) = (q11EdgeS000G037082P07LogY * q11EdgeS000G037082P07LogY) := pow_two q11EdgeS000G037082P07LogY
  have hBridge8 : (q11EdgeS000G037082P07LogY ^ 2) = N3.frac (38972483426374367285025) (4006437624333703479529249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G037082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G037082P07LogH5_exact : hsum (q11EdgeS000G037082P07LogY ^ 2) 5 1 = q11EdgeS000G037082P07LogH5 := by
  have hBridge1 : q11EdgeS000G037082P07LogY = N3.frac (-197414496495) (2001608759057) := rfl
  have hInt2 : (2001608759057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001608759057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4006437624333703479529249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197414496495 : Int) * (-197414496495 : Int) * (4006437624333703479529249 : Int) = (38972483426374367285025 : Int) * 2001608759057 * 2001608759057 := rfl
  have hBridge6 : (q11EdgeS000G037082P07LogY * q11EdgeS000G037082P07LogY) = N3.frac (38972483426374367285025) (4006437624333703479529249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P07LogY ^ 2) = (q11EdgeS000G037082P07LogY * q11EdgeS000G037082P07LogY) := pow_two q11EdgeS000G037082P07LogY
  have hBridge8 : (q11EdgeS000G037082P07LogY ^ 2) = N3.frac (38972483426374367285025) (4006437624333703479529249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G037082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4006437624333703479529249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38972483426374367285025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4006437624333703479529249 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G037082P07LogY ^ 2) * q11EdgeS000G037082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G037082P07LogY ^ 2) * q11EdgeS000G037082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G037082P07LogY ^ 2) * q11EdgeS000G037082P07LogH6)) = q11EdgeS000G037082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G037082P07LogY ^ 2) 5 0 q11EdgeS000G037082P07LogH6 q11EdgeS000G037082P07LogH5 q11EdgeS000G037082P07LogH6_exact hBridge32
theorem q11EdgeS000G037082P07LogH4_exact : hsum (q11EdgeS000G037082P07LogY ^ 2) 4 2 = q11EdgeS000G037082P07LogH4 := by
  have hBridge1 : q11EdgeS000G037082P07LogY = N3.frac (-197414496495) (2001608759057) := rfl
  have hInt2 : (2001608759057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001608759057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4006437624333703479529249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197414496495 : Int) * (-197414496495 : Int) * (4006437624333703479529249 : Int) = (38972483426374367285025 : Int) * 2001608759057 * 2001608759057 := rfl
  have hBridge6 : (q11EdgeS000G037082P07LogY * q11EdgeS000G037082P07LogY) = N3.frac (38972483426374367285025) (4006437624333703479529249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P07LogY ^ 2) = (q11EdgeS000G037082P07LogY * q11EdgeS000G037082P07LogY) := pow_two q11EdgeS000G037082P07LogY
  have hBridge8 : (q11EdgeS000G037082P07LogY ^ 2) = N3.frac (38972483426374367285025) (4006437624333703479529249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082P07LogH4 = N3.frac (44421566218508107580386964) (396637324809036644473395651) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G037082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4006437624333703479529249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (44070813867670738274821739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38972483426374367285025 : Int) * (1 : Int) * (44070813867670738274821739 : Int) = (38972483426374367285025 : Int) * 4006437624333703479529249 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G037082P07LogY ^ 2) * q11EdgeS000G037082P07LogH5) = N3.frac (38972483426374367285025) (44070813867670738274821739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44070813867670738274821739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (396637324809036644473395651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 44070813867670738274821739 + (38972483426374367285025 : Int) * 9) * (396637324809036644473395651 : Int) = (44421566218508107580386964 : Int) * 9 * 44070813867670738274821739 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G037082P07LogY ^ 2) * q11EdgeS000G037082P07LogH5)) = N3.frac (44421566218508107580386964) (396637324809036644473395651) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (396637324809036644473395651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (396637324809036644473395651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (44421566218508107580386964 : Int) * 396637324809036644473395651 = (44421566218508107580386964 : Int) * 396637324809036644473395651 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G037082P07LogY ^ 2) * q11EdgeS000G037082P07LogH5)) = q11EdgeS000G037082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G037082P07LogY ^ 2) 4 1 q11EdgeS000G037082P07LogH5 q11EdgeS000G037082P07LogH4 q11EdgeS000G037082P07LogH5_exact hBridge32
theorem q11EdgeS000G037082P07LogH3_exact : hsum (q11EdgeS000G037082P07LogY ^ 2) 3 3 = q11EdgeS000G037082P07LogH3 := by
  have hBridge1 : q11EdgeS000G037082P07LogY = N3.frac (-197414496495) (2001608759057) := rfl
  have hInt2 : (2001608759057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001608759057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4006437624333703479529249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197414496495 : Int) * (-197414496495 : Int) * (4006437624333703479529249 : Int) = (38972483426374367285025 : Int) * 2001608759057 * 2001608759057 := rfl
  have hBridge6 : (q11EdgeS000G037082P07LogY * q11EdgeS000G037082P07LogY) = N3.frac (38972483426374367285025) (4006437624333703479529249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P07LogY ^ 2) = (q11EdgeS000G037082P07LogY * q11EdgeS000G037082P07LogY) := pow_two q11EdgeS000G037082P07LogY
  have hBridge8 : (q11EdgeS000G037082P07LogY ^ 2) = N3.frac (38972483426374367285025) (4006437624333703479529249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082P07LogH3 = N3.frac (177913470289173674877858634332730029112070120088311) (1235968767701105109010011905261158352792387780808077) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G037082P07LogH4 = N3.frac (44421566218508107580386964) (396637324809036644473395651) := rfl
  have hInt19 : (4006437624333703479529249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (396637324809036644473395651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (176566966814443587001430272180165478970341111544011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38972483426374367285025 : Int) * (44421566218508107580386964 : Int) * (176566966814443587001430272180165478970341111544011 : Int) = (192357639247155410918337450366364305961286934900 : Int) * 4006437624333703479529249 * 396637324809036644473395651 := rfl
  have hBridge23 : ((q11EdgeS000G037082P07LogY ^ 2) * q11EdgeS000G037082P07LogH4) = N3.frac (192357639247155410918337450366364305961286934900) (176566966814443587001430272180165478970341111544011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (176566966814443587001430272180165478970341111544011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1235968767701105109010011905261158352792387780808077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 176566966814443587001430272180165478970341111544011 + (192357639247155410918337450366364305961286934900 : Int) * 7) * (1235968767701105109010011905261158352792387780808077 : Int) = (177913470289173674877858634332730029112070120088311 : Int) * 7 * 176566966814443587001430272180165478970341111544011 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G037082P07LogY ^ 2) * q11EdgeS000G037082P07LogH4)) = N3.frac (177913470289173674877858634332730029112070120088311) (1235968767701105109010011905261158352792387780808077) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1235968767701105109010011905261158352792387780808077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1235968767701105109010011905261158352792387780808077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (177913470289173674877858634332730029112070120088311 : Int) * 1235968767701105109010011905261158352792387780808077 = (177913470289173674877858634332730029112070120088311 : Int) * 1235968767701105109010011905261158352792387780808077 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G037082P07LogY ^ 2) * q11EdgeS000G037082P07LogH4)) = q11EdgeS000G037082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G037082P07LogY ^ 2) 3 2 q11EdgeS000G037082P07LogH4 q11EdgeS000G037082P07LogH3 q11EdgeS000G037082P07LogH4_exact hBridge32
theorem q11EdgeS000G037082P07LogH2_exact : hsum (q11EdgeS000G037082P07LogY ^ 2) 2 4 = q11EdgeS000G037082P07LogH2 := by
  have hBridge1 : q11EdgeS000G037082P07LogY = N3.frac (-197414496495) (2001608759057) := rfl
  have hInt2 : (2001608759057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001608759057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4006437624333703479529249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197414496495 : Int) * (-197414496495 : Int) * (4006437624333703479529249 : Int) = (38972483426374367285025 : Int) * 2001608759057 * 2001608759057 := rfl
  have hBridge6 : (q11EdgeS000G037082P07LogY * q11EdgeS000G037082P07LogY) = N3.frac (38972483426374367285025) (4006437624333703479529249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P07LogY ^ 2) = (q11EdgeS000G037082P07LogY * q11EdgeS000G037082P07LogY) := pow_two q11EdgeS000G037082P07LogY
  have hBridge8 : (q11EdgeS000G037082P07LogY ^ 2) = N3.frac (38972483426374367285025) (4006437624333703479529249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082P07LogH2 = N3.frac (4986500422279938420758941892040675974976412345797569305149553030316316158048) (24759158867095352867438349656422928834523973012858183900594055834023884720865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G037082P07LogH3 = N3.frac (177913470289173674877858634332730029112070120088311) (1235968767701105109010011905261158352792387780808077) := rfl
  have hInt19 : (4006437624333703479529249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1235968767701105109010011905261158352792387780808077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4951831773419070573487669931284585766904794602571636780118811166804776944173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38972483426374367285025 : Int) * (177913470289173674877858634332730029112070120088311 : Int) * (4951831773419070573487669931284585766904794602571636780118811166804776944173 : Int) = (6933729772173569454254392151218041614323548645186505006148372702307842775 : Int) * 4006437624333703479529249 * 1235968767701105109010011905261158352792387780808077 := rfl
  have hBridge23 : ((q11EdgeS000G037082P07LogY ^ 2) * q11EdgeS000G037082P07LogH3) = N3.frac (6933729772173569454254392151218041614323548645186505006148372702307842775) (4951831773419070573487669931284585766904794602571636780118811166804776944173) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4951831773419070573487669931284585766904794602571636780118811166804776944173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24759158867095352867438349656422928834523973012858183900594055834023884720865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4951831773419070573487669931284585766904794602571636780118811166804776944173 + (6933729772173569454254392151218041614323548645186505006148372702307842775 : Int) * 5) * (24759158867095352867438349656422928834523973012858183900594055834023884720865 : Int) = (4986500422279938420758941892040675974976412345797569305149553030316316158048 : Int) * 5 * 4951831773419070573487669931284585766904794602571636780118811166804776944173 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G037082P07LogY ^ 2) * q11EdgeS000G037082P07LogH3)) = N3.frac (4986500422279938420758941892040675974976412345797569305149553030316316158048) (24759158867095352867438349656422928834523973012858183900594055834023884720865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24759158867095352867438349656422928834523973012858183900594055834023884720865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24759158867095352867438349656422928834523973012858183900594055834023884720865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4986500422279938420758941892040675974976412345797569305149553030316316158048 : Int) * 24759158867095352867438349656422928834523973012858183900594055834023884720865 = (4986500422279938420758941892040675974976412345797569305149553030316316158048 : Int) * 24759158867095352867438349656422928834523973012858183900594055834023884720865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G037082P07LogY ^ 2) * q11EdgeS000G037082P07LogH3)) = q11EdgeS000G037082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G037082P07LogY ^ 2) 2 3 q11EdgeS000G037082P07LogH3 q11EdgeS000G037082P07LogH2 q11EdgeS000G037082P07LogH3_exact hBridge32
theorem q11EdgeS000G037082P07LogH1_exact : hsum (q11EdgeS000G037082P07LogY ^ 2) 1 5 = q11EdgeS000G037082P07LogH1 := by
  have hBridge1 : q11EdgeS000G037082P07LogY = N3.frac (-197414496495) (2001608759057) := rfl
  have hInt2 : (2001608759057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001608759057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4006437624333703479529249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197414496495 : Int) * (-197414496495 : Int) * (4006437624333703479529249 : Int) = (38972483426374367285025 : Int) * 2001608759057 * 2001608759057 := rfl
  have hBridge6 : (q11EdgeS000G037082P07LogY * q11EdgeS000G037082P07LogY) = N3.frac (38972483426374367285025) (4006437624333703479529249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P07LogY ^ 2) = (q11EdgeS000G037082P07LogY * q11EdgeS000G037082P07LogY) := pow_two q11EdgeS000G037082P07LogY
  have hBridge8 : (q11EdgeS000G037082P07LogY ^ 2) = N3.frac (38972483426374367285025) (4006437624333703479529249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082P07LogH1 = N3.frac (19955806909434999167881809362639262991560627929933074633231996479353034018566230910647477851931794797) (59517615379191752872697079907085068108210188464062744513012180283113319178031076508785340812380848231) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G037082P07LogH2 = N3.frac (4986500422279938420758941892040675974976412345797569305149553030316316158048) (24759158867095352867438349656422928834523973012858183900594055834023884720865) := rfl
  have hInt19 : (4006437624333703479529249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24759158867095352867438349656422928834523973012858183900594055834023884720865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19839205126397250957565693302361689369403396154687581504337393427704439726010358836261780270793616077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38972483426374367285025 : Int) * (4986500422279938420758941892040675974976412345797569305149553030316316158048 : Int) * (19839205126397250957565693302361689369403396154687581504337393427704439726010358836261780270793616077 : Int) = (38867261012582736772038686759191207385743925081831042964867683882864764185290691461899193712726240 : Int) * 4006437624333703479529249 * 24759158867095352867438349656422928834523973012858183900594055834023884720865 := rfl
  have hBridge23 : ((q11EdgeS000G037082P07LogY ^ 2) * q11EdgeS000G037082P07LogH2) = N3.frac (38867261012582736772038686759191207385743925081831042964867683882864764185290691461899193712726240) (19839205126397250957565693302361689369403396154687581504337393427704439726010358836261780270793616077) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19839205126397250957565693302361689369403396154687581504337393427704439726010358836261780270793616077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (59517615379191752872697079907085068108210188464062744513012180283113319178031076508785340812380848231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19839205126397250957565693302361689369403396154687581504337393427704439726010358836261780270793616077 + (38867261012582736772038686759191207385743925081831042964867683882864764185290691461899193712726240 : Int) * 3) * (59517615379191752872697079907085068108210188464062744513012180283113319178031076508785340812380848231 : Int) = (19955806909434999167881809362639262991560627929933074633231996479353034018566230910647477851931794797 : Int) * 3 * 19839205126397250957565693302361689369403396154687581504337393427704439726010358836261780270793616077 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G037082P07LogY ^ 2) * q11EdgeS000G037082P07LogH2)) = N3.frac (19955806909434999167881809362639262991560627929933074633231996479353034018566230910647477851931794797) (59517615379191752872697079907085068108210188464062744513012180283113319178031076508785340812380848231) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (59517615379191752872697079907085068108210188464062744513012180283113319178031076508785340812380848231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (59517615379191752872697079907085068108210188464062744513012180283113319178031076508785340812380848231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19955806909434999167881809362639262991560627929933074633231996479353034018566230910647477851931794797 : Int) * 59517615379191752872697079907085068108210188464062744513012180283113319178031076508785340812380848231 = (19955806909434999167881809362639262991560627929933074633231996479353034018566230910647477851931794797 : Int) * 59517615379191752872697079907085068108210188464062744513012180283113319178031076508785340812380848231 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G037082P07LogY ^ 2) * q11EdgeS000G037082P07LogH2)) = q11EdgeS000G037082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G037082P07LogY ^ 2) 1 4 q11EdgeS000G037082P07LogH2 q11EdgeS000G037082P07LogH1 q11EdgeS000G037082P07LogH2_exact hBridge32
theorem q11EdgeS000G037082P07LogH0_exact : hsum (q11EdgeS000G037082P07LogY ^ 2) 0 6 = q11EdgeS000G037082P07LogH0 := by
  have hBridge1 : q11EdgeS000G037082P07LogY = N3.frac (-197414496495) (2001608759057) := rfl
  have hInt2 : (2001608759057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001608759057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4006437624333703479529249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197414496495 : Int) * (-197414496495 : Int) * (4006437624333703479529249 : Int) = (38972483426374367285025 : Int) * 2001608759057 * 2001608759057 := rfl
  have hBridge6 : (q11EdgeS000G037082P07LogY * q11EdgeS000G037082P07LogY) = N3.frac (38972483426374367285025) (4006437624333703479529249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P07LogY ^ 2) = (q11EdgeS000G037082P07LogY * q11EdgeS000G037082P07LogY) := pow_two q11EdgeS000G037082P07LogY
  have hBridge8 : (q11EdgeS000G037082P07LogY ^ 2) = N3.frac (38972483426374367285025) (4006437624333703479529249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082P07LogH0 = N3.frac (79743780306617994451450419927278900026433256939795464010245254417306037613552028164628837485319415719553119456919691835141148) (79484537855272033588334497952743052243864381060986101692845698336411080870333920709874662544378655624734183770422482398136173) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G037082P07LogH1 = N3.frac (19955806909434999167881809362639262991560627929933074633231996479353034018566230910647477851931794797) (59517615379191752872697079907085068108210188464062744513012180283113319178031076508785340812380848231) := rfl
  have hInt19 : (4006437624333703479529249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (59517615379191752872697079907085068108210188464062744513012180283113319178031076508785340812380848231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (79484537855272033588334497952743052243864381060986101692845698336411080870333920709874662544378655624734183770422482398136173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38972483426374367285025 : Int) * (19955806909434999167881809362639262991560627929933074633231996479353034018566230910647477851931794797 : Int) * (79484537855272033588334497952743052243864381060986101692845698336411080870333920709874662544378655624734183770422482398136173 : Int) = (259242451345960863115921974535847782568875878809362317399556080894956743218107454754174940940760094818935686497209437004975 : Int) * 4006437624333703479529249 * 59517615379191752872697079907085068108210188464062744513012180283113319178031076508785340812380848231 := rfl
  have hBridge23 : ((q11EdgeS000G037082P07LogY ^ 2) * q11EdgeS000G037082P07LogH1) = N3.frac (259242451345960863115921974535847782568875878809362317399556080894956743218107454754174940940760094818935686497209437004975) (79484537855272033588334497952743052243864381060986101692845698336411080870333920709874662544378655624734183770422482398136173) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (79484537855272033588334497952743052243864381060986101692845698336411080870333920709874662544378655624734183770422482398136173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (79484537855272033588334497952743052243864381060986101692845698336411080870333920709874662544378655624734183770422482398136173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 79484537855272033588334497952743052243864381060986101692845698336411080870333920709874662544378655624734183770422482398136173 + (259242451345960863115921974535847782568875878809362317399556080894956743218107454754174940940760094818935686497209437004975 : Int) * 1) * (79484537855272033588334497952743052243864381060986101692845698336411080870333920709874662544378655624734183770422482398136173 : Int) = (79743780306617994451450419927278900026433256939795464010245254417306037613552028164628837485319415719553119456919691835141148 : Int) * 1 * 79484537855272033588334497952743052243864381060986101692845698336411080870333920709874662544378655624734183770422482398136173 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G037082P07LogY ^ 2) * q11EdgeS000G037082P07LogH1)) = N3.frac (79743780306617994451450419927278900026433256939795464010245254417306037613552028164628837485319415719553119456919691835141148) (79484537855272033588334497952743052243864381060986101692845698336411080870333920709874662544378655624734183770422482398136173) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (79484537855272033588334497952743052243864381060986101692845698336411080870333920709874662544378655624734183770422482398136173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (79484537855272033588334497952743052243864381060986101692845698336411080870333920709874662544378655624734183770422482398136173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (79743780306617994451450419927278900026433256939795464010245254417306037613552028164628837485319415719553119456919691835141148 : Int) * 79484537855272033588334497952743052243864381060986101692845698336411080870333920709874662544378655624734183770422482398136173 = (79743780306617994451450419927278900026433256939795464010245254417306037613552028164628837485319415719553119456919691835141148 : Int) * 79484537855272033588334497952743052243864381060986101692845698336411080870333920709874662544378655624734183770422482398136173 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G037082P07LogY ^ 2) * q11EdgeS000G037082P07LogH1)) = q11EdgeS000G037082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G037082P07LogY ^ 2) 0 5 q11EdgeS000G037082P07LogH1 q11EdgeS000G037082P07LogH0 q11EdgeS000G037082P07LogH1_exact hBridge32
theorem q11EdgeS000G037082P07LogP0_exact : (q11EdgeS000G037082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G037082P07LogP0 := by
  have hBridge1 : q11EdgeS000G037082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G037082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G037082P07LogP1_exact : (q11EdgeS000G037082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G037082P07LogP1 := by
  have hBridge1 : q11EdgeS000G037082P07LogP1 = N3.frac (38972483426374367285025) (4006437624333703479529249) := rfl
  have hBridge2 : q11EdgeS000G037082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G037082P07LogY = N3.frac (-197414496495) (2001608759057) := rfl
  have hInt4 : (2001608759057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001608759057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4006437624333703479529249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197414496495 : Int) * (-197414496495 : Int) * (4006437624333703479529249 : Int) = (38972483426374367285025 : Int) * 2001608759057 * 2001608759057 := rfl
  have hBridge8 : (q11EdgeS000G037082P07LogY * q11EdgeS000G037082P07LogY) = N3.frac (38972483426374367285025) (4006437624333703479529249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P07LogY ^ 2) = (q11EdgeS000G037082P07LogY * q11EdgeS000G037082P07LogY) := pow_two q11EdgeS000G037082P07LogY
  have hBridge10 : (q11EdgeS000G037082P07LogY ^ 2) = N3.frac (38972483426374367285025) (4006437624333703479529249) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4006437624333703479529249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4006437624333703479529249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (38972483426374367285025 : Int) * (4006437624333703479529249 : Int) = (38972483426374367285025 : Int) * 1 * 4006437624333703479529249 := rfl
  have hBridge15 : (q11EdgeS000G037082P07LogP0 * (q11EdgeS000G037082P07LogY ^ 2)) = N3.frac (38972483426374367285025) (4006437624333703479529249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4006437624333703479529249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4006437624333703479529249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38972483426374367285025 : Int) * 4006437624333703479529249 = (38972483426374367285025 : Int) * 4006437624333703479529249 := rfl
  have hBridge19 : (q11EdgeS000G037082P07LogP0 * (q11EdgeS000G037082P07LogY ^ 2)) = q11EdgeS000G037082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P07LogY ^ 2) 0 q11EdgeS000G037082P07LogP0 q11EdgeS000G037082P07LogP1 q11EdgeS000G037082P07LogP0_exact hBridge19
theorem q11EdgeS000G037082P07LogP2_exact : (q11EdgeS000G037082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G037082P07LogP2 := by
  have hBridge1 : q11EdgeS000G037082P07LogP2 = N3.frac (1518854464419024743097887011855396989589250625) (16051542437676689727402752016378679906394646504001) := rfl
  have hBridge2 : q11EdgeS000G037082P07LogP1 = N3.frac (38972483426374367285025) (4006437624333703479529249) := rfl
  have hBridge3 : q11EdgeS000G037082P07LogY = N3.frac (-197414496495) (2001608759057) := rfl
  have hInt4 : (2001608759057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001608759057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4006437624333703479529249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197414496495 : Int) * (-197414496495 : Int) * (4006437624333703479529249 : Int) = (38972483426374367285025 : Int) * 2001608759057 * 2001608759057 := rfl
  have hBridge8 : (q11EdgeS000G037082P07LogY * q11EdgeS000G037082P07LogY) = N3.frac (38972483426374367285025) (4006437624333703479529249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P07LogY ^ 2) = (q11EdgeS000G037082P07LogY * q11EdgeS000G037082P07LogY) := pow_two q11EdgeS000G037082P07LogY
  have hBridge10 : (q11EdgeS000G037082P07LogY ^ 2) = N3.frac (38972483426374367285025) (4006437624333703479529249) := hBridge9.trans hBridge8
  have hInt11 : (4006437624333703479529249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4006437624333703479529249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16051542437676689727402752016378679906394646504001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38972483426374367285025 : Int) * (38972483426374367285025 : Int) * (16051542437676689727402752016378679906394646504001 : Int) = (1518854464419024743097887011855396989589250625 : Int) * 4006437624333703479529249 * 4006437624333703479529249 := rfl
  have hBridge15 : (q11EdgeS000G037082P07LogP1 * (q11EdgeS000G037082P07LogY ^ 2)) = N3.frac (1518854464419024743097887011855396989589250625) (16051542437676689727402752016378679906394646504001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16051542437676689727402752016378679906394646504001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16051542437676689727402752016378679906394646504001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1518854464419024743097887011855396989589250625 : Int) * 16051542437676689727402752016378679906394646504001 = (1518854464419024743097887011855396989589250625 : Int) * 16051542437676689727402752016378679906394646504001 := rfl
  have hBridge19 : (q11EdgeS000G037082P07LogP1 * (q11EdgeS000G037082P07LogY ^ 2)) = q11EdgeS000G037082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P07LogY ^ 2) 1 q11EdgeS000G037082P07LogP1 q11EdgeS000G037082P07LogP2 q11EdgeS000G037082P07LogP1_exact hBridge19
theorem q11EdgeS000G037082P07LogP3_exact : (q11EdgeS000G037082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G037082P07LogP3 := by
  have hBridge1 : q11EdgeS000G037082P07LogP3 = N3.frac (59193530441645157941658960222186978753859879489458727196405534390625) (64309503550897020434904804302397217752010319513917360780763781387075025249) := rfl
  have hBridge2 : q11EdgeS000G037082P07LogP2 = N3.frac (1518854464419024743097887011855396989589250625) (16051542437676689727402752016378679906394646504001) := rfl
  have hBridge3 : q11EdgeS000G037082P07LogY = N3.frac (-197414496495) (2001608759057) := rfl
  have hInt4 : (2001608759057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001608759057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4006437624333703479529249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197414496495 : Int) * (-197414496495 : Int) * (4006437624333703479529249 : Int) = (38972483426374367285025 : Int) * 2001608759057 * 2001608759057 := rfl
  have hBridge8 : (q11EdgeS000G037082P07LogY * q11EdgeS000G037082P07LogY) = N3.frac (38972483426374367285025) (4006437624333703479529249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P07LogY ^ 2) = (q11EdgeS000G037082P07LogY * q11EdgeS000G037082P07LogY) := pow_two q11EdgeS000G037082P07LogY
  have hBridge10 : (q11EdgeS000G037082P07LogY ^ 2) = N3.frac (38972483426374367285025) (4006437624333703479529249) := hBridge9.trans hBridge8
  have hInt11 : (16051542437676689727402752016378679906394646504001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4006437624333703479529249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64309503550897020434904804302397217752010319513917360780763781387075025249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1518854464419024743097887011855396989589250625 : Int) * (38972483426374367285025 : Int) * (64309503550897020434904804302397217752010319513917360780763781387075025249 : Int) = (59193530441645157941658960222186978753859879489458727196405534390625 : Int) * 16051542437676689727402752016378679906394646504001 * 4006437624333703479529249 := rfl
  have hBridge15 : (q11EdgeS000G037082P07LogP2 * (q11EdgeS000G037082P07LogY ^ 2)) = N3.frac (59193530441645157941658960222186978753859879489458727196405534390625) (64309503550897020434904804302397217752010319513917360780763781387075025249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (64309503550897020434904804302397217752010319513917360780763781387075025249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (64309503550897020434904804302397217752010319513917360780763781387075025249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (59193530441645157941658960222186978753859879489458727196405534390625 : Int) * 64309503550897020434904804302397217752010319513917360780763781387075025249 = (59193530441645157941658960222186978753859879489458727196405534390625 : Int) * 64309503550897020434904804302397217752010319513917360780763781387075025249 := rfl
  have hBridge19 : (q11EdgeS000G037082P07LogP2 * (q11EdgeS000G037082P07LogY ^ 2)) = q11EdgeS000G037082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P07LogY ^ 2) 2 q11EdgeS000G037082P07LogP2 q11EdgeS000G037082P07LogP3 q11EdgeS000G037082P07LogP2_exact hBridge19
theorem q11EdgeS000G037082P07LogP4_exact : (q11EdgeS000G037082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G037082P07LogP4 := by
  have hBridge1 : q11EdgeS000G037082P07LogP4 = N3.frac (2306918884085602499336939489176631489240662896933277468196712482620616292129952549062890625) (257652014628535726721632380550151809992251898112825733822563551009148567870264400470932211309008001) := rfl
  have hBridge2 : q11EdgeS000G037082P07LogP3 = N3.frac (59193530441645157941658960222186978753859879489458727196405534390625) (64309503550897020434904804302397217752010319513917360780763781387075025249) := rfl
  have hBridge3 : q11EdgeS000G037082P07LogY = N3.frac (-197414496495) (2001608759057) := rfl
  have hInt4 : (2001608759057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001608759057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4006437624333703479529249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197414496495 : Int) * (-197414496495 : Int) * (4006437624333703479529249 : Int) = (38972483426374367285025 : Int) * 2001608759057 * 2001608759057 := rfl
  have hBridge8 : (q11EdgeS000G037082P07LogY * q11EdgeS000G037082P07LogY) = N3.frac (38972483426374367285025) (4006437624333703479529249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P07LogY ^ 2) = (q11EdgeS000G037082P07LogY * q11EdgeS000G037082P07LogY) := pow_two q11EdgeS000G037082P07LogY
  have hBridge10 : (q11EdgeS000G037082P07LogY ^ 2) = N3.frac (38972483426374367285025) (4006437624333703479529249) := hBridge9.trans hBridge8
  have hInt11 : (64309503550897020434904804302397217752010319513917360780763781387075025249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4006437624333703479529249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (257652014628535726721632380550151809992251898112825733822563551009148567870264400470932211309008001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (59193530441645157941658960222186978753859879489458727196405534390625 : Int) * (38972483426374367285025 : Int) * (257652014628535726721632380550151809992251898112825733822563551009148567870264400470932211309008001 : Int) = (2306918884085602499336939489176631489240662896933277468196712482620616292129952549062890625 : Int) * 64309503550897020434904804302397217752010319513917360780763781387075025249 * 4006437624333703479529249 := rfl
  have hBridge15 : (q11EdgeS000G037082P07LogP3 * (q11EdgeS000G037082P07LogY ^ 2)) = N3.frac (2306918884085602499336939489176631489240662896933277468196712482620616292129952549062890625) (257652014628535726721632380550151809992251898112825733822563551009148567870264400470932211309008001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (257652014628535726721632380550151809992251898112825733822563551009148567870264400470932211309008001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (257652014628535726721632380550151809992251898112825733822563551009148567870264400470932211309008001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2306918884085602499336939489176631489240662896933277468196712482620616292129952549062890625 : Int) * 257652014628535726721632380550151809992251898112825733822563551009148567870264400470932211309008001 = (2306918884085602499336939489176631489240662896933277468196712482620616292129952549062890625 : Int) * 257652014628535726721632380550151809992251898112825733822563551009148567870264400470932211309008001 := rfl
  have hBridge19 : (q11EdgeS000G037082P07LogP3 * (q11EdgeS000G037082P07LogY ^ 2)) = q11EdgeS000G037082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P07LogY ^ 2) 3 q11EdgeS000G037082P07LogP3 q11EdgeS000G037082P07LogP4 q11EdgeS000G037082P07LogP3_exact hBridge19
theorem q11EdgeS000G037082P07LogP5_exact : (q11EdgeS000G037082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G037082P07LogP5 := by
  have hBridge1 : q11EdgeS000G037082P07LogP5 = N3.frac (89906357976016193530041079918869301500197197979287251824711781820963090525689357574896929324738033721259775390625) (1032266725393143293354993479905753925244991961830988333673320757615728322991349619608761851225696826295249139875616654521249) := rfl
  have hBridge2 : q11EdgeS000G037082P07LogP4 = N3.frac (2306918884085602499336939489176631489240662896933277468196712482620616292129952549062890625) (257652014628535726721632380550151809992251898112825733822563551009148567870264400470932211309008001) := rfl
  have hBridge3 : q11EdgeS000G037082P07LogY = N3.frac (-197414496495) (2001608759057) := rfl
  have hInt4 : (2001608759057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001608759057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4006437624333703479529249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197414496495 : Int) * (-197414496495 : Int) * (4006437624333703479529249 : Int) = (38972483426374367285025 : Int) * 2001608759057 * 2001608759057 := rfl
  have hBridge8 : (q11EdgeS000G037082P07LogY * q11EdgeS000G037082P07LogY) = N3.frac (38972483426374367285025) (4006437624333703479529249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P07LogY ^ 2) = (q11EdgeS000G037082P07LogY * q11EdgeS000G037082P07LogY) := pow_two q11EdgeS000G037082P07LogY
  have hBridge10 : (q11EdgeS000G037082P07LogY ^ 2) = N3.frac (38972483426374367285025) (4006437624333703479529249) := hBridge9.trans hBridge8
  have hInt11 : (257652014628535726721632380550151809992251898112825733822563551009148567870264400470932211309008001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4006437624333703479529249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1032266725393143293354993479905753925244991961830988333673320757615728322991349619608761851225696826295249139875616654521249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2306918884085602499336939489176631489240662896933277468196712482620616292129952549062890625 : Int) * (38972483426374367285025 : Int) * (1032266725393143293354993479905753925244991961830988333673320757615728322991349619608761851225696826295249139875616654521249 : Int) = (89906357976016193530041079918869301500197197979287251824711781820963090525689357574896929324738033721259775390625 : Int) * 257652014628535726721632380550151809992251898112825733822563551009148567870264400470932211309008001 * 4006437624333703479529249 := rfl
  have hBridge15 : (q11EdgeS000G037082P07LogP4 * (q11EdgeS000G037082P07LogY ^ 2)) = N3.frac (89906357976016193530041079918869301500197197979287251824711781820963090525689357574896929324738033721259775390625) (1032266725393143293354993479905753925244991961830988333673320757615728322991349619608761851225696826295249139875616654521249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1032266725393143293354993479905753925244991961830988333673320757615728322991349619608761851225696826295249139875616654521249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1032266725393143293354993479905753925244991961830988333673320757615728322991349619608761851225696826295249139875616654521249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (89906357976016193530041079918869301500197197979287251824711781820963090525689357574896929324738033721259775390625 : Int) * 1032266725393143293354993479905753925244991961830988333673320757615728322991349619608761851225696826295249139875616654521249 = (89906357976016193530041079918869301500197197979287251824711781820963090525689357574896929324738033721259775390625 : Int) * 1032266725393143293354993479905753925244991961830988333673320757615728322991349619608761851225696826295249139875616654521249 := rfl
  have hBridge19 : (q11EdgeS000G037082P07LogP4 * (q11EdgeS000G037082P07LogY ^ 2)) = q11EdgeS000G037082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P07LogY ^ 2) 4 q11EdgeS000G037082P07LogP4 q11EdgeS000G037082P07LogP5 q11EdgeS000G037082P07LogP4_exact hBridge19
theorem q11EdgeS000G037082P07LogP6_exact : (q11EdgeS000G037082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G037082P07LogP6 := by
  have hBridge1 : q11EdgeS000G037082P07LogP6 = N3.frac (3503874046145972006999101356674551727242578381649860097541286358894622971833610218143093756578496972519137184505200408016979590087890625) (4135712246962836480186670758054775101318922834676043693305881176094127218302522966687047294990141523951491732584641383643126917986488109513987512001) := rfl
  have hBridge2 : q11EdgeS000G037082P07LogP5 = N3.frac (89906357976016193530041079918869301500197197979287251824711781820963090525689357574896929324738033721259775390625) (1032266725393143293354993479905753925244991961830988333673320757615728322991349619608761851225696826295249139875616654521249) := rfl
  have hBridge3 : q11EdgeS000G037082P07LogY = N3.frac (-197414496495) (2001608759057) := rfl
  have hInt4 : (2001608759057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001608759057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4006437624333703479529249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197414496495 : Int) * (-197414496495 : Int) * (4006437624333703479529249 : Int) = (38972483426374367285025 : Int) * 2001608759057 * 2001608759057 := rfl
  have hBridge8 : (q11EdgeS000G037082P07LogY * q11EdgeS000G037082P07LogY) = N3.frac (38972483426374367285025) (4006437624333703479529249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P07LogY ^ 2) = (q11EdgeS000G037082P07LogY * q11EdgeS000G037082P07LogY) := pow_two q11EdgeS000G037082P07LogY
  have hBridge10 : (q11EdgeS000G037082P07LogY ^ 2) = N3.frac (38972483426374367285025) (4006437624333703479529249) := hBridge9.trans hBridge8
  have hInt11 : (1032266725393143293354993479905753925244991961830988333673320757615728322991349619608761851225696826295249139875616654521249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4006437624333703479529249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4135712246962836480186670758054775101318922834676043693305881176094127218302522966687047294990141523951491732584641383643126917986488109513987512001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (89906357976016193530041079918869301500197197979287251824711781820963090525689357574896929324738033721259775390625 : Int) * (38972483426374367285025 : Int) * (4135712246962836480186670758054775101318922834676043693305881176094127218302522966687047294990141523951491732584641383643126917986488109513987512001 : Int) = (3503874046145972006999101356674551727242578381649860097541286358894622971833610218143093756578496972519137184505200408016979590087890625 : Int) * 1032266725393143293354993479905753925244991961830988333673320757615728322991349619608761851225696826295249139875616654521249 * 4006437624333703479529249 := rfl
  have hBridge15 : (q11EdgeS000G037082P07LogP5 * (q11EdgeS000G037082P07LogY ^ 2)) = N3.frac (3503874046145972006999101356674551727242578381649860097541286358894622971833610218143093756578496972519137184505200408016979590087890625) (4135712246962836480186670758054775101318922834676043693305881176094127218302522966687047294990141523951491732584641383643126917986488109513987512001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4135712246962836480186670758054775101318922834676043693305881176094127218302522966687047294990141523951491732584641383643126917986488109513987512001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4135712246962836480186670758054775101318922834676043693305881176094127218302522966687047294990141523951491732584641383643126917986488109513987512001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3503874046145972006999101356674551727242578381649860097541286358894622971833610218143093756578496972519137184505200408016979590087890625 : Int) * 4135712246962836480186670758054775101318922834676043693305881176094127218302522966687047294990141523951491732584641383643126917986488109513987512001 = (3503874046145972006999101356674551727242578381649860097541286358894622971833610218143093756578496972519137184505200408016979590087890625 : Int) * 4135712246962836480186670758054775101318922834676043693305881176094127218302522966687047294990141523951491732584641383643126917986488109513987512001 := rfl
  have hBridge19 : (q11EdgeS000G037082P07LogP5 * (q11EdgeS000G037082P07LogY ^ 2)) = q11EdgeS000G037082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P07LogY ^ 2) 5 q11EdgeS000G037082P07LogP5 q11EdgeS000G037082P07LogP6 q11EdgeS000G037082P07LogP5_exact hBridge19
def q11EdgeS000G037082P07LogPositive : QI := ⟨((34033182983 : Rat) / 68719476736), ((272265463865 : Rat) / 549755813888)⟩
theorem q11EdgeS000G037082P07LogPositive_exact : logPos q11EdgeS000G037082P07LogArgument q11EdgeS000G037082P07LogK = q11EdgeS000G037082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G037082P07LogArgument q11EdgeS000G037082P07LogK q11EdgeS000G037082P07LogDown q11EdgeS000G037082P07LogUp q11EdgeS000G037082P07LogY q11EdgeS000G037082P07LogH0 q11EdgeS000G037082P07LogP6 q11EdgeS000G037082P07LogPositive
    q11EdgeS000G037082P07LogDown_exact q11EdgeS000G037082P07LogUp_exact q11EdgeS000G037082P07LogY_exact q11EdgeS000G037082P07LogH0_exact q11EdgeS000G037082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082P07LogDown = N3.frac (902097131281) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G037082P07LogUp = N3.frac (451048565641) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G037082P07LogY = N3.frac (-197414496495) (2001608759057) := rfl
  have hBridge7 : q11EdgeS000G037082P07LogH0 = N3.frac (79743780306617994451450419927278900026433256939795464010245254417306037613552028164628837485319415719553119456919691835141148) (79484537855272033588334497952743052243864381060986101692845698336411080870333920709874662544378655624734183770422482398136173) := rfl
  have hBridge8 : q11EdgeS000G037082P07LogP6 = N3.frac (3503874046145972006999101356674551727242578381649860097541286358894622971833610218143093756578496972519137184505200408016979590087890625) (4135712246962836480186670758054775101318922834676043693305881176094127218302522966687047294990141523951491732584641383643126917986488109513987512001) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (902097131281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 902097131280 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G037082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2001608759057 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2001608759056 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-197414496495 : Int) * 1 < (0 : Int) * 2001608759057 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197414496494 rfl
  have hBridge16 : q11EdgeS000G037082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G037082P07LogY) = N3.frac (197414496495) (2001608759057) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-197414496495) (2001608759057))
  have hInt18 : (2001608759057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (79484537855272033588334497952743052243864381060986101692845698336411080870333920709874662544378655624734183770422482398136173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (159096947180710195415903037238613127831019903117683764046140885222124352899893150557305655821460399076142142652203134373546770648233068861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-197414496495 : Int) * (79743780306617994451450419927278900026433256939795464010245254417306037613552028164628837485319415719553119456919691835141148 : Int) * (159096947180710195415903037238613127831019903117683764046140885222124352899893150557305655821460399076142142652203134373546770648233068861 : Int) = (-15742578237838888090939788372400078564155763609492686055867460422255646029802905028606260920721514408523167203994388807284952279676276260 : Int) * 2001608759057 * 79484537855272033588334497952743052243864381060986101692845698336411080870333920709874662544378655624734183770422482398136173 := rfl
  have hBridge22 : (q11EdgeS000G037082P07LogY * q11EdgeS000G037082P07LogH0) = N3.frac (-15742578237838888090939788372400078564155763609492686055867460422255646029802905028606260920721514408523167203994388807284952279676276260) (159096947180710195415903037238613127831019903117683764046140885222124352899893150557305655821460399076142142652203134373546770648233068861) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (159096947180710195415903037238613127831019903117683764046140885222124352899893150557305655821460399076142142652203134373546770648233068861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (159096947180710195415903037238613127831019903117683764046140885222124352899893150557305655821460399076142142652203134373546770648233068861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-15742578237838888090939788372400078564155763609492686055867460422255646029802905028606260920721514408523167203994388807284952279676276260 : Int) * (159096947180710195415903037238613127831019903117683764046140885222124352899893150557305655821460399076142142652203134373546770648233068861 : Int) = (-31485156475677776181879576744800157128311527218985372111734920844511292059605810057212521841443028817046334407988777614569904559352552520 : Int) * 1 * 159096947180710195415903037238613127831019903117683764046140885222124352899893150557305655821460399076142142652203134373546770648233068861 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G037082P07LogY * q11EdgeS000G037082P07LogH0)) = N3.frac (-31485156475677776181879576744800157128311527218985372111734920844511292059605810057212521841443028817046334407988777614569904559352552520) (159096947180710195415903037238613127831019903117683764046140885222124352899893150557305655821460399076142142652203134373546770648233068861) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2001608759057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4135712246962836480186670758054775101318922834676043693305881176094127218302522966687047294990141523951491732584641383643126917986488109513987512001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8278077858460120244303251823742247877784190579107856585564295918801661675652000333362702886600685788805352209922738931131286728058087477977778459280116504943057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (197414496495 : Int) * (3503874046145972006999101356674551727242578381649860097541286358894622971833610218143093756578496972519137184505200408016979590087890625 : Int) * (8278077858460120244303251823742247877784190579107856585564295918801661675652000333362702886600685788805352209922738931131286728058087477977778459280116504943057 : Int) = (691715530601805459034092210245378036813426185938979078543304634015793858747392728132805967816522073773747319030926054257740587187892420531005859375 : Int) * 2001608759057 * 4135712246962836480186670758054775101318922834676043693305881176094127218302522966687047294990141523951491732584641383643126917986488109513987512001 := rfl
  have hBridge32 : ((-q11EdgeS000G037082P07LogY) * q11EdgeS000G037082P07LogP6) = N3.frac (691715530601805459034092210245378036813426185938979078543304634015793858747392728132805967816522073773747319030926054257740587187892420531005859375) (8278077858460120244303251823742247877784190579107856585564295918801661675652000333362702886600685788805352209922738931131286728058087477977778459280116504943057) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2001608759057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2001608759057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4006437624333703479529249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-197414496495 : Int) * (-197414496495 : Int) * (4006437624333703479529249 : Int) = (38972483426374367285025 : Int) * 2001608759057 * 2001608759057 := rfl
  have hBridge37 : (q11EdgeS000G037082P07LogY * q11EdgeS000G037082P07LogY) = N3.frac (38972483426374367285025) (4006437624333703479529249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G037082P07LogY ^ 2) = (q11EdgeS000G037082P07LogY * q11EdgeS000G037082P07LogY) := pow_two q11EdgeS000G037082P07LogY
  have hBridge39 : (q11EdgeS000G037082P07LogY ^ 2) = N3.frac (38972483426374367285025) (4006437624333703479529249) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4006437624333703479529249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4006437624333703479529249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4006437624333703479529249 - (38972483426374367285025 : Int) * 1) * (4006437624333703479529249 : Int) = (3967465140907329112244224 : Int) * 1 * 4006437624333703479529249 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G037082P07LogY ^ 2)) = N3.frac (3967465140907329112244224) (4006437624333703479529249) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (8278077858460120244303251823742247877784190579107856585564295918801661675652000333362702886600685788805352209922738931131286728058087477977778459280116504943057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4006437624333703479529249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (8197553142392756787031468569203103725155877415826136086734368306432925491964580623163695285053872049816271007555650584521494598809070510301442425889351356383232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3967465140907329112244224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (691715530601805459034092210245378036813426185938979078543304634015793858747392728132805967816522073773747319030926054257740587187892420531005859375 : Int) * 4006437624333703479529249 * (8197553142392756787031468569203103725155877415826136086734368306432925491964580623163695285053872049816271007555650584521494598809070510301442425889351356383232 : Int) = (691715530601805459034092210245378036813426185938979078543304634015793858747392728132805967816522073773747319030926054257740587187892420531005859375 : Int) * 8278077858460120244303251823742247877784190579107856585564295918801661675652000333362702886600685788805352209922738931131286728058087477977778459280116504943057 * (3967465140907329112244224 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G037082P07LogY) * q11EdgeS000G037082P07LogP6) / ((1 : Rat) - (q11EdgeS000G037082P07LogY ^ 2))) = N3.frac (691715530601805459034092210245378036813426185938979078543304634015793858747392728132805967816522073773747319030926054257740587187892420531005859375) (8197553142392756787031468569203103725155877415826136086734368306432925491964580623163695285053872049816271007555650584521494598809070510301442425889351356383232) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (8197553142392756787031468569203103725155877415826136086734368306432925491964580623163695285053872049816271007555650584521494598809070510301442425889351356383232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (4098776571196378393515734284601551862577938707913068043367184153216462745982290311581847642526936024908135503777825292260747299404535255150721212944675678191616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (691715530601805459034092210245378036813426185938979078543304634015793858747392728132805967816522073773747319030926054257740587187892420531005859375 : Int) * (4098776571196378393515734284601551862577938707913068043367184153216462745982290311581847642526936024908135503777825292260747299404535255150721212944675678191616 : Int) = (691715530601805459034092210245378036813426185938979078543304634015793858747392728132805967816522073773747319030926054257740587187892420531005859375 : Int) * 1 * 8197553142392756787031468569203103725155877415826136086734368306432925491964580623163695285053872049816271007555650584521494598809070510301442425889351356383232 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G037082P07LogY) * q11EdgeS000G037082P07LogP6) / ((1 : Rat) - (q11EdgeS000G037082P07LogY ^ 2)))) = N3.frac (691715530601805459034092210245378036813426185938979078543304634015793858747392728132805967816522073773747319030926054257740587187892420531005859375) (4098776571196378393515734284601551862577938707913068043367184153216462745982290311581847642526936024908135503777825292260747299404535255150721212944675678191616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G037082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G037082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G037082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G037082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((451048565641 : Int) * 1099511627776 - (902097131281 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G037082P07LogUp - q11EdgeS000G037082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (902097131281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (902097131281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (902097131281 : Int) = (1 : Int) * 1099511627776 * (902097131281 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G037082P07LogUp - q11EdgeS000G037082P07LogDown) / q11EdgeS000G037082P07LogDown) = N3.frac (1) (902097131281) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (159096947180710195415903037238613127831019903117683764046140885222124352899893150557305655821460399076142142652203134373546770648233068861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4098776571196378393515734284601551862577938707913068043367184153216462745982290311581847642526936024908135503777825292260747299404535255150721212944675678191616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (315605795982121136300711539914319493418501280509306239339273179797667631440636353991802268474574073917926433790892547504077542054149214646605533396740027220754432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-31485156475677776181879576744800157128311527218985372111734920844511292059605810057212521841443028817046334407988777614569904559352552520 : Int) * 4098776571196378393515734284601551862577938707913068043367184153216462745982290311581847642526936024908135503777825292260747299404535255150721212944675678191616 - (691715530601805459034092210245378036813426185938979078543304634015793858747392728132805967816522073773747319030926054257740587187892420531005859375 : Int) * 159096947180710195415903037238613127831019903117683764046140885222124352899893150557305655821460399076142142652203134373546770648233068861) * (315605795982121136300711539914319493418501280509306239339273179797667631440636353991802268474574073917926433790892547504077542054149214646605533396740027220754432 : Int) = (-62458130386685379069994697784998012971257507227384159640670833896006537262170177902221950479381376119890146498602406557609521159081923066724455688385027464494115 : Int) * 159096947180710195415903037238613127831019903117683764046140885222124352899893150557305655821460399076142142652203134373546770648233068861 * 4098776571196378393515734284601551862577938707913068043367184153216462745982290311581847642526936024908135503777825292260747299404535255150721212944675678191616 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G037082P07LogY * q11EdgeS000G037082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G037082P07LogY) * q11EdgeS000G037082P07LogP6) / ((1 : Rat) - (q11EdgeS000G037082P07LogY ^ 2))))) = N3.frac (-62458130386685379069994697784998012971257507227384159640670833896006537262170177902221950479381376119890146498602406557609521159081923066724455688385027464494115) (315605795982121136300711539914319493418501280509306239339273179797667631440636353991802268474574073917926433790892547504077542054149214646605533396740027220754432) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G037082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (315605795982121136300711539914319493418501280509306239339273179797667631440636353991802268474574073917926433790892547504077542054149214646605533396740027220754432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (150492570868549888754230279881629702290774002318051452321659650706132713051145722385312208401953732451403824706503175498999377276491744349768416117067350016000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-62458130386685379069994697784998012971257507227384159640670833896006537262170177902221950479381376119890146498602406557609521159081923066724455688385027464494115 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 315605795982121136300711539914319493418501280509306239339273179797667631440636353991802268474574073917926433790892547504077542054149214646605533396740027220754432) * (150492570868549888754230279881629702290774002318051452321659650706132713051145722385312208401953732451403824706503175498999377276491744349768416117067350016000000000000000000000 : Int) = (74531143792485810308573977072690744154639906690238866091225446446045746970119821364703262202592377290682791208396443777056959822584668502548350392314065601004113471286822791297 : Int) * 315605795982121136300711539914319493418501280509306239339273179797667631440636353991802268474574073917926433790892547504077542054149214646605533396740027220754432 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G037082P07LogY * q11EdgeS000G037082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G037082P07LogY) * q11EdgeS000G037082P07LogP6) / ((1 : Rat) - (q11EdgeS000G037082P07LogY ^ 2))))) + ((q11EdgeS000G037082P07LogK : Rat) * L2.lo)) = N3.frac (74531143792485810308573977072690744154639906690238866091225446446045746970119821364703262202592377290682791208396443777056959822584668502548350392314065601004113471286822791297) (150492570868549888754230279881629702290774002318051452321659650706132713051145722385312208401953732451403824706503175498999377276491744349768416117067350016000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (159096947180710195415903037238613127831019903117683764046140885222124352899893150557305655821460399076142142652203134373546770648233068861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4098776571196378393515734284601551862577938707913068043367184153216462745982290311581847642526936024908135503777825292260747299404535255150721212944675678191616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (315605795982121136300711539914319493418501280509306239339273179797667631440636353991802268474574073917926433790892547504077542054149214646605533396740027220754432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-31485156475677776181879576744800157128311527218985372111734920844511292059605810057212521841443028817046334407988777614569904559352552520 : Int) * 4098776571196378393515734284601551862577938707913068043367184153216462745982290311581847642526936024908135503777825292260747299404535255150721212944675678191616 + (691715530601805459034092210245378036813426185938979078543304634015793858747392728132805967816522073773747319030926054257740587187892420531005859375 : Int) * 159096947180710195415903037238613127831019903117683764046140885222124352899893150557305655821460399076142142652203134373546770648233068861) * (315605795982121136300711539914319493418501280509306239339273179797667631440636353991802268474574073917926433790892547504077542054149214646605533396740027220754432 : Int) = (-62458130386578854878282019744306762770879719009714892008036231117910868348531745647974851999248924000846402099241249470478758546726231016297520255623252562150365 : Int) * 159096947180710195415903037238613127831019903117683764046140885222124352899893150557305655821460399076142142652203134373546770648233068861 * 4098776571196378393515734284601551862577938707913068043367184153216462745982290311581847642526936024908135503777825292260747299404535255150721212944675678191616 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G037082P07LogY * q11EdgeS000G037082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G037082P07LogY) * q11EdgeS000G037082P07LogP6) / ((1 : Rat) - (q11EdgeS000G037082P07LogY ^ 2))))) = N3.frac (-62458130386578854878282019744306762770879719009714892008036231117910868348531745647974851999248924000846402099241249470478758546726231016297520255623252562150365) (315605795982121136300711539914319493418501280509306239339273179797667631440636353991802268474574073917926433790892547504077542054149214646605533396740027220754432) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (315605795982121136300711539914319493418501280509306239339273179797667631440636353991802268474574073917926433790892547504077542054149214646605533396740027220754432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (902097131281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (315605795982121136300711539914319493418501280509306239339273179797667631440636353991802268474574073917926433790892547504077542054149214646605533396740027220754432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-62458130386578854878282019744306762770879719009714892008036231117910868348531745647974851999248924000846402099241249470478758546726231016297520255623252562150365 : Int) * 902097131281 + (1 : Int) * 315605795982121136300711539914319493418501280509306239339273179797667631440636353991802268474574073917926433790892547504077542054149214646605533396740027220754432) * (315605795982121136300711539914319493418501280509306239339273179797667631440636353991802268474574073917926433790892547504077542054149214646605533396740027220754432 : Int) = (-62458130386228996991544309822327845567297299281110477084149874532516510211168538586803547631357451634444351831597786242811006014510895680637706495140072545584093 : Int) * 315605795982121136300711539914319493418501280509306239339273179797667631440636353991802268474574073917926433790892547504077542054149214646605533396740027220754432 * 902097131281 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G037082P07LogY * q11EdgeS000G037082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G037082P07LogY) * q11EdgeS000G037082P07LogP6) / ((1 : Rat) - (q11EdgeS000G037082P07LogY ^ 2))))) + ((q11EdgeS000G037082P07LogUp - q11EdgeS000G037082P07LogDown) / q11EdgeS000G037082P07LogDown)) = N3.frac (-62458130386228996991544309822327845567297299281110477084149874532516510211168538586803547631357451634444351831597786242811006014510895680637706495140072545584093) (315605795982121136300711539914319493418501280509306239339273179797667631440636353991802268474574073917926433790892547504077542054149214646605533396740027220754432) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G037082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (315605795982121136300711539914319493418501280509306239339273179797667631440636353991802268474574073917926433790892547504077542054149214646605533396740027220754432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (150492570868549888754230279881629702290774002318051452321659650706132713051145722385312208401953732451403824706503175498999377276491744349768416117067350016000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-62458130386228996991544309822327845567297299281110477084149874532516510211168538586803547631357451634444351831597786242811006014510895680637706495140072545584093 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 315605795982121136300711539914319493418501280509306239339273179797667631440636353991802268474574073917926433790892547504077542054149214646605533396740027220754432) * (150492570868549888754230279881629702290774002318051452321659650706132713051145722385312208401953732451403824706503175498999377276491744349768416117067350016000000000000000000000 : Int) = (74531143792703430242067588293361581814600138226240072513048690847977191753493135504649279696538720159219548169970614075021266452891827894710113934155145376602938703504964360063 : Int) * 315605795982121136300711539914319493418501280509306239339273179797667631440636353991802268474574073917926433790892547504077542054149214646605533396740027220754432 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G037082P07LogY * q11EdgeS000G037082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G037082P07LogY) * q11EdgeS000G037082P07LogP6) / ((1 : Rat) - (q11EdgeS000G037082P07LogY ^ 2))))) + ((q11EdgeS000G037082P07LogUp - q11EdgeS000G037082P07LogDown) / q11EdgeS000G037082P07LogDown)) + ((q11EdgeS000G037082P07LogK : Rat) * L2.hi)) = N3.frac (74531143792703430242067588293361581814600138226240072513048690847977191753493135504649279696538720159219548169970614075021266452891827894710113934155145376602938703504964360063) (150492570868549888754230279881629702290774002318051452321659650706132713051145722385312208401953732451403824706503175498999377276491744349768416117067350016000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (150492570868549888754230279881629702290774002318051452321659650706132713051145722385312208401953732451403824706503175498999377276491744349768416117067350016000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (544530927728 : Int) * 150492570868549888754230279881629702290774002318051452321659650706132713051145722385312208401953732451403824706503175498999377276491744349768416117067350016000000000000000000000 ≤ (74531143792485810308573977072690744154639906690238866091225446446045746970119821364703262202592377290682791208396443777056959822584668502548350392314065601004113471286822791297 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59933588370325892015387768761266570681108412272692064809196872848271098674431653549337582392948136615454466793433293137569516905895393817014909509504899238384364638220396265472 rfl
  have hInt115 : (74531143792485810308573977072690744154639906690238866091225446446045746970119821364703262202592377290682791208396443777056959822584668502548350392314065601004113471286822791297 : Int) * 1099511627776 < ((544530927728 : Int)+1) * 150492570868549888754230279881629702290774002318051452321659650706132713051145722385312208401953732451403824706503175498999377276491744349768416117067350016000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90558982498223996738842511120363131609665590045359387512462777857861614376714068835974626009005595835949357913069882361429860370596350532753506607562450777615635361779603734527 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G037082P07LogY * q11EdgeS000G037082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G037082P07LogY) * q11EdgeS000G037082P07LogP6) / ((1 : Rat) - (q11EdgeS000G037082P07LogY ^ 2))))) + ((q11EdgeS000G037082P07LogK : Rat) * L2.lo))) = N3.frac (544530927728) 1099511627776 := root129_rdn_cert (544530927728 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (150492570868549888754230279881629702290774002318051452321659650706132713051145722385312208401953732451403824706503175498999377276491744349768416117067350016000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((544530927730 : Int)-1) * 150492570868549888754230279881629702290774002318051452321659650706132713051145722385312208401953732451403824706503175498999377276491744349768416117067350016000000000000000000000 < (74531143792703430242067588293361581814600138226240072513048690847977191753493135504649279696538720159219548169970614075021266452891827894710113934155145376602938703504964360063 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 148716664813841338997448543075953823964869628713300554608659674268394715915129090701541047378053226272566509758295839874784417771871016863743201366574685451894400029735295909887 rfl
  have hInt119 : (74531143792703430242067588293361581814600138226240072513048690847977191753493135504649279696538720159219548169970614075021266452891827894710113934155145376602938703504964360063 : Int) * 1099511627776 ≤ (544530927730 : Int) * 150492570868549888754230279881629702290774002318051452321659650706132713051145722385312208401953732451403824706503175498999377276491744349768416117067350016000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1775906054708549756781736805675878325904373604750897712999976437737997136016631683771161023900506178837314948207335624214959504620727486025214750492664564105599970264704090112 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G037082P07LogY * q11EdgeS000G037082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G037082P07LogY) * q11EdgeS000G037082P07LogP6) / ((1 : Rat) - (q11EdgeS000G037082P07LogY ^ 2))))) + ((q11EdgeS000G037082P07LogUp - q11EdgeS000G037082P07LogDown) / q11EdgeS000G037082P07LogDown)) + ((q11EdgeS000G037082P07LogK : Rat) * L2.hi))) = N3.frac (544530927730) 1099511627776 := root129_rup_cert (544530927730 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G037082P07LogPositive.lo = N3.frac (34033182983) (68719476736) := rfl
  have hBridge122 : q11EdgeS000G037082P07LogPositive.hi = N3.frac (272265463865) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (544530927728 : Int) * 68719476736 = (34033182983 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G037082P07LogY * q11EdgeS000G037082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G037082P07LogY) * q11EdgeS000G037082P07LogP6) / ((1 : Rat) - (q11EdgeS000G037082P07LogY ^ 2))))) + ((q11EdgeS000G037082P07LogK : Rat) * L2.lo))) = q11EdgeS000G037082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (544530927730 : Int) * 549755813888 = (272265463865 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G037082P07LogY * q11EdgeS000G037082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G037082P07LogY) * q11EdgeS000G037082P07LogP6) / ((1 : Rat) - (q11EdgeS000G037082P07LogY ^ 2))))) + ((q11EdgeS000G037082P07LogUp - q11EdgeS000G037082P07LogDown) / q11EdgeS000G037082P07LogDown)) + ((q11EdgeS000G037082P07LogK : Rat) * L2.hi))) = q11EdgeS000G037082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G037082P07LogValue : QI := ⟨((34033182983 : Rat) / 68719476736), ((272265463865 : Rat) / 549755813888)⟩
theorem q11EdgeS000G037082P07LogValue_exact : logI q11EdgeS000G037082P07LogArgument = q11EdgeS000G037082P07LogValue := by
  refine q11LogI082_exact q11EdgeS000G037082P07LogArgument q11EdgeS000G037082P07LogK q11EdgeS000G037082P07LogPositive q11EdgeS000G037082P07LogValue q11EdgeS000G037082P07LogK_exact q11EdgeS000G037082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082P07LogArgument = N3.frac (40127506289798896895007765418326420514649) (24454495103311146055780021377146156640625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24454495103311146055780021377146156640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24454495103311146055780021377146156640624 rfl
  have hInt7 : (0 : Int) * 24454495103311146055780021377146156640625 < (40127506289798896895007765418326420514649 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40127506289798896895007765418326420514648 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G037082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G037082P07LogPositive.lo = N3.frac (34033182983) (68719476736) := rfl
  have hBridge10 : q11EdgeS000G037082P07LogPositive.hi = N3.frac (272265463865) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G037082P07LogValue.lo = N3.frac (34033182983) (68719476736) := rfl
  have hBridge12 : q11EdgeS000G037082P07LogValue.hi = N3.frac (272265463865) (549755813888) := rfl
  have hInt13 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34033182983 : Int) * 68719476736 = (34033182983 : Int) * 68719476736 := rfl
  have hBridge16 : q11EdgeS000G037082P07LogPositive.lo = q11EdgeS000G037082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (272265463865 : Int) * 549755813888 = (272265463865 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G037082P07LogPositive.hi = q11EdgeS000G037082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G037082P07AtanMagnitude : Rat := ((200053827356275378907 : Rat) / 10294292103125000000)
def q11EdgeS000G037082P07AtanReduced : Rat := ((10294292103125000000 : Rat) / 200053827356275378907)
def q11EdgeS000G037082P07AtanRatio : Rat := ((10294292103125000000 : Rat) / 200053827356275378907)
def q11EdgeS000G037082P07AtanDown : Rat := ((56578242049 : Rat) / 1099511627776)
def q11EdgeS000G037082P07AtanUp : Rat := ((28289121025 : Rat) / 549755813888)
def q11EdgeS000G037082P07AtanIndex : Nat := 0
theorem q11EdgeS000G037082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G037082P07AtanArgument = q11EdgeS000G037082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS000G037082P07AtanArgument = N3.frac (200053827356275378907) (10294292103125000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (10294292103125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10294292103124999999 rfl
  have hInt5 : (0 : Int) * 10294292103125000000 ≤ (200053827356275378907 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 200053827356275378907 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G037082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G037082P07AtanMagnitude = N3.frac (200053827356275378907) (10294292103125000000) := rfl
  have hInt8 : (10294292103125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10294292103125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200053827356275378907 : Int) * 10294292103125000000 = (200053827356275378907 : Int) * 10294292103125000000 := rfl
  have hBridge11 : q11EdgeS000G037082P07AtanArgument = q11EdgeS000G037082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G037082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS000G037082P07AtanMagnitude = q11EdgeS000G037082P07AtanReduced := by
  have hBridge1 : q11EdgeS000G037082P07AtanMagnitude = N3.frac (200053827356275378907) (10294292103125000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (10294292103125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10294292103124999999 rfl
  have hInt5 : (1 : Int) * 10294292103125000000 < (200053827356275378907 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 189759535253150378906 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G037082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (10294292103125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (200053827356275378907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200053827356275378907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 10294292103125000000 * (200053827356275378907 : Int) = (10294292103125000000 : Int) * 1 * (200053827356275378907 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G037082P07AtanMagnitude) = N3.frac (10294292103125000000) (200053827356275378907) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G037082P07AtanReduced = N3.frac (10294292103125000000) (200053827356275378907) := rfl
  have hInt14 : (200053827356275378907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (200053827356275378907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (10294292103125000000 : Int) * 200053827356275378907 = (10294292103125000000 : Int) * 200053827356275378907 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G037082P07AtanMagnitude) = q11EdgeS000G037082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G037082P07AtanIndex_exact : atIdx q11EdgeS000G037082P07AtanReduced = q11EdgeS000G037082P07AtanIndex := by
  have hBridge1 : q11EdgeS000G037082P07AtanReduced = N3.frac (10294292103125000000) (200053827356275378907) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (200053827356275378907 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200053827356275378906 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (10294292103125000000 : Int) * 8 < (1 : Int) * 200053827356275378907 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117699490531275378906 rfl
  have hBridge13 : q11EdgeS000G037082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G037082P07AtanIndex]
theorem q11EdgeS000G037082P07AtanRatio_exact : (q11EdgeS000G037082P07AtanReduced - (q11EdgeS000G037082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS000G037082P07AtanReduced * ((q11EdgeS000G037082P07AtanIndex : Rat) / 4)) = q11EdgeS000G037082P07AtanRatio := by
  have hBridge1 : q11EdgeS000G037082P07AtanReduced = N3.frac (10294292103125000000) (200053827356275378907) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G037082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G037082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G037082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G037082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (200053827356275378907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (200053827356275378907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((10294292103125000000 : Int) * 1 - (0 : Int) * 200053827356275378907) * (200053827356275378907 : Int) = (10294292103125000000 : Int) * 200053827356275378907 * 1 := rfl
  have hBridge16 : (q11EdgeS000G037082P07AtanReduced - ((q11EdgeS000G037082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (10294292103125000000) (200053827356275378907) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (200053827356275378907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10294292103125000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 200053827356275378907 * 1 := rfl
  have hBridge22 : (q11EdgeS000G037082P07AtanReduced * ((q11EdgeS000G037082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G037082P07AtanReduced * ((q11EdgeS000G037082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (200053827356275378907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (200053827356275378907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (10294292103125000000 : Int) * 1 * (200053827356275378907 : Int) = (10294292103125000000 : Int) * 200053827356275378907 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G037082P07AtanReduced - ((q11EdgeS000G037082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G037082P07AtanReduced * ((q11EdgeS000G037082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (10294292103125000000) (200053827356275378907) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G037082P07AtanRatio = N3.frac (10294292103125000000) (200053827356275378907) := rfl
  have hInt35 : (200053827356275378907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (200053827356275378907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (10294292103125000000 : Int) * 200053827356275378907 = (10294292103125000000 : Int) * 200053827356275378907 := rfl
  have hBridge38 : ((q11EdgeS000G037082P07AtanReduced - ((q11EdgeS000G037082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G037082P07AtanReduced * ((q11EdgeS000G037082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G037082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G037082P07AtanDown_exact : rdn q11EdgeS000G037082P07AtanRatio = q11EdgeS000G037082P07AtanDown := by
  have hBridge1 : q11EdgeS000G037082P07AtanRatio = N3.frac (10294292103125000000) (200053827356275378907) := rfl
  have hInt2 : 0 < (200053827356275378907 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (56578242049 : Int) * 200053827356275378907 ≤ (10294292103125000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 116385059500564939557 rfl
  have hInt4 : (10294292103125000000 : Int) * 1099511627776 < ((56578242049 : Int)+1) * 200053827356275378907 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 83668767855710439349 rfl
  have hBridge5 : (rdn q11EdgeS000G037082P07AtanRatio) = N3.frac (56578242049) 1099511627776 := root129_rdn_cert (56578242049 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G037082P07AtanDown = N3.frac (56578242049) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (56578242049 : Int) * 1099511627776 = (56578242049 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G037082P07AtanRatio) = q11EdgeS000G037082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G037082P07AtanUp_exact : rup q11EdgeS000G037082P07AtanRatio = q11EdgeS000G037082P07AtanUp := by
  have hBridge1 : q11EdgeS000G037082P07AtanRatio = N3.frac (10294292103125000000) (200053827356275378907) := rfl
  have hInt2 : 0 < (200053827356275378907 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((56578242050 : Int)-1) * 200053827356275378907 < (10294292103125000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116385059500564939556 rfl
  have hInt4 : (10294292103125000000 : Int) * 1099511627776 ≤ (56578242050 : Int) * 200053827356275378907 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83668767855710439350 rfl
  have hBridge5 : (rup q11EdgeS000G037082P07AtanRatio) = N3.frac (56578242050) 1099511627776 := root129_rup_cert (56578242050 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G037082P07AtanUp = N3.frac (28289121025) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (56578242050 : Int) * 549755813888 = (28289121025 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G037082P07AtanRatio) = q11EdgeS000G037082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G037082P07AtanH0 : Rat := ((1277087290711515547483676912287013411989626013186481674284800993630054627387366769607666281899875936147628322088799982490579 : Rat) / (495 * 2 ^ 400))
def q11EdgeS000G037082P07AtanH1 : Rat := ((351878988653091170084040204941298405127410695437587443838336134054219812515184268212072347692036141 : Rat) / (495 * 2 ^ 320))
def q11EdgeS000G037082P07AtanH2 : Rat := ((174587708906349325430828745471729444309889420662671696303400884791763897299 : Rat) / (495 * 2 ^ 240))
def q11EdgeS000G037082P07AtanH3 : Rat := ((144391326175565069450556112918830917132415566620735 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G037082P07AtanH4 : Rat := ((13269374138500723836302327 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G037082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G037082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G037082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G037082P07AtanP1 : Rat := ((3201097473355231718401 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G037082P07AtanP2 : Rat := ((10247025033921248441331966975104127361996801 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G037082P07AtanP3 : Rat := ((32801725945493115977850858637246873472217737063893559601894835201 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G037082P07AtanP4 : Rat := ((105001522045808762769730493604699140317669473788208641452238940482810362837137934233601 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G037082P07AtanP5 : Rat := ((336120106919292091854493895807560194507011386216327567546851905406318171412731641620067170868738408184192001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G037082P07AtanP6 : Rat := ((1075953225003236253354372273571428034393667286701284663582963570844576739178623604170635381620339885809207965698133359638948710401 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G037082P07AtanH6_exact : hsum (-q11EdgeS000G037082P07AtanDown ^ 2) 6 0 = q11EdgeS000G037082P07AtanH6 := by
  have hBridge1 : q11EdgeS000G037082P07AtanDown = N3.frac (56578242049) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56578242049 : Int) * (56578242049 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3201097473355231718401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G037082P07AtanDown * q11EdgeS000G037082P07AtanDown) = N3.frac (3201097473355231718401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P07AtanDown ^ 2) = (q11EdgeS000G037082P07AtanDown * q11EdgeS000G037082P07AtanDown) := pow_two q11EdgeS000G037082P07AtanDown
  have hBridge8 : (q11EdgeS000G037082P07AtanDown ^ 2) = N3.frac (3201097473355231718401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082P07AtanDown ^ 2)) = N3.frac (-3201097473355231718401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3201097473355231718401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G037082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G037082P07AtanH5_exact : hsum (-q11EdgeS000G037082P07AtanDown ^ 2) 5 1 = q11EdgeS000G037082P07AtanH5 := by
  have hBridge1 : q11EdgeS000G037082P07AtanDown = N3.frac (56578242049) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56578242049 : Int) * (56578242049 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3201097473355231718401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G037082P07AtanDown * q11EdgeS000G037082P07AtanDown) = N3.frac (3201097473355231718401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P07AtanDown ^ 2) = (q11EdgeS000G037082P07AtanDown * q11EdgeS000G037082P07AtanDown) := pow_two q11EdgeS000G037082P07AtanDown
  have hBridge8 : (q11EdgeS000G037082P07AtanDown ^ 2) = N3.frac (3201097473355231718401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082P07AtanDown ^ 2)) = N3.frac (-3201097473355231718401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3201097473355231718401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G037082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3201097473355231718401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G037082P07AtanDown ^ 2)) * q11EdgeS000G037082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G037082P07AtanDown ^ 2)) * q11EdgeS000G037082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G037082P07AtanDown ^ 2)) * q11EdgeS000G037082P07AtanH6)) = q11EdgeS000G037082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G037082P07AtanDown ^ 2) 5 0 q11EdgeS000G037082P07AtanH6 q11EdgeS000G037082P07AtanH5 q11EdgeS000G037082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0a7c24c630dd188c : q11EdgeS000G037082P07AtanH4 = N3.frac (13269374138500723836302327) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G037082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P07AtanH4_exact : hsum (-q11EdgeS000G037082P07AtanDown ^ 2) 4 2 = q11EdgeS000G037082P07AtanH4 := by
  have hBridge1 : q11EdgeS000G037082P07AtanDown = N3.frac (56578242049) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56578242049 : Int) * (56578242049 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3201097473355231718401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G037082P07AtanDown * q11EdgeS000G037082P07AtanDown) = N3.frac (3201097473355231718401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P07AtanDown ^ 2) = (q11EdgeS000G037082P07AtanDown * q11EdgeS000G037082P07AtanDown) := pow_two q11EdgeS000G037082P07AtanDown
  have hBridge8 : (q11EdgeS000G037082P07AtanDown ^ 2) = N3.frac (3201097473355231718401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082P07AtanDown ^ 2)) = N3.frac (-3201097473355231718401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3201097473355231718401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082P07AtanH4 = N3.frac (13269374138500723836302327) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0a7c24c630dd188c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G037082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3201097473355231718401 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3201097473355231718401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G037082P07AtanDown ^ 2)) * q11EdgeS000G037082P07AtanH5) = N3.frac (-3201097473355231718401) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3201097473355231718401 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13269374138500723836302327 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G037082P07AtanDown ^ 2)) * q11EdgeS000G037082P07AtanH5)) = N3.frac (13269374138500723836302327) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13269374138500723836302327 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13269374138500723836302327 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G037082P07AtanDown ^ 2)) * q11EdgeS000G037082P07AtanH5)) = q11EdgeS000G037082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G037082P07AtanDown ^ 2) 4 1 q11EdgeS000G037082P07AtanH5 q11EdgeS000G037082P07AtanH4 q11EdgeS000G037082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_11a13e65536254eb : q11EdgeS000G037082P07AtanH3 = N3.frac (144391326175565069450556112918830917132415566620735) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G037082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P07AtanH3_exact : hsum (-q11EdgeS000G037082P07AtanDown ^ 2) 3 3 = q11EdgeS000G037082P07AtanH3 := by
  have hBridge1 : q11EdgeS000G037082P07AtanDown = N3.frac (56578242049) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56578242049 : Int) * (56578242049 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3201097473355231718401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G037082P07AtanDown * q11EdgeS000G037082P07AtanDown) = N3.frac (3201097473355231718401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P07AtanDown ^ 2) = (q11EdgeS000G037082P07AtanDown * q11EdgeS000G037082P07AtanDown) := pow_two q11EdgeS000G037082P07AtanDown
  have hBridge8 : (q11EdgeS000G037082P07AtanDown ^ 2) = N3.frac (3201097473355231718401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082P07AtanDown ^ 2)) = N3.frac (-3201097473355231718401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3201097473355231718401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082P07AtanH3 = N3.frac (144391326175565069450556112918830917132415566620735) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_11a13e65536254eb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G037082P07AtanH4 = N3.frac (13269374138500723836302327) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0a7c24c630dd188c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3201097473355231718401 : Int) * (13269374138500723836302327 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-42476560027759921658383645725871687645965019127 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G037082P07AtanDown ^ 2)) * q11EdgeS000G037082P07AtanH4) = N3.frac (-42476560027759921658383645725871687645965019127) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-42476560027759921658383645725871687645965019127 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144391326175565069450556112918830917132415566620735 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G037082P07AtanDown ^ 2)) * q11EdgeS000G037082P07AtanH4)) = N3.frac (144391326175565069450556112918830917132415566620735) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144391326175565069450556112918830917132415566620735 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144391326175565069450556112918830917132415566620735 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G037082P07AtanDown ^ 2)) * q11EdgeS000G037082P07AtanH4)) = q11EdgeS000G037082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G037082P07AtanDown ^ 2) 3 2 q11EdgeS000G037082P07AtanH4 q11EdgeS000G037082P07AtanH3 q11EdgeS000G037082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_92c7e6f9b6bec9d6 : q11EdgeS000G037082P07AtanH2 = N3.frac (174587708906349325430828745471729444309889420662671696303400884791763897299) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G037082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P07AtanH2_exact : hsum (-q11EdgeS000G037082P07AtanDown ^ 2) 2 4 = q11EdgeS000G037082P07AtanH2 := by
  have hBridge1 : q11EdgeS000G037082P07AtanDown = N3.frac (56578242049) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56578242049 : Int) * (56578242049 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3201097473355231718401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G037082P07AtanDown * q11EdgeS000G037082P07AtanDown) = N3.frac (3201097473355231718401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P07AtanDown ^ 2) = (q11EdgeS000G037082P07AtanDown * q11EdgeS000G037082P07AtanDown) := pow_two q11EdgeS000G037082P07AtanDown
  have hBridge8 : (q11EdgeS000G037082P07AtanDown ^ 2) = N3.frac (3201097473355231718401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082P07AtanDown ^ 2)) = N3.frac (-3201097473355231718401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3201097473355231718401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082P07AtanH2 = N3.frac (174587708906349325430828745471729444309889420662671696303400884791763897299) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_92c7e6f9b6bec9d6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G037082P07AtanH3 = N3.frac (144391326175565069450556112918830917132415566620735) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_11a13e65536254eb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3201097473355231718401 : Int) * (144391326175565069450556112918830917132415566620735 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-66030101342144639583541420363897751406297025602916110127625827241092105 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G037082P07AtanDown ^ 2)) * q11EdgeS000G037082P07AtanH3) = N3.frac (-66030101342144639583541420363897751406297025602916110127625827241092105) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-66030101342144639583541420363897751406297025602916110127625827241092105 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174587708906349325430828745471729444309889420662671696303400884791763897299 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G037082P07AtanDown ^ 2)) * q11EdgeS000G037082P07AtanH3)) = N3.frac (174587708906349325430828745471729444309889420662671696303400884791763897299) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174587708906349325430828745471729444309889420662671696303400884791763897299 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174587708906349325430828745471729444309889420662671696303400884791763897299 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G037082P07AtanDown ^ 2)) * q11EdgeS000G037082P07AtanH3)) = q11EdgeS000G037082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G037082P07AtanDown ^ 2) 2 3 q11EdgeS000G037082P07AtanH3 q11EdgeS000G037082P07AtanH2 q11EdgeS000G037082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c2dbbfecc6ea968a : q11EdgeS000G037082P07AtanH1 = N3.frac (351878988653091170084040204941298405127410695437587443838336134054219812515184268212072347692036141) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G037082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P07AtanH1_exact : hsum (-q11EdgeS000G037082P07AtanDown ^ 2) 1 5 = q11EdgeS000G037082P07AtanH1 := by
  have hBridge1 : q11EdgeS000G037082P07AtanDown = N3.frac (56578242049) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56578242049 : Int) * (56578242049 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3201097473355231718401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G037082P07AtanDown * q11EdgeS000G037082P07AtanDown) = N3.frac (3201097473355231718401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P07AtanDown ^ 2) = (q11EdgeS000G037082P07AtanDown * q11EdgeS000G037082P07AtanDown) := pow_two q11EdgeS000G037082P07AtanDown
  have hBridge8 : (q11EdgeS000G037082P07AtanDown ^ 2) = N3.frac (3201097473355231718401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082P07AtanDown ^ 2)) = N3.frac (-3201097473355231718401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3201097473355231718401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082P07AtanH1 = N3.frac (351878988653091170084040204941298405127410695437587443838336134054219812515184268212072347692036141) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c2dbbfecc6ea968a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G037082P07AtanH2 = N3.frac (174587708906349325430828745471729444309889420662671696303400884791763897299) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_92c7e6f9b6bec9d6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-3201097473355231718401 : Int) * (174587708906349325430828745471729444309889420662671696303400884791763897299 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-558872273858993511138376576677693782035550751260263202925731236446442238621422541716396652498899 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G037082P07AtanDown ^ 2)) * q11EdgeS000G037082P07AtanH2) = N3.frac (-558872273858993511138376576677693782035550751260263202925731236446442238621422541716396652498899) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-558872273858993511138376576677693782035550751260263202925731236446442238621422541716396652498899 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (351878988653091170084040204941298405127410695437587443838336134054219812515184268212072347692036141 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G037082P07AtanDown ^ 2)) * q11EdgeS000G037082P07AtanH2)) = N3.frac (351878988653091170084040204941298405127410695437587443838336134054219812515184268212072347692036141) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (351878988653091170084040204941298405127410695437587443838336134054219812515184268212072347692036141 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (351878988653091170084040204941298405127410695437587443838336134054219812515184268212072347692036141 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G037082P07AtanDown ^ 2)) * q11EdgeS000G037082P07AtanH2)) = q11EdgeS000G037082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G037082P07AtanDown ^ 2) 1 4 q11EdgeS000G037082P07AtanH2 q11EdgeS000G037082P07AtanH1 q11EdgeS000G037082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c567386ab91148d4 : q11EdgeS000G037082P07AtanH0 = N3.frac (1277087290711515547483676912287013411989626013186481674284800993630054627387366769607666281899875936147628322088799982490579) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G037082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P07AtanH0_exact : hsum (-q11EdgeS000G037082P07AtanDown ^ 2) 0 6 = q11EdgeS000G037082P07AtanH0 := by
  have hBridge1 : q11EdgeS000G037082P07AtanDown = N3.frac (56578242049) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56578242049 : Int) * (56578242049 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3201097473355231718401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G037082P07AtanDown * q11EdgeS000G037082P07AtanDown) = N3.frac (3201097473355231718401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P07AtanDown ^ 2) = (q11EdgeS000G037082P07AtanDown * q11EdgeS000G037082P07AtanDown) := pow_two q11EdgeS000G037082P07AtanDown
  have hBridge8 : (q11EdgeS000G037082P07AtanDown ^ 2) = N3.frac (3201097473355231718401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082P07AtanDown ^ 2)) = N3.frac (-3201097473355231718401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3201097473355231718401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082P07AtanH0 = N3.frac (1277087290711515547483676912287013411989626013186481674284800993630054627387366769607666281899875936147628322088799982490579) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c567386ab91148d4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G037082P07AtanH1 = N3.frac (351878988653091170084040204941298405127410695437587443838336134054219812515184268212072347692036141) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c2dbbfecc6ea968a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-3201097473355231718401 : Int) * (351878988653091170084040204941298405127410695437587443838336134054219812515184268212072347692036141 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-1126398941504204396003077854477465803578354263983964566375387857565945510969621734008167973792290413143748037710026730541 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G037082P07AtanDown ^ 2)) * q11EdgeS000G037082P07AtanH1) = N3.frac (-1126398941504204396003077854477465803578354263983964566375387857565945510969621734008167973792290413143748037710026730541) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-1126398941504204396003077854477465803578354263983964566375387857565945510969621734008167973792290413143748037710026730541 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1277087290711515547483676912287013411989626013186481674284800993630054627387366769607666281899875936147628322088799982490579 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G037082P07AtanDown ^ 2)) * q11EdgeS000G037082P07AtanH1)) = N3.frac (1277087290711515547483676912287013411989626013186481674284800993630054627387366769607666281899875936147628322088799982490579) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1277087290711515547483676912287013411989626013186481674284800993630054627387366769607666281899875936147628322088799982490579 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1277087290711515547483676912287013411989626013186481674284800993630054627387366769607666281899875936147628322088799982490579 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G037082P07AtanDown ^ 2)) * q11EdgeS000G037082P07AtanH1)) = q11EdgeS000G037082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G037082P07AtanDown ^ 2) 0 5 q11EdgeS000G037082P07AtanH1 q11EdgeS000G037082P07AtanH0 q11EdgeS000G037082P07AtanH1_exact hBridge33
theorem q11EdgeS000G037082P07AtanP0_exact : (q11EdgeS000G037082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G037082P07AtanP0 := by
  have hBridge1 : q11EdgeS000G037082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G037082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d7ea6b54fb7bcb3f : q11EdgeS000G037082P07AtanP1 = N3.frac (3201097473355231718401) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G037082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P07AtanP1_exact : (q11EdgeS000G037082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G037082P07AtanP1 := by
  have hBridge1 : q11EdgeS000G037082P07AtanP1 = N3.frac (3201097473355231718401) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d7ea6b54fb7bcb3f
  have hBridge2 : q11EdgeS000G037082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G037082P07AtanDown = N3.frac (56578242049) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (56578242049 : Int) * (56578242049 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3201097473355231718401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G037082P07AtanDown * q11EdgeS000G037082P07AtanDown) = N3.frac (3201097473355231718401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P07AtanDown ^ 2) = (q11EdgeS000G037082P07AtanDown * q11EdgeS000G037082P07AtanDown) := pow_two q11EdgeS000G037082P07AtanDown
  have hBridge10 : (q11EdgeS000G037082P07AtanDown ^ 2) = N3.frac (3201097473355231718401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3201097473355231718401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3201097473355231718401 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082P07AtanP0 * (q11EdgeS000G037082P07AtanDown ^ 2)) = N3.frac (3201097473355231718401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3201097473355231718401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3201097473355231718401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G037082P07AtanP0 * (q11EdgeS000G037082P07AtanDown ^ 2)) = q11EdgeS000G037082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P07AtanDown ^ 2) 0 q11EdgeS000G037082P07AtanP0 q11EdgeS000G037082P07AtanP1 q11EdgeS000G037082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e18765e1b9388398 : q11EdgeS000G037082P07AtanP2 = N3.frac (10247025033921248441331966975104127361996801) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G037082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P07AtanP2_exact : (q11EdgeS000G037082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G037082P07AtanP2 := by
  have hBridge1 : q11EdgeS000G037082P07AtanP2 = N3.frac (10247025033921248441331966975104127361996801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e18765e1b9388398
  have hBridge2 : q11EdgeS000G037082P07AtanP1 = N3.frac (3201097473355231718401) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d7ea6b54fb7bcb3f
  have hBridge3 : q11EdgeS000G037082P07AtanDown = N3.frac (56578242049) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (56578242049 : Int) * (56578242049 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3201097473355231718401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G037082P07AtanDown * q11EdgeS000G037082P07AtanDown) = N3.frac (3201097473355231718401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P07AtanDown ^ 2) = (q11EdgeS000G037082P07AtanDown * q11EdgeS000G037082P07AtanDown) := pow_two q11EdgeS000G037082P07AtanDown
  have hBridge10 : (q11EdgeS000G037082P07AtanDown ^ 2) = N3.frac (3201097473355231718401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3201097473355231718401 : Int) * (3201097473355231718401 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (10247025033921248441331966975104127361996801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082P07AtanP1 * (q11EdgeS000G037082P07AtanDown ^ 2)) = N3.frac (10247025033921248441331966975104127361996801) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10247025033921248441331966975104127361996801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (10247025033921248441331966975104127361996801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G037082P07AtanP1 * (q11EdgeS000G037082P07AtanDown ^ 2)) = q11EdgeS000G037082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P07AtanDown ^ 2) 1 q11EdgeS000G037082P07AtanP1 q11EdgeS000G037082P07AtanP2 q11EdgeS000G037082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_99ab6ae429b7daa4 : q11EdgeS000G037082P07AtanP3 = N3.frac (32801725945493115977850858637246873472217737063893559601894835201) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G037082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P07AtanP3_exact : (q11EdgeS000G037082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G037082P07AtanP3 := by
  have hBridge1 : q11EdgeS000G037082P07AtanP3 = N3.frac (32801725945493115977850858637246873472217737063893559601894835201) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_99ab6ae429b7daa4
  have hBridge2 : q11EdgeS000G037082P07AtanP2 = N3.frac (10247025033921248441331966975104127361996801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e18765e1b9388398
  have hBridge3 : q11EdgeS000G037082P07AtanDown = N3.frac (56578242049) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (56578242049 : Int) * (56578242049 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3201097473355231718401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G037082P07AtanDown * q11EdgeS000G037082P07AtanDown) = N3.frac (3201097473355231718401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P07AtanDown ^ 2) = (q11EdgeS000G037082P07AtanDown * q11EdgeS000G037082P07AtanDown) := pow_two q11EdgeS000G037082P07AtanDown
  have hBridge10 : (q11EdgeS000G037082P07AtanDown ^ 2) = N3.frac (3201097473355231718401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10247025033921248441331966975104127361996801 : Int) * (3201097473355231718401 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (32801725945493115977850858637246873472217737063893559601894835201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082P07AtanP2 * (q11EdgeS000G037082P07AtanDown ^ 2)) = N3.frac (32801725945493115977850858637246873472217737063893559601894835201) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (32801725945493115977850858637246873472217737063893559601894835201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (32801725945493115977850858637246873472217737063893559601894835201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G037082P07AtanP2 * (q11EdgeS000G037082P07AtanDown ^ 2)) = q11EdgeS000G037082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P07AtanDown ^ 2) 2 q11EdgeS000G037082P07AtanP2 q11EdgeS000G037082P07AtanP3 q11EdgeS000G037082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_bd1e3fd85420632d : q11EdgeS000G037082P07AtanP4 = N3.frac (105001522045808762769730493604699140317669473788208641452238940482810362837137934233601) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G037082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P07AtanP4_exact : (q11EdgeS000G037082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G037082P07AtanP4 := by
  have hBridge1 : q11EdgeS000G037082P07AtanP4 = N3.frac (105001522045808762769730493604699140317669473788208641452238940482810362837137934233601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bd1e3fd85420632d
  have hBridge2 : q11EdgeS000G037082P07AtanP3 = N3.frac (32801725945493115977850858637246873472217737063893559601894835201) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_99ab6ae429b7daa4
  have hBridge3 : q11EdgeS000G037082P07AtanDown = N3.frac (56578242049) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (56578242049 : Int) * (56578242049 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3201097473355231718401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G037082P07AtanDown * q11EdgeS000G037082P07AtanDown) = N3.frac (3201097473355231718401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P07AtanDown ^ 2) = (q11EdgeS000G037082P07AtanDown * q11EdgeS000G037082P07AtanDown) := pow_two q11EdgeS000G037082P07AtanDown
  have hBridge10 : (q11EdgeS000G037082P07AtanDown ^ 2) = N3.frac (3201097473355231718401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (32801725945493115977850858637246873472217737063893559601894835201 : Int) * (3201097473355231718401 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (105001522045808762769730493604699140317669473788208641452238940482810362837137934233601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082P07AtanP3 * (q11EdgeS000G037082P07AtanDown ^ 2)) = N3.frac (105001522045808762769730493604699140317669473788208641452238940482810362837137934233601) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (105001522045808762769730493604699140317669473788208641452238940482810362837137934233601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (105001522045808762769730493604699140317669473788208641452238940482810362837137934233601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G037082P07AtanP3 * (q11EdgeS000G037082P07AtanDown ^ 2)) = q11EdgeS000G037082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P07AtanDown ^ 2) 3 q11EdgeS000G037082P07AtanP3 q11EdgeS000G037082P07AtanP4 q11EdgeS000G037082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f82e254a24605a1a : q11EdgeS000G037082P07AtanP5 = N3.frac (336120106919292091854493895807560194507011386216327567546851905406318171412731641620067170868738408184192001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G037082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P07AtanP5_exact : (q11EdgeS000G037082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G037082P07AtanP5 := by
  have hBridge1 : q11EdgeS000G037082P07AtanP5 = N3.frac (336120106919292091854493895807560194507011386216327567546851905406318171412731641620067170868738408184192001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f82e254a24605a1a
  have hBridge2 : q11EdgeS000G037082P07AtanP4 = N3.frac (105001522045808762769730493604699140317669473788208641452238940482810362837137934233601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bd1e3fd85420632d
  have hBridge3 : q11EdgeS000G037082P07AtanDown = N3.frac (56578242049) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (56578242049 : Int) * (56578242049 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3201097473355231718401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G037082P07AtanDown * q11EdgeS000G037082P07AtanDown) = N3.frac (3201097473355231718401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P07AtanDown ^ 2) = (q11EdgeS000G037082P07AtanDown * q11EdgeS000G037082P07AtanDown) := pow_two q11EdgeS000G037082P07AtanDown
  have hBridge10 : (q11EdgeS000G037082P07AtanDown ^ 2) = N3.frac (3201097473355231718401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (105001522045808762769730493604699140317669473788208641452238940482810362837137934233601 : Int) * (3201097473355231718401 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (336120106919292091854493895807560194507011386216327567546851905406318171412731641620067170868738408184192001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082P07AtanP4 * (q11EdgeS000G037082P07AtanDown ^ 2)) = N3.frac (336120106919292091854493895807560194507011386216327567546851905406318171412731641620067170868738408184192001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (336120106919292091854493895807560194507011386216327567546851905406318171412731641620067170868738408184192001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (336120106919292091854493895807560194507011386216327567546851905406318171412731641620067170868738408184192001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G037082P07AtanP4 * (q11EdgeS000G037082P07AtanDown ^ 2)) = q11EdgeS000G037082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P07AtanDown ^ 2) 4 q11EdgeS000G037082P07AtanP4 q11EdgeS000G037082P07AtanP5 q11EdgeS000G037082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a432117fbd1eea5e : q11EdgeS000G037082P07AtanP6 = N3.frac (1075953225003236253354372273571428034393667286701284663582963570844576739178623604170635381620339885809207965698133359638948710401) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G037082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P07AtanP6_exact : (q11EdgeS000G037082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G037082P07AtanP6 := by
  have hBridge1 : q11EdgeS000G037082P07AtanP6 = N3.frac (1075953225003236253354372273571428034393667286701284663582963570844576739178623604170635381620339885809207965698133359638948710401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a432117fbd1eea5e
  have hBridge2 : q11EdgeS000G037082P07AtanP5 = N3.frac (336120106919292091854493895807560194507011386216327567546851905406318171412731641620067170868738408184192001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f82e254a24605a1a
  have hBridge3 : q11EdgeS000G037082P07AtanDown = N3.frac (56578242049) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (56578242049 : Int) * (56578242049 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3201097473355231718401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G037082P07AtanDown * q11EdgeS000G037082P07AtanDown) = N3.frac (3201097473355231718401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P07AtanDown ^ 2) = (q11EdgeS000G037082P07AtanDown * q11EdgeS000G037082P07AtanDown) := pow_two q11EdgeS000G037082P07AtanDown
  have hBridge10 : (q11EdgeS000G037082P07AtanDown ^ 2) = N3.frac (3201097473355231718401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (336120106919292091854493895807560194507011386216327567546851905406318171412731641620067170868738408184192001 : Int) * (3201097473355231718401 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1075953225003236253354372273571428034393667286701284663582963570844576739178623604170635381620339885809207965698133359638948710401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082P07AtanP5 * (q11EdgeS000G037082P07AtanDown ^ 2)) = N3.frac (1075953225003236253354372273571428034393667286701284663582963570844576739178623604170635381620339885809207965698133359638948710401) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1075953225003236253354372273571428034393667286701284663582963570844576739178623604170635381620339885809207965698133359638948710401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1075953225003236253354372273571428034393667286701284663582963570844576739178623604170635381620339885809207965698133359638948710401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G037082P07AtanP5 * (q11EdgeS000G037082P07AtanDown ^ 2)) = q11EdgeS000G037082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P07AtanDown ^ 2) 5 q11EdgeS000G037082P07AtanP5 q11EdgeS000G037082P07AtanP6 q11EdgeS000G037082P07AtanP5_exact hBridge19
def q11EdgeS000G037082P07AtanSeries : QI := ⟨((1135567717395327962144169631673151431027446491516229257505372997568995644432560617744882142994101947692021262356669923660693965656639418833133515158734628248593 : Rat) / (6435 * 2 ^ 520)), ((1135567717415416474332239619340998964310572556606635496857534739685553150361713903838071221880850763661899607435768532115224848360371330799297046389220638663663 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS000G037082P07AtanShifted : QI := ⟨((1135567717395327962144169631673151431027446491516229257505372997568995644432560617744882142994101947692021262356669923660693965656639418833133515158734628248593 : Rat) / (6435 * 2 ^ 520)), ((1135567717415416474332239619340998964310572556606635496857534739685553150361713903838071221880850763661899607435768532115224848360371330799297046389220638663663 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS000G037082P07AtanPositive : QI := ⟨((640094278337516852700663098427742243558497732780370411860969132646647289815989303245519140377010932511170630163260509868176136452201955253440075256723504655174112134471749901 : Rat) / (122737884521484375 * 2 ^ 520)), ((640094278337900010665341050622436738131573931247541664163806195148699843597551855068044861065824306223870520744357917373358939360398258816936392761843428283454843043440357107 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS000G037082P07AtanValue : QI := ⟨((1670580442515 : Rat) / 1099511627776), ((1670580442517 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_9d55464fb24adea2 : q11EdgeS000G037082P07AtanSeries.lo = N3.frac (1135567717395327962144169631673151431027446491516229257505372997568995644432560617744882142994101947692021262356669923660693965656639418833133515158734628248593) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G037082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_72c0fbc504f107af : q11EdgeS000G037082P07AtanSeries.hi = N3.frac (1135567717415416474332239619340998964310572556606635496857534739685553150361713903838071221880850763661899607435768532115224848360371330799297046389220638663663) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G037082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P07AtanSeries_exact : atser q11EdgeS000G037082P07AtanRatio = q11EdgeS000G037082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G037082P07AtanRatio q11EdgeS000G037082P07AtanDown q11EdgeS000G037082P07AtanUp q11EdgeS000G037082P07AtanH0 q11EdgeS000G037082P07AtanP6 q11EdgeS000G037082P07AtanSeries
    q11EdgeS000G037082P07AtanDown_exact q11EdgeS000G037082P07AtanUp_exact q11EdgeS000G037082P07AtanH0_exact q11EdgeS000G037082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082P07AtanDown = N3.frac (56578242049) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G037082P07AtanUp = N3.frac (28289121025) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G037082P07AtanH0 = N3.frac (1277087290711515547483676912287013411989626013186481674284800993630054627387366769607666281899875936147628322088799982490579) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c567386ab91148d4
  have hBridge7 : q11EdgeS000G037082P07AtanP6 = N3.frac (1075953225003236253354372273571428034393667286701284663582963570844576739178623604170635381620339885809207965698133359638948710401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a432117fbd1eea5e
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (56578242049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56578242049 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G037082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (56578242049 : Int) * (1277087290711515547483676912287013411989626013186481674284800993630054627387366769607666281899875936147628322088799982490579 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (72255353851577756077158225219887586982858419251051625942388249579396937869414941575601759663347048298430983804427858681298940524156371 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G037082P07AtanDown * q11EdgeS000G037082P07AtanH0) = N3.frac (72255353851577756077158225219887586982858419251051625942388249579396937869414941575601759663347048298430983804427858681298940524156371) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (56578242049 : Int) * (1075953225003236253354372273571428034393667286701284663582963570844576739178623604170635381620339885809207965698133359638948710401 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (60875541997635259550615562666578701020509204699758362455448448503993822108203307723430974519439075880962388516247878489134007384964181851649 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G037082P07AtanDown * q11EdgeS000G037082P07AtanP6) = N3.frac (60875541997635259550615562666578701020509204699758362455448448503993822108203307723430974519439075880962388516247878489134007384964181851649) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (60875541997635259550615562666578701020509204699758362455448448503993822108203307723430974519439075880962388516247878489134007384964181851649 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (60875541997635259550615562666578701020509204699758362455448448503993822108203307723430974519439075880962388516247878489134007384964181851649 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G037082P07AtanDown * q11EdgeS000G037082P07AtanP6) / (13 : Rat)) = N3.frac (60875541997635259550615562666578701020509204699758362455448448503993822108203307723430974519439075880962388516247878489134007384964181851649) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((72255353851577756077158225219887586982858419251051625942388249579396937869414941575601759663347048298430983804427858681298940524156371 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (60875541997635259550615562666578701020509204699758362455448448503993822108203307723430974519439075880962388516247878489134007384964181851649 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1135567717395327962144169631673151431027446491516229257505372997568995644432560617744882142994101947692021262356669923660693965656639418833133515158734628248593 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G037082P07AtanDown * q11EdgeS000G037082P07AtanH0) - ((q11EdgeS000G037082P07AtanDown * q11EdgeS000G037082P07AtanP6) / (13 : Rat))) = N3.frac (1135567717395327962144169631673151431027446491516229257505372997568995644432560617744882142994101947692021262356669923660693965656639418833133515158734628248593) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((72255353851577756077158225219887586982858419251051625942388249579396937869414941575601759663347048298430983804427858681298940524156371 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (60875541997635259550615562666578701020509204699758362455448448503993822108203307723430974519439075880962388516247878489134007384964181851649 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1135567717395328022410956209332058386136853531429143267809485650329774475326524636698766030115376593888686036601355045813458596742039123075800826273274661381103 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G037082P07AtanDown * q11EdgeS000G037082P07AtanH0) + ((q11EdgeS000G037082P07AtanDown * q11EdgeS000G037082P07AtanP6) / (13 : Rat))) = N3.frac (1135567717395328022410956209332058386136853531429143267809485650329774475326524636698766030115376593888686036601355045813458596742039123075800826273274661381103) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((28289121025 : Int) * 1099511627776 - (56578242049 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G037082P07AtanUp - q11EdgeS000G037082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((1135567717395328022410956209332058386136853531429143267809485650329774475326524636698766030115376593888686036601355045813458596742039123075800826273274661381103 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1135567717415416474332239619340998964310572556606635496857534739685553150361713903838071221880850763661899607435768532115224848360371330799297046389220638663663 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G037082P07AtanDown * q11EdgeS000G037082P07AtanH0) + ((q11EdgeS000G037082P07AtanDown * q11EdgeS000G037082P07AtanP6) / (13 : Rat))) + (q11EdgeS000G037082P07AtanUp - q11EdgeS000G037082P07AtanDown)) = N3.frac (1135567717415416474332239619340998964310572556606635496857534739685553150361713903838071221880850763661899607435768532115224848360371330799297046389220638663663) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G037082P07AtanSeries.lo = N3.frac (1135567717395327962144169631673151431027446491516229257505372997568995644432560617744882142994101947692021262356669923660693965656639418833133515158734628248593) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9d55464fb24adea2
  have hBridge52 : q11EdgeS000G037082P07AtanSeries.hi = N3.frac (1135567717415416474332239619340998964310572556606635496857534739685553150361713903838071221880850763661899607435768532115224848360371330799297046389220638663663) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_72c0fbc504f107af
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (1135567717395327962144169631673151431027446491516229257505372997568995644432560617744882142994101947692021262356669923660693965656639418833133515158734628248593 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1135567717395327962144169631673151431027446491516229257505372997568995644432560617744882142994101947692021262356669923660693965656639418833133515158734628248593 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G037082P07AtanDown * q11EdgeS000G037082P07AtanH0) - ((q11EdgeS000G037082P07AtanDown * q11EdgeS000G037082P07AtanP6) / (13 : Rat))) = q11EdgeS000G037082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (1135567717415416474332239619340998964310572556606635496857534739685553150361713903838071221880850763661899607435768532115224848360371330799297046389220638663663 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1135567717415416474332239619340998964310572556606635496857534739685553150361713903838071221880850763661899607435768532115224848360371330799297046389220638663663 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G037082P07AtanDown * q11EdgeS000G037082P07AtanH0) + ((q11EdgeS000G037082P07AtanDown * q11EdgeS000G037082P07AtanP6) / (13 : Rat))) + (q11EdgeS000G037082P07AtanUp - q11EdgeS000G037082P07AtanDown)) = q11EdgeS000G037082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f4d59d70daf2b218 : q11EdgeS000G037082P07AtanShifted.lo = N3.frac (1135567717395327962144169631673151431027446491516229257505372997568995644432560617744882142994101947692021262356669923660693965656639418833133515158734628248593) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G037082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_61102df1ec925840 : q11EdgeS000G037082P07AtanShifted.hi = N3.frac (1135567717415416474332239619340998964310572556606635496857534739685553150361713903838071221880850763661899607435768532115224848360371330799297046389220638663663) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G037082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P07AtanShifted_exact : atanS q11EdgeS000G037082P07AtanReduced = q11EdgeS000G037082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G037082P07AtanReduced q11EdgeS000G037082P07AtanRatio q11EdgeS000G037082P07AtanIndex q11EdgeS000G037082P07AtanSeries q11EdgeS000G037082P07AtanShifted
    q11EdgeS000G037082P07AtanIndex_exact q11EdgeS000G037082P07AtanRatio_exact q11EdgeS000G037082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082P07AtanSeries.lo = N3.frac (1135567717395327962144169631673151431027446491516229257505372997568995644432560617744882142994101947692021262356669923660693965656639418833133515158734628248593) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9d55464fb24adea2
  have hBridge5 : q11EdgeS000G037082P07AtanSeries.hi = N3.frac (1135567717415416474332239619340998964310572556606635496857534739685553150361713903838071221880850763661899607435768532115224848360371330799297046389220638663663) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_72c0fbc504f107af
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (1135567717395327962144169631673151431027446491516229257505372997568995644432560617744882142994101947692021262356669923660693965656639418833133515158734628248593 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1135567717395327962144169631673151431027446491516229257505372997568995644432560617744882142994101947692021262356669923660693965656639418833133515158734628248593 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G037082P07AtanSeries.lo) = N3.frac (1135567717395327962144169631673151431027446491516229257505372997568995644432560617744882142994101947692021262356669923660693965656639418833133515158734628248593) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (1135567717415416474332239619340998964310572556606635496857534739685553150361713903838071221880850763661899607435768532115224848360371330799297046389220638663663 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1135567717415416474332239619340998964310572556606635496857534739685553150361713903838071221880850763661899607435768532115224848360371330799297046389220638663663 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G037082P07AtanSeries.hi) = N3.frac (1135567717415416474332239619340998964310572556606635496857534739685553150361713903838071221880850763661899607435768532115224848360371330799297046389220638663663) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G037082P07AtanShifted.lo = N3.frac (1135567717395327962144169631673151431027446491516229257505372997568995644432560617744882142994101947692021262356669923660693965656639418833133515158734628248593) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f4d59d70daf2b218
  have hBridge17 : q11EdgeS000G037082P07AtanShifted.hi = N3.frac (1135567717415416474332239619340998964310572556606635496857534739685553150361713903838071221880850763661899607435768532115224848360371330799297046389220638663663) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_61102df1ec925840
  have hInt18 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (1135567717395327962144169631673151431027446491516229257505372997568995644432560617744882142994101947692021262356669923660693965656639418833133515158734628248593 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1135567717395327962144169631673151431027446491516229257505372997568995644432560617744882142994101947692021262356669923660693965656639418833133515158734628248593 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G037082P07AtanSeries.lo) = q11EdgeS000G037082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (1135567717415416474332239619340998964310572556606635496857534739685553150361713903838071221880850763661899607435768532115224848360371330799297046389220638663663 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1135567717415416474332239619340998964310572556606635496857534739685553150361713903838071221880850763661899607435768532115224848360371330799297046389220638663663 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G037082P07AtanSeries.hi) = q11EdgeS000G037082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G037082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_c203ce62e66da365 : q11EdgeS000G037082P07AtanPositive.lo = N3.frac (640094278337516852700663098427742243558497732780370411860969132646647289815989303245519140377010932511170630163260509868176136452201955253440075256723504655174112134471749901) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G037082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_71392e28518c063b : q11EdgeS000G037082P07AtanPositive.hi = N3.frac (640094278337900010665341050622436738131573931247541664163806195148699843597551855068044861065824306223870520744357917373358939360398258816936392761843428283454843043440357107) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G037082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P07AtanPositive_exact : atanP q11EdgeS000G037082P07AtanMagnitude = q11EdgeS000G037082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G037082P07AtanMagnitude q11EdgeS000G037082P07AtanReduced q11EdgeS000G037082P07AtanShifted q11EdgeS000G037082P07AtanPositive
    q11EdgeS000G037082P07AtanReduced_exact q11EdgeS000G037082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082P07AtanMagnitude = N3.frac (200053827356275378907) (10294292103125000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (10294292103125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10294292103124999999 rfl
  have hInt7 : (1 : Int) * 10294292103125000000 < (200053827356275378907 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 189759535253150378906 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G037082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G037082P07AtanShifted.lo = N3.frac (1135567717395327962144169631673151431027446491516229257505372997568995644432560617744882142994101947692021262356669923660693965656639418833133515158734628248593) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f4d59d70daf2b218
  have hBridge24 : q11EdgeS000G037082P07AtanShifted.hi = N3.frac (1135567717415416474332239619340998964310572556606635496857534739685553150361713903838071221880850763661899607435768532115224848360371330799297046389220638663663) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_61102df1ec925840
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (1135567717415416474332239619340998964310572556606635496857534739685553150361713903838071221880850763661899607435768532115224848360371330799297046389220638663663 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (640094278337516852700663098427742243558497732780370411860969132646647289815989303245519140377010932511170630163260509868176136452201955253440075256723504655174112134471749901 : Int) * 100000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G037082P07AtanShifted.hi) = N3.frac (640094278337516852700663098427742243558497732780370411860969132646647289815989303245519140377010932511170630163260509868176136452201955253440075256723504655174112134471749901) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (1135567717395327962144169631673151431027446491516229257505372997568995644432560617744882142994101947692021262356669923660693965656639418833133515158734628248593 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (640094278337900010665341050622436738131573931247541664163806195148699843597551855068044861065824306223870520744357917373358939360398258816936392761843428283454843043440357107 : Int) * 200000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G037082P07AtanShifted.lo) = N3.frac (640094278337900010665341050622436738131573931247541664163806195148699843597551855068044861065824306223870520744357917373358939360398258816936392761843428283454843043440357107) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G037082P07AtanPositive.lo = N3.frac (640094278337516852700663098427742243558497732780370411860969132646647289815989303245519140377010932511170630163260509868176136452201955253440075256723504655174112134471749901) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c203ce62e66da365
  have hBridge46 : q11EdgeS000G037082P07AtanPositive.hi = N3.frac (640094278337900010665341050622436738131573931247541664163806195148699843597551855068044861065824306223870520744357917373358939360398258816936392761843428283454843043440357107) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_71392e28518c063b
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (640094278337516852700663098427742243558497732780370411860969132646647289815989303245519140377010932511170630163260509868176136452201955253440075256723504655174112134471749901 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (640094278337516852700663098427742243558497732780370411860969132646647289815989303245519140377010932511170630163260509868176136452201955253440075256723504655174112134471749901 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G037082P07AtanShifted.hi) = q11EdgeS000G037082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (640094278337900010665341050622436738131573931247541664163806195148699843597551855068044861065824306223870520744357917373358939360398258816936392761843428283454843043440357107 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (640094278337900010665341050622436738131573931247541664163806195148699843597551855068044861065824306223870520744357917373358939360398258816936392761843428283454843043440357107 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G037082P07AtanShifted.lo) = q11EdgeS000G037082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G037082P07AtanValue_exact : atanI q11EdgeS000G037082P07AtanArgument = q11EdgeS000G037082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G037082P07AtanArgument q11EdgeS000G037082P07AtanMagnitude q11EdgeS000G037082P07AtanPositive q11EdgeS000G037082P07AtanValue
    q11EdgeS000G037082P07AtanMagnitude_exact q11EdgeS000G037082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082P07AtanArgument = N3.frac (200053827356275378907) (10294292103125000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (10294292103125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10294292103124999999 rfl
  have hInt7 : (0 : Int) * 10294292103125000000 ≤ (200053827356275378907 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 200053827356275378907 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G037082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G037082P07AtanPositive.lo = N3.frac (640094278337516852700663098427742243558497732780370411860969132646647289815989303245519140377010932511170630163260509868176136452201955253440075256723504655174112134471749901) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c203ce62e66da365
  have hBridge10 : q11EdgeS000G037082P07AtanPositive.hi = N3.frac (640094278337900010665341050622436738131573931247541664163806195148699843597551855068044861065824306223870520744357917373358939360398258816936392761843428283454843043440357107) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_71392e28518c063b
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1670580442515 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (640094278337516852700663098427742243558497732780370411860969132646647289815989303245519140377010932511170630163260509868176136452201955253440075256723504655174112134471749901 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 64225854795688455583729761184571957327153981436476764039095704785247488880699369552429350311857974725777348475036533102785747792611111578806021296855245668587535535676850176 rfl
  have hInt13 : (640094278337516852700663098427742243558497732780370411860969132646647289815989303245519140377010932511170630163260509868176136452201955253440075256723504655174112134471749901 : Int) * 1099511627776 < ((1670580442515 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 357059516440545003086967752797140053563127849889265674367403894288724930716582245661047510570485890299541767772180448036100513124844338507157360203897445531412464464323149823 rfl
  have hBridge14 : (rdn q11EdgeS000G037082P07AtanPositive.lo) = N3.frac (1670580442515) 1099511627776 := root129_rdn_cert (1670580442515 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1670580442517 : Int)-1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) < (640094278337900010665341050622436738131573931247541664163806195148699843597551855068044861065824306223870520744357917373358939360398258816936392761843428283454843043440357107 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 64227120997849326119887646271469106758371867755501420166650855174900760433028372523664974158379366299959294664962333997003910121221095328973082415852944483696921888300204031 rfl
  have hInt17 : (640094278337900010665341050622436738131573931247541664163806195148699843597551855068044861065824306223870520744357917373358939360398258816936392761843428283454843043440357107 : Int) * 1099511627776 ≤ (1670580442517 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 357058250238384132550809867710242904131909963570241018239848743899071659164253242689811886723964498725359821582254647141882350796234354756990299084899746716303078111699795968 rfl
  have hBridge18 : (rup q11EdgeS000G037082P07AtanPositive.hi) = N3.frac (1670580442517) 1099511627776 := root129_rup_cert (1670580442517 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G037082P07AtanValue.lo = N3.frac (1670580442515) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G037082P07AtanValue.hi = N3.frac (1670580442517) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1670580442515 : Int) * 1099511627776 = (1670580442515 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G037082P07AtanPositive.lo) = q11EdgeS000G037082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1670580442517 : Int) * 1099511627776 = (1670580442517 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G037082P07AtanPositive.hi) = q11EdgeS000G037082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G037082P07 : EV := ⟨⟨((-948311502775 : Rat) / 1099511627776), ((-237077875693 : Rat) / 274877906944)⟩, ⟨((34033182983 : Rat) / 137438953472), ((272265463865 : Rat) / 1099511627776)⟩, ⟨((1670580442515 : Rat) / 1099511627776), ((1670580442517 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G037082P07AtU_exact : edge q11EdgeS000G037082P07U q11EdgeS000G037082Y = q11EdgeS000G037082P07 := by
  refine q11Edge082_exact q11EdgeS000G037082P07U q11EdgeS000G037082Y q11EdgeS000G037082P07LogArgument q11EdgeS000G037082P07AtanArgument q11EdgeS000G037082P07LogValue q11EdgeS000G037082P07AtanValue q11EdgeS000G037082P07
    q11EdgeS000G037082P07LogArgument_exact q11EdgeS000G037082P07AtanArgument_exact q11EdgeS000G037082P07LogValue_exact q11EdgeS000G037082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082P07U = N3.frac (200053827356275378907) (156379330805932105625) := rfl
  have hBridge5 : q11EdgeS000G037082Y = N3.frac (16470867365000000) (250206929289491369) := rfl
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
  have hInt17 : 0 < (156379330805932105625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156379330805932105624 rfl
  have hInt18 : (0 : Int) * 156379330805932105625 ≤ (200053827356275378907 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 200053827356275378907 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G037082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250206929289491369 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250206929289491368 rfl
  have hInt22 : (0 : Int) * 250206929289491369 ≤ (16470867365000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16470867365000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G037082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G037082P07LogValue.lo = N3.frac (34033182983) (68719476736) := rfl
  have hBridge25 : q11EdgeS000G037082P07LogValue.hi = N3.frac (272265463865) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (34033182983 : Int) * (137438953472 : Int) = (34033182983 : Int) * 2 * 68719476736 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P07LogValue.lo) = N3.frac (34033182983) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (272265463865 : Int) * (1099511627776 : Int) = (272265463865 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P07LogValue.hi) = N3.frac (272265463865) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G037082P07AtanValue.lo = N3.frac (1670580442515) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G037082P07AtanValue.hi = N3.frac (1670580442517) (1099511627776) := rfl
  have hInt38 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((34033182983 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-103405770489 : Int) * 137438953472 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P07LogValue.lo) - (1 : Rat)) = N3.frac (-103405770489) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (156379330805932105625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (21492611570618998926585364480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (200053827356275378907 : Int) * (-103405770489 : Int) * (21492611570618998926585364480000 : Int) = (-20686720157049041465138753675523 : Int) * 156379330805932105625 * 137438953472 := rfl
  have hBridge47 : (q11EdgeS000G037082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P07LogValue.lo) - (1 : Rat))) = N3.frac (-20686720157049041465138753675523) (21492611570618998926585364480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250206929289491369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4298522314123799785317072896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (16470867365000000 : Int) * (1670580442515 : Int) * (4298522314123799785317072896 : Int) = (429936076425430812858984375 : Int) * 250206929289491369 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G037082Y * q11EdgeS000G037082P07AtanValue.lo) = N3.frac (429936076425430812858984375) (4298522314123799785317072896) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (21492611570618998926585364480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4298522314123799785317072896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (21492611570618998926585364480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-20686720157049041465138753675523 : Int) * 4298522314123799785317072896 + (429936076425430812858984375 : Int) * 21492611570618998926585364480000) * (21492611570618998926585364480000 : Int) = (-18537039774921887400843831800523 : Int) * 21492611570618998926585364480000 * 4298522314123799785317072896 := rfl
  have hBridge57 : ((q11EdgeS000G037082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G037082Y * q11EdgeS000G037082P07AtanValue.lo)) = N3.frac (-18537039774921887400843831800523) (21492611570618998926585364480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((272265463865 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-827246163911 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P07LogValue.hi) - (1 : Rat)) = N3.frac (-827246163911) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (156379330805932105625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (171940892564951991412682915840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (200053827356275378907 : Int) * (-827246163911 : Int) * (171940892564951991412682915840000 : Int) = (-165493761256192277893753754025277 : Int) * 156379330805932105625 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G037082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P07LogValue.hi) - (1 : Rat))) = N3.frac (-165493761256192277893753754025277) (171940892564951991412682915840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250206929289491369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4298522314123799785317072896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (16470867365000000 : Int) * (1670580442517 : Int) * (4298522314123799785317072896 : Int) = (429936076425945527464140625 : Int) * 250206929289491369 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G037082Y * q11EdgeS000G037082P07AtanValue.hi) = N3.frac (429936076425945527464140625) (4298522314123799785317072896) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (171940892564951991412682915840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4298522314123799785317072896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (171940892564951991412682915840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-165493761256192277893753754025277 : Int) * 4298522314123799785317072896 + (429936076425945527464140625 : Int) * 171940892564951991412682915840000) * (171940892564951991412682915840000 : Int) = (-148296318199154456795188129025277 : Int) * 171940892564951991412682915840000 * 4298522314123799785317072896 := rfl
  have hBridge77 : ((q11EdgeS000G037082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G037082Y * q11EdgeS000G037082P07AtanValue.hi)) = N3.frac (-148296318199154456795188129025277) (171940892564951991412682915840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (21492611570618998926585364480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-948311502775 : Int) * 21492611570618998926585364480000 ≤ (-18537039774921887400843831800523 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20234829684291590387709773873152 rfl
  have hInt80 : (-18537039774921887400843831800523 : Int) * 1099511627776 < ((-948311502775 : Int)+1) * 21492611570618998926585364480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1257781886327408538875590606847 rfl
  have hBridge81 : (rdn ((q11EdgeS000G037082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G037082Y * q11EdgeS000G037082P07AtanValue.lo))) = N3.frac (-948311502775) 1099511627776 := root129_rdn_cert (-948311502775 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (171940892564951991412682915840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-948311502772 : Int)-1) * 171940892564951991412682915840000 < (-148296318199154456795188129025277 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60595749437963143239659105026047 rfl
  have hInt84 : (-148296318199154456795188129025277 : Int) * 1099511627776 ≤ (-948311502772 : Int) * 171940892564951991412682915840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 111345143126988848173023810813952 rfl
  have hBridge85 : (rup ((q11EdgeS000G037082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G037082Y * q11EdgeS000G037082P07AtanValue.hi))) = N3.frac (-948311502772) 1099511627776 := root129_rup_cert (-948311502772 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G037082P07.g.lo = N3.frac (-948311502775) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-948311502775 : Int) * 1099511627776 = (-948311502775 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G037082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G037082Y * q11EdgeS000G037082P07AtanValue.lo))) = q11EdgeS000G037082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G037082P07.g.hi = N3.frac (-237077875693) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-948311502772 : Int) * 274877906944 = (-237077875693 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G037082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G037082Y * q11EdgeS000G037082P07AtanValue.hi))) = q11EdgeS000G037082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G037082P07.l.lo = N3.frac (34033182983) (137438953472) := rfl
  have hInt97 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (34033182983 : Int) * 137438953472 = (34033182983 : Int) * 137438953472 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P07LogValue.lo) = q11EdgeS000G037082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G037082P07.l.hi = N3.frac (272265463865) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (272265463865 : Int) * 1099511627776 = (272265463865 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P07LogValue.hi) = q11EdgeS000G037082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G037082P07.a.lo = N3.frac (1670580442515) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1670580442515 : Int) * 1099511627776 = (1670580442515 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G037082P07AtanValue.lo = q11EdgeS000G037082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G037082P07.a.hi = N3.frac (1670580442517) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1670580442517 : Int) * 1099511627776 = (1670580442517 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G037082P07AtanValue.hi = q11EdgeS000G037082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G037082P07_exact : edge (q11EdgeS000G037082X - pinnedEdge 7) q11EdgeS000G037082Y = q11EdgeS000G037082P07 := by
  rw [q11EdgeS000G037082P07U_exact]
  exact q11EdgeS000G037082P07AtU_exact

end Li2Lean.P0.Q11Data
end
