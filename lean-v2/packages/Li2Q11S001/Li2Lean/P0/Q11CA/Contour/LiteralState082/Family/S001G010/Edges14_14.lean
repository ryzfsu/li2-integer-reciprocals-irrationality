/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G010.Coordinates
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
def q11EdgeS001G010082E0U : Rat := ((751929511694062415449 : Rat) / 312969296311169005000)
def q11EdgeS001G010082E0LogArgument : Rat := ((566167064551909077760969717416900273871601 : Rat) / 97949780433508304960567109672690025000000)
def q11EdgeS001G010082E0AtanArgument : Rat := ((751929511694062415449 : Rat) / 27732183387500000000)
theorem q11EdgeS001G010082E0U_exact : q11EdgeS001G010082X = q11EdgeS001G010082E0U := by
  have hBridge1 : q11EdgeS001G010082X = N3.frac (751929511694062415449) (312969296311169005000) := rfl
  have hBridge2 : q11EdgeS001G010082E0U = N3.frac (751929511694062415449) (312969296311169005000) := rfl
  have hInt3 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (751929511694062415449 : Int) * 312969296311169005000 = (751929511694062415449 : Int) * 312969296311169005000 := rfl
  have hBridge6 : q11EdgeS001G010082X = q11EdgeS001G010082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS001G010082E0LogArgument_exact : q11EdgeS001G010082E0U ^ 2 + q11EdgeS001G010082Y ^ 2 = q11EdgeS001G010082E0LogArgument := by
  have hBridge1 : q11EdgeS001G010082E0U = N3.frac (751929511694062415449) (312969296311169005000) := rfl
  have hInt2 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (97949780433508304960567109672690025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (751929511694062415449 : Int) * (751929511694062415449 : Int) * (97949780433508304960567109672690025000000 : Int) = (565397990556471146785813467416900273871601 : Int) * 312969296311169005000 * 312969296311169005000 := rfl
  have hBridge6 : (q11EdgeS001G010082E0U * q11EdgeS001G010082E0U) = N3.frac (565397990556471146785813467416900273871601) (97949780433508304960567109672690025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082E0U ^ 2) = (q11EdgeS001G010082E0U * q11EdgeS001G010082E0U) := pow_two q11EdgeS001G010082E0U
  have hBridge8 : (q11EdgeS001G010082E0U ^ 2) = N3.frac (565397990556471146785813467416900273871601) (97949780433508304960567109672690025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082Y = N3.frac (5546436677500000) (62593859262233801) := rfl
  have hInt10 : (62593859262233801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62593859262233801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3917991217340332198422684386907601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5546436677500000 : Int) * (5546436677500000 : Int) * (3917991217340332198422684386907601 : Int) = (30762959817517239006250000000000 : Int) * 62593859262233801 * 62593859262233801 := rfl
  have hBridge14 : (q11EdgeS001G010082Y * q11EdgeS001G010082Y) = N3.frac (30762959817517239006250000000000) (3917991217340332198422684386907601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G010082Y ^ 2) = (q11EdgeS001G010082Y * q11EdgeS001G010082Y) := pow_two q11EdgeS001G010082Y
  have hBridge16 : (q11EdgeS001G010082Y ^ 2) = N3.frac (30762959817517239006250000000000) (3917991217340332198422684386907601) := hBridge15.trans hBridge14
  have hInt17 : (97949780433508304960567109672690025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3917991217340332198422684386907601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (97949780433508304960567109672690025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((565397990556471146785813467416900273871601 : Int) * 3917991217340332198422684386907601 + (30762959817517239006250000000000 : Int) * 97949780433508304960567109672690025000000) * (97949780433508304960567109672690025000000 : Int) = (566167064551909077760969717416900273871601 : Int) * 97949780433508304960567109672690025000000 * 3917991217340332198422684386907601 := rfl
  have hBridge21 : ((q11EdgeS001G010082E0U ^ 2) + (q11EdgeS001G010082Y ^ 2)) = N3.frac (566167064551909077760969717416900273871601) (97949780433508304960567109672690025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G010082E0LogArgument = N3.frac (566167064551909077760969717416900273871601) (97949780433508304960567109672690025000000) := rfl
  have hInt23 : (97949780433508304960567109672690025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97949780433508304960567109672690025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (566167064551909077760969717416900273871601 : Int) * 97949780433508304960567109672690025000000 = (566167064551909077760969717416900273871601 : Int) * 97949780433508304960567109672690025000000 := rfl
  have hBridge26 : ((q11EdgeS001G010082E0U ^ 2) + (q11EdgeS001G010082Y ^ 2)) = q11EdgeS001G010082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G010082E0AtanArgument_exact : q11EdgeS001G010082E0U / q11EdgeS001G010082Y = q11EdgeS001G010082E0AtanArgument := by
  have hBridge1 : q11EdgeS001G010082E0U = N3.frac (751929511694062415449) (312969296311169005000) := rfl
  have hBridge2 : q11EdgeS001G010082Y = N3.frac (5546436677500000) (62593859262233801) := rfl
  have hInt3 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62593859262233801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (27732183387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5546436677500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (751929511694062415449 : Int) * 62593859262233801 * (27732183387500000000 : Int) = (751929511694062415449 : Int) * 312969296311169005000 * (5546436677500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G010082E0U / q11EdgeS001G010082Y) = N3.frac (751929511694062415449) (27732183387500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G010082E0AtanArgument = N3.frac (751929511694062415449) (27732183387500000000) := rfl
  have hInt10 : (27732183387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (27732183387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (751929511694062415449 : Int) * 27732183387500000000 = (751929511694062415449 : Int) * 27732183387500000000 := rfl
  have hBridge13 : (q11EdgeS001G010082E0U / q11EdgeS001G010082Y) = q11EdgeS001G010082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G010082E0LogK : Int := 3
def q11EdgeS001G010082E0LogDown : Rat := ((794421472901 : Rat) / 1099511627776)
def q11EdgeS001G010082E0LogUp : Rat := ((397210736451 : Rat) / 549755813888)
def q11EdgeS001G010082E0LogY : Rat := ((-305090154875 : Rat) / 1893933100677)
theorem q11EdgeS001G010082E0LogK_exact : logRed q11EdgeS001G010082E0LogArgument = q11EdgeS001G010082E0LogK := by
  have hBridge1 : q11EdgeS001G010082E0LogArgument = N3.frac (566167064551909077760969717416900273871601) (97949780433508304960567109672690025000000) := rfl
  have hInt2 : (97949780433508304960567109672690025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-31286747036230265559928375028599808311599 : Int) * 566167064551909077760969717416900273871601 + (180842934516889336314997666770831201507229 : Int) * 97949780433508304960567109672690025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G010082E0LogArgument.num = (566167064551909077760969717416900273871601 : Int) ∧ q11EdgeS001G010082E0LogArgument.den = (97949780433508304960567109672690025000000 : Nat) := N3.canonical hInt2 (-31286747036230265559928375028599808311599) (180842934516889336314997666770831201507229) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 566167064551909077760969717416900273871601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (566167064551909077760969717416900273871601 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 566167064551909077760969717416900273871601 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 97949780433508304960567109672690025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (97949780433508304960567109672690025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 97949780433508304960567109672690025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (97949780433508304960567109672690025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (391799121734033219842268438690760100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (566167064551909077760969717416900273871601 : Int) * 1 * (391799121734033219842268438690760100000000 : Int) = (566167064551909077760969717416900273871601 : Int) * 97949780433508304960567109672690025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G010082E0LogArgument / pow2z (2 : Int)) = N3.frac (566167064551909077760969717416900273871601) (391799121734033219842268438690760100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (391799121734033219842268438690760100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 391799121734033219842268438690760099999999 rfl
  have hInt41 : (4 : Int) * 391799121734033219842268438690760100000000 < (566167064551909077760969717416900273871601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131304706719594353913835397487660421614802 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G010082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (138 : Int) - 136 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G010082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G010082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 566167064551909077760969717416900273871601 : Int) - (Nat.log2 97949780433508304960567109672690025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G010082E0LogArgument (2) he hBridge42
theorem q11EdgeS001G010082E0LogDown_exact : rdn (q11EdgeS001G010082E0LogArgument / pow2z q11EdgeS001G010082E0LogK) = q11EdgeS001G010082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G010082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G010082E0LogK]
  have hBridge8 : pow2z q11EdgeS001G010082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082E0LogArgument = N3.frac (566167064551909077760969717416900273871601) (97949780433508304960567109672690025000000) := rfl
  have hInt10 : (97949780433508304960567109672690025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (783598243468066439684536877381520200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (566167064551909077760969717416900273871601 : Int) * 1 * (783598243468066439684536877381520200000000 : Int) = (566167064551909077760969717416900273871601 : Int) * 97949780433508304960567109672690025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082E0LogArgument / pow2z q11EdgeS001G010082E0LogK) = N3.frac (566167064551909077760969717416900273871601) (783598243468066439684536877381520200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (783598243468066439684536877381520200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (794421472901 : Int) * 783598243468066439684536877381520200000000 ≤ (566167064551909077760969717416900273871601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 91474764597911513820248734340116929189376 rfl
  have hInt18 : (566167064551909077760969717416900273871601 : Int) * 1099511627776 < ((794421472901 : Int)+1) * 783598243468066439684536877381520200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 692123478870154925864288143041403270810623 rfl
  have hBridge19 : (rdn (q11EdgeS001G010082E0LogArgument / pow2z q11EdgeS001G010082E0LogK)) = N3.frac (794421472901) 1099511627776 := root129_rdn_cert (794421472901 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G010082E0LogDown = N3.frac (794421472901) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (794421472901 : Int) * 1099511627776 = (794421472901 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G010082E0LogArgument / pow2z q11EdgeS001G010082E0LogK)) = q11EdgeS001G010082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G010082E0LogUp_exact : rup (q11EdgeS001G010082E0LogArgument / pow2z q11EdgeS001G010082E0LogK) = q11EdgeS001G010082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G010082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G010082E0LogK]
  have hBridge8 : pow2z q11EdgeS001G010082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082E0LogArgument = N3.frac (566167064551909077760969717416900273871601) (97949780433508304960567109672690025000000) := rfl
  have hInt10 : (97949780433508304960567109672690025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (783598243468066439684536877381520200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (566167064551909077760969717416900273871601 : Int) * 1 * (783598243468066439684536877381520200000000 : Int) = (566167064551909077760969717416900273871601 : Int) * 97949780433508304960567109672690025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082E0LogArgument / pow2z q11EdgeS001G010082E0LogK) = N3.frac (566167064551909077760969717416900273871601) (783598243468066439684536877381520200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (783598243468066439684536877381520200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((794421472902 : Int)-1) * 783598243468066439684536877381520200000000 < (566167064551909077760969717416900273871601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91474764597911513820248734340116929189375 rfl
  have hInt18 : (566167064551909077760969717416900273871601 : Int) * 1099511627776 ≤ (794421472902 : Int) * 783598243468066439684536877381520200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 692123478870154925864288143041403270810624 rfl
  have hBridge19 : (rup (q11EdgeS001G010082E0LogArgument / pow2z q11EdgeS001G010082E0LogK)) = N3.frac (794421472902) 1099511627776 := root129_rup_cert (794421472902 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G010082E0LogUp = N3.frac (397210736451) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (794421472902 : Int) * 549755813888 = (397210736451 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G010082E0LogArgument / pow2z q11EdgeS001G010082E0LogK)) = q11EdgeS001G010082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G010082E0LogY_exact : logCoordinate q11EdgeS001G010082E0LogDown = q11EdgeS001G010082E0LogY := by
  have hBridge1 : q11EdgeS001G010082E0LogDown = N3.frac (794421472901) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((794421472901 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-305090154875 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G010082E0LogDown - (1 : Rat)) = N3.frac (-305090154875) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((794421472901 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1893933100677 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G010082E0LogDown + (1 : Rat)) = N3.frac (1893933100677) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1893933100677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1893933100677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-305090154875 : Int) * 1099511627776 * (1893933100677 : Int) = (-305090154875 : Int) * 1099511627776 * (1893933100677 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G010082E0LogDown - (1 : Rat)) / (q11EdgeS001G010082E0LogDown + (1 : Rat))) = N3.frac (-305090154875) (1893933100677) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G010082E0LogDown = ((q11EdgeS001G010082E0LogDown - (1 : Rat)) / (q11EdgeS001G010082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G010082E0LogDown = N3.frac (-305090154875) (1893933100677) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G010082E0LogY = N3.frac (-305090154875) (1893933100677) := rfl
  have hInt23 : (1893933100677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1893933100677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-305090154875 : Int) * 1893933100677 = (-305090154875 : Int) * 1893933100677 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G010082E0LogDown = q11EdgeS001G010082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G010082E0LogH0 : Rat := ((155303092642728565878427453308740086812452130755072915333714189323706419025479167460430554160936167110808957325866786152284 : Rat) / 153950328369324221947772936989347714616067663258551893134347386533217884921900294105700835556847609033571852894540851042909)
def q11EdgeS001G010082E0LogH1 : Rat := ((14533350189016242060395446292129547760420058441870370068826083561832987535925870240189219957314007 : Rat) / 42919173570951590925022832596606293849918724484629048516094263641952928960508938682114394147842021)
def q11EdgeS001G010082E0LogH2 : Rat := ((12191608957637600583713003819367113733779448543536769791775958624687741024 : Rat) / 59826292010056964195989843918020402345067361017090811656959301407601595745)
def q11EdgeS001G010082E0LogH3 : Rat := ((486357003222068420870405382687807814432315897583 : Rat) / 3335744766618766133100208414704957599853770470581)
def q11EdgeS001G010082E0LogH4 : Rat := ((45223937723518308611484 : Rat) / 398553621093332824206481)
def q11EdgeS001G010082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G010082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G010082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G010082E0LogP1 : Rat := ((93080002601651486265625 : Rat) / 3586982589839995417858329)
def q11EdgeS001G010082E0LogP2 : Rat := ((8663886884323447451799205988135548008056640625 : Rat) / 12866444099815240799100803885290550742293114672241)
def q11EdgeS001G010082E0LogP3 : Rat := ((806434613733240678250822214640390170627023044558403993839263916015625 : Rat) / 46151710979186800951192165308187167523337678498898626135368603943006945289)
def q11EdgeS001G010082E0LogP4 : Rat := ((75062935944351853726717344178519067683319998782937938450977645873816248111784458160400390625 : Rat) / 165545383773670422139373782872624276278257937297854901419220731190389868847677334916726948855962081)
def q11EdgeS001G010082E0LogP5 : Rat := ((6986858272987869407967256311323832350140301751779042911547552971415236815681644941771238948778249323368072509765625 : Rat) / 593808409424536284655695614101769756376260986854414444946768490913840413270186848693417508576412206272348575450371854022649)
def q11EdgeS001G010082E0LogP6 : Rat := ((650336786227081094739760551432377748340888805708374643217214017881096263929632653772298866201243667827095771597247221507132053375244140625 : Rat) / 2129980426306391505461081092180655533673145620468366181588442705281397298969071720093994665889278112909907736569951443757221323400821397291039293521)
theorem q11EdgeS001G010082E0LogH6_exact : hsum (q11EdgeS001G010082E0LogY ^ 2) 6 0 = q11EdgeS001G010082E0LogH6 := by
  have hBridge1 : q11EdgeS001G010082E0LogY = N3.frac (-305090154875) (1893933100677) := rfl
  have hInt2 : (1893933100677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893933100677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3586982589839995417858329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-305090154875 : Int) * (-305090154875 : Int) * (3586982589839995417858329 : Int) = (93080002601651486265625 : Int) * 1893933100677 * 1893933100677 := rfl
  have hBridge6 : (q11EdgeS001G010082E0LogY * q11EdgeS001G010082E0LogY) = N3.frac (93080002601651486265625) (3586982589839995417858329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082E0LogY ^ 2) = (q11EdgeS001G010082E0LogY * q11EdgeS001G010082E0LogY) := pow_two q11EdgeS001G010082E0LogY
  have hBridge8 : (q11EdgeS001G010082E0LogY ^ 2) = N3.frac (93080002601651486265625) (3586982589839995417858329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G010082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G010082E0LogH5_exact : hsum (q11EdgeS001G010082E0LogY ^ 2) 5 1 = q11EdgeS001G010082E0LogH5 := by
  have hBridge1 : q11EdgeS001G010082E0LogY = N3.frac (-305090154875) (1893933100677) := rfl
  have hInt2 : (1893933100677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893933100677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3586982589839995417858329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-305090154875 : Int) * (-305090154875 : Int) * (3586982589839995417858329 : Int) = (93080002601651486265625 : Int) * 1893933100677 * 1893933100677 := rfl
  have hBridge6 : (q11EdgeS001G010082E0LogY * q11EdgeS001G010082E0LogY) = N3.frac (93080002601651486265625) (3586982589839995417858329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082E0LogY ^ 2) = (q11EdgeS001G010082E0LogY * q11EdgeS001G010082E0LogY) := pow_two q11EdgeS001G010082E0LogY
  have hBridge8 : (q11EdgeS001G010082E0LogY ^ 2) = N3.frac (93080002601651486265625) (3586982589839995417858329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G010082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3586982589839995417858329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93080002601651486265625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3586982589839995417858329 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G010082E0LogY ^ 2) * q11EdgeS001G010082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G010082E0LogY ^ 2) * q11EdgeS001G010082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G010082E0LogY ^ 2) * q11EdgeS001G010082E0LogH6)) = q11EdgeS001G010082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G010082E0LogY ^ 2) 5 0 q11EdgeS001G010082E0LogH6 q11EdgeS001G010082E0LogH5 q11EdgeS001G010082E0LogH6_exact hBridge32
theorem q11EdgeS001G010082E0LogH4_exact : hsum (q11EdgeS001G010082E0LogY ^ 2) 4 2 = q11EdgeS001G010082E0LogH4 := by
  have hBridge1 : q11EdgeS001G010082E0LogY = N3.frac (-305090154875) (1893933100677) := rfl
  have hInt2 : (1893933100677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893933100677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3586982589839995417858329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-305090154875 : Int) * (-305090154875 : Int) * (3586982589839995417858329 : Int) = (93080002601651486265625 : Int) * 1893933100677 * 1893933100677 := rfl
  have hBridge6 : (q11EdgeS001G010082E0LogY * q11EdgeS001G010082E0LogY) = N3.frac (93080002601651486265625) (3586982589839995417858329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082E0LogY ^ 2) = (q11EdgeS001G010082E0LogY * q11EdgeS001G010082E0LogY) := pow_two q11EdgeS001G010082E0LogY
  have hBridge8 : (q11EdgeS001G010082E0LogY ^ 2) = N3.frac (93080002601651486265625) (3586982589839995417858329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082E0LogH4 = N3.frac (45223937723518308611484) (398553621093332824206481) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G010082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3586982589839995417858329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3586982589839995417858329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93080002601651486265625 : Int) * (1 : Int) * (3586982589839995417858329 : Int) = (8461818418331953296875 : Int) * 3586982589839995417858329 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G010082E0LogY ^ 2) * q11EdgeS001G010082E0LogH5) = N3.frac (8461818418331953296875) (3586982589839995417858329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3586982589839995417858329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (398553621093332824206481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3586982589839995417858329 + (8461818418331953296875 : Int) * 9) * (398553621093332824206481 : Int) = (45223937723518308611484 : Int) * 9 * 3586982589839995417858329 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G010082E0LogY ^ 2) * q11EdgeS001G010082E0LogH5)) = N3.frac (45223937723518308611484) (398553621093332824206481) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (398553621093332824206481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (398553621093332824206481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (45223937723518308611484 : Int) * 398553621093332824206481 = (45223937723518308611484 : Int) * 398553621093332824206481 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G010082E0LogY ^ 2) * q11EdgeS001G010082E0LogH5)) = q11EdgeS001G010082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G010082E0LogY ^ 2) 4 1 q11EdgeS001G010082E0LogH5 q11EdgeS001G010082E0LogH4 q11EdgeS001G010082E0LogH5_exact hBridge32
theorem q11EdgeS001G010082E0LogH3_exact : hsum (q11EdgeS001G010082E0LogY ^ 2) 3 3 = q11EdgeS001G010082E0LogH3 := by
  have hBridge1 : q11EdgeS001G010082E0LogY = N3.frac (-305090154875) (1893933100677) := rfl
  have hInt2 : (1893933100677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893933100677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3586982589839995417858329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-305090154875 : Int) * (-305090154875 : Int) * (3586982589839995417858329 : Int) = (93080002601651486265625 : Int) * 1893933100677 * 1893933100677 := rfl
  have hBridge6 : (q11EdgeS001G010082E0LogY * q11EdgeS001G010082E0LogY) = N3.frac (93080002601651486265625) (3586982589839995417858329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082E0LogY ^ 2) = (q11EdgeS001G010082E0LogY * q11EdgeS001G010082E0LogY) := pow_two q11EdgeS001G010082E0LogY
  have hBridge8 : (q11EdgeS001G010082E0LogY ^ 2) = N3.frac (93080002601651486265625) (3586982589839995417858329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082E0LogH3 = N3.frac (486357003222068420870405382687807814432315897583) (3335744766618766133100208414704957599853770470581) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G010082E0LogH4 = N3.frac (45223937723518308611484) (398553621093332824206481) := rfl
  have hInt19 : (3586982589839995417858329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (398553621093332824206481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (476534966659823733300029773529279657121967210083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93080002601651486265625 : Int) * (45223937723518308611484 : Int) * (476534966659823733300029773529279657121967210083 : Int) = (1403148080320669652910801308361165330049812500 : Int) * 3586982589839995417858329 * 398553621093332824206481 := rfl
  have hBridge23 : ((q11EdgeS001G010082E0LogY ^ 2) * q11EdgeS001G010082E0LogH4) = N3.frac (1403148080320669652910801308361165330049812500) (476534966659823733300029773529279657121967210083) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (476534966659823733300029773529279657121967210083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3335744766618766133100208414704957599853770470581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 476534966659823733300029773529279657121967210083 + (1403148080320669652910801308361165330049812500 : Int) * 7) * (3335744766618766133100208414704957599853770470581 : Int) = (486357003222068420870405382687807814432315897583 : Int) * 7 * 476534966659823733300029773529279657121967210083 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G010082E0LogY ^ 2) * q11EdgeS001G010082E0LogH4)) = N3.frac (486357003222068420870405382687807814432315897583) (3335744766618766133100208414704957599853770470581) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3335744766618766133100208414704957599853770470581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3335744766618766133100208414704957599853770470581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (486357003222068420870405382687807814432315897583 : Int) * 3335744766618766133100208414704957599853770470581 = (486357003222068420870405382687807814432315897583 : Int) * 3335744766618766133100208414704957599853770470581 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G010082E0LogY ^ 2) * q11EdgeS001G010082E0LogH4)) = q11EdgeS001G010082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G010082E0LogY ^ 2) 3 2 q11EdgeS001G010082E0LogH4 q11EdgeS001G010082E0LogH3 q11EdgeS001G010082E0LogH4_exact hBridge32
theorem q11EdgeS001G010082E0LogH2_exact : hsum (q11EdgeS001G010082E0LogY ^ 2) 2 4 = q11EdgeS001G010082E0LogH2 := by
  have hBridge1 : q11EdgeS001G010082E0LogY = N3.frac (-305090154875) (1893933100677) := rfl
  have hInt2 : (1893933100677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893933100677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3586982589839995417858329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-305090154875 : Int) * (-305090154875 : Int) * (3586982589839995417858329 : Int) = (93080002601651486265625 : Int) * 1893933100677 * 1893933100677 := rfl
  have hBridge6 : (q11EdgeS001G010082E0LogY * q11EdgeS001G010082E0LogY) = N3.frac (93080002601651486265625) (3586982589839995417858329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082E0LogY ^ 2) = (q11EdgeS001G010082E0LogY * q11EdgeS001G010082E0LogY) := pow_two q11EdgeS001G010082E0LogY
  have hBridge8 : (q11EdgeS001G010082E0LogY ^ 2) = N3.frac (93080002601651486265625) (3586982589839995417858329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082E0LogH2 = N3.frac (12191608957637600583713003819367113733779448543536769791775958624687741024) (59826292010056964195989843918020402345067361017090811656959301407601595745) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G010082E0LogH3 = N3.frac (486357003222068420870405382687807814432315897583) (3335744766618766133100208414704957599853770470581) := rfl
  have hInt19 : (3586982589839995417858329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3335744766618766133100208414704957599853770470581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11965258402011392839197968783604080469013472203418162331391860281520319149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93080002601651486265625 : Int) * (486357003222068420870405382687807814432315897583 : Int) * (11965258402011392839197968783604080469013472203418162331391860281520319149 : Int) = (45270111125241548903007007152606652953195268023721492076819668633484375 : Int) * 3586982589839995417858329 * 3335744766618766133100208414704957599853770470581 := rfl
  have hBridge23 : ((q11EdgeS001G010082E0LogY ^ 2) * q11EdgeS001G010082E0LogH3) = N3.frac (45270111125241548903007007152606652953195268023721492076819668633484375) (11965258402011392839197968783604080469013472203418162331391860281520319149) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11965258402011392839197968783604080469013472203418162331391860281520319149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (59826292010056964195989843918020402345067361017090811656959301407601595745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11965258402011392839197968783604080469013472203418162331391860281520319149 + (45270111125241548903007007152606652953195268023721492076819668633484375 : Int) * 5) * (59826292010056964195989843918020402345067361017090811656959301407601595745 : Int) = (12191608957637600583713003819367113733779448543536769791775958624687741024 : Int) * 5 * 11965258402011392839197968783604080469013472203418162331391860281520319149 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G010082E0LogY ^ 2) * q11EdgeS001G010082E0LogH3)) = N3.frac (12191608957637600583713003819367113733779448543536769791775958624687741024) (59826292010056964195989843918020402345067361017090811656959301407601595745) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (59826292010056964195989843918020402345067361017090811656959301407601595745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (59826292010056964195989843918020402345067361017090811656959301407601595745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12191608957637600583713003819367113733779448543536769791775958624687741024 : Int) * 59826292010056964195989843918020402345067361017090811656959301407601595745 = (12191608957637600583713003819367113733779448543536769791775958624687741024 : Int) * 59826292010056964195989843918020402345067361017090811656959301407601595745 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G010082E0LogY ^ 2) * q11EdgeS001G010082E0LogH3)) = q11EdgeS001G010082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G010082E0LogY ^ 2) 2 3 q11EdgeS001G010082E0LogH3 q11EdgeS001G010082E0LogH2 q11EdgeS001G010082E0LogH3_exact hBridge32
theorem q11EdgeS001G010082E0LogH1_exact : hsum (q11EdgeS001G010082E0LogY ^ 2) 1 5 = q11EdgeS001G010082E0LogH1 := by
  have hBridge1 : q11EdgeS001G010082E0LogY = N3.frac (-305090154875) (1893933100677) := rfl
  have hInt2 : (1893933100677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893933100677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3586982589839995417858329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-305090154875 : Int) * (-305090154875 : Int) * (3586982589839995417858329 : Int) = (93080002601651486265625 : Int) * 1893933100677 * 1893933100677 := rfl
  have hBridge6 : (q11EdgeS001G010082E0LogY * q11EdgeS001G010082E0LogY) = N3.frac (93080002601651486265625) (3586982589839995417858329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082E0LogY ^ 2) = (q11EdgeS001G010082E0LogY * q11EdgeS001G010082E0LogY) := pow_two q11EdgeS001G010082E0LogY
  have hBridge8 : (q11EdgeS001G010082E0LogY ^ 2) = N3.frac (93080002601651486265625) (3586982589839995417858329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082E0LogH1 = N3.frac (14533350189016242060395446292129547760420058441870370068826083561832987535925870240189219957314007) (42919173570951590925022832596606293849918724484629048516094263641952928960508938682114394147842021) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G010082E0LogH2 = N3.frac (12191608957637600583713003819367113733779448543536769791775958624687741024) (59826292010056964195989843918020402345067361017090811656959301407601595745) := rfl
  have hInt19 : (3586982589839995417858329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (59826292010056964195989843918020402345067361017090811656959301407601595745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42919173570951590925022832596606293849918724484629048516094263641952928960508938682114394147842021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93080002601651486265625 : Int) * (12191608957637600583713003819367113733779448543536769791775958624687741024 : Int) * (42919173570951590925022832596606293849918724484629048516094263641952928960508938682114394147842021 : Int) = (226958998699045085387835426594116477113816946994020563461329014515344549089557346151088574700000 : Int) * 3586982589839995417858329 * 59826292010056964195989843918020402345067361017090811656959301407601595745 := rfl
  have hBridge23 : ((q11EdgeS001G010082E0LogY ^ 2) * q11EdgeS001G010082E0LogH2) = N3.frac (226958998699045085387835426594116477113816946994020563461329014515344549089557346151088574700000) (42919173570951590925022832596606293849918724484629048516094263641952928960508938682114394147842021) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42919173570951590925022832596606293849918724484629048516094263641952928960508938682114394147842021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (42919173570951590925022832596606293849918724484629048516094263641952928960508938682114394147842021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42919173570951590925022832596606293849918724484629048516094263641952928960508938682114394147842021 + (226958998699045085387835426594116477113816946994020563461329014515344549089557346151088574700000 : Int) * 3) * (42919173570951590925022832596606293849918724484629048516094263641952928960508938682114394147842021 : Int) = (14533350189016242060395446292129547760420058441870370068826083561832987535925870240189219957314007 : Int) * 3 * 42919173570951590925022832596606293849918724484629048516094263641952928960508938682114394147842021 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G010082E0LogY ^ 2) * q11EdgeS001G010082E0LogH2)) = N3.frac (14533350189016242060395446292129547760420058441870370068826083561832987535925870240189219957314007) (42919173570951590925022832596606293849918724484629048516094263641952928960508938682114394147842021) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (42919173570951590925022832596606293849918724484629048516094263641952928960508938682114394147842021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (42919173570951590925022832596606293849918724484629048516094263641952928960508938682114394147842021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14533350189016242060395446292129547760420058441870370068826083561832987535925870240189219957314007 : Int) * 42919173570951590925022832596606293849918724484629048516094263641952928960508938682114394147842021 = (14533350189016242060395446292129547760420058441870370068826083561832987535925870240189219957314007 : Int) * 42919173570951590925022832596606293849918724484629048516094263641952928960508938682114394147842021 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G010082E0LogY ^ 2) * q11EdgeS001G010082E0LogH2)) = q11EdgeS001G010082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G010082E0LogY ^ 2) 1 4 q11EdgeS001G010082E0LogH2 q11EdgeS001G010082E0LogH1 q11EdgeS001G010082E0LogH2_exact hBridge32
theorem q11EdgeS001G010082E0LogH0_exact : hsum (q11EdgeS001G010082E0LogY ^ 2) 0 6 = q11EdgeS001G010082E0LogH0 := by
  have hBridge1 : q11EdgeS001G010082E0LogY = N3.frac (-305090154875) (1893933100677) := rfl
  have hInt2 : (1893933100677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893933100677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3586982589839995417858329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-305090154875 : Int) * (-305090154875 : Int) * (3586982589839995417858329 : Int) = (93080002601651486265625 : Int) * 1893933100677 * 1893933100677 := rfl
  have hBridge6 : (q11EdgeS001G010082E0LogY * q11EdgeS001G010082E0LogY) = N3.frac (93080002601651486265625) (3586982589839995417858329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082E0LogY ^ 2) = (q11EdgeS001G010082E0LogY * q11EdgeS001G010082E0LogY) := pow_two q11EdgeS001G010082E0LogY
  have hBridge8 : (q11EdgeS001G010082E0LogY ^ 2) = N3.frac (93080002601651486265625) (3586982589839995417858329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082E0LogH0 = N3.frac (155303092642728565878427453308740086812452130755072915333714189323706419025479167460430554160936167110808957325866786152284) (153950328369324221947772936989347714616067663258551893134347386533217884921900294105700835556847609033571852894540851042909) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G010082E0LogH1 = N3.frac (14533350189016242060395446292129547760420058441870370068826083561832987535925870240189219957314007) (42919173570951590925022832596606293849918724484629048516094263641952928960508938682114394147842021) := rfl
  have hInt19 : (3586982589839995417858329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (42919173570951590925022832596606293849918724484629048516094263641952928960508938682114394147842021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (153950328369324221947772936989347714616067663258551893134347386533217884921900294105700835556847609033571852894540851042909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93080002601651486265625 : Int) * (14533350189016242060395446292129547760420058441870370068826083561832987535925870240189219957314007 : Int) * (153950328369324221947772936989347714616067663258551893134347386533217884921900294105700835556847609033571852894540851042909 : Int) = (1352764273404343930654516319392372196384467496521022199366802790488534103578873354729718604088558077237104431325935109375 : Int) * 3586982589839995417858329 * 42919173570951590925022832596606293849918724484629048516094263641952928960508938682114394147842021 := rfl
  have hBridge23 : ((q11EdgeS001G010082E0LogY ^ 2) * q11EdgeS001G010082E0LogH1) = N3.frac (1352764273404343930654516319392372196384467496521022199366802790488534103578873354729718604088558077237104431325935109375) (153950328369324221947772936989347714616067663258551893134347386533217884921900294105700835556847609033571852894540851042909) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (153950328369324221947772936989347714616067663258551893134347386533217884921900294105700835556847609033571852894540851042909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (153950328369324221947772936989347714616067663258551893134347386533217884921900294105700835556847609033571852894540851042909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 153950328369324221947772936989347714616067663258551893134347386533217884921900294105700835556847609033571852894540851042909 + (1352764273404343930654516319392372196384467496521022199366802790488534103578873354729718604088558077237104431325935109375 : Int) * 1) * (153950328369324221947772936989347714616067663258551893134347386533217884921900294105700835556847609033571852894540851042909 : Int) = (155303092642728565878427453308740086812452130755072915333714189323706419025479167460430554160936167110808957325866786152284 : Int) * 1 * 153950328369324221947772936989347714616067663258551893134347386533217884921900294105700835556847609033571852894540851042909 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G010082E0LogY ^ 2) * q11EdgeS001G010082E0LogH1)) = N3.frac (155303092642728565878427453308740086812452130755072915333714189323706419025479167460430554160936167110808957325866786152284) (153950328369324221947772936989347714616067663258551893134347386533217884921900294105700835556847609033571852894540851042909) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (153950328369324221947772936989347714616067663258551893134347386533217884921900294105700835556847609033571852894540851042909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (153950328369324221947772936989347714616067663258551893134347386533217884921900294105700835556847609033571852894540851042909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (155303092642728565878427453308740086812452130755072915333714189323706419025479167460430554160936167110808957325866786152284 : Int) * 153950328369324221947772936989347714616067663258551893134347386533217884921900294105700835556847609033571852894540851042909 = (155303092642728565878427453308740086812452130755072915333714189323706419025479167460430554160936167110808957325866786152284 : Int) * 153950328369324221947772936989347714616067663258551893134347386533217884921900294105700835556847609033571852894540851042909 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G010082E0LogY ^ 2) * q11EdgeS001G010082E0LogH1)) = q11EdgeS001G010082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G010082E0LogY ^ 2) 0 5 q11EdgeS001G010082E0LogH1 q11EdgeS001G010082E0LogH0 q11EdgeS001G010082E0LogH1_exact hBridge32
theorem q11EdgeS001G010082E0LogP0_exact : (q11EdgeS001G010082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G010082E0LogP0 := by
  have hBridge1 : q11EdgeS001G010082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G010082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G010082E0LogP1_exact : (q11EdgeS001G010082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G010082E0LogP1 := by
  have hBridge1 : q11EdgeS001G010082E0LogP1 = N3.frac (93080002601651486265625) (3586982589839995417858329) := rfl
  have hBridge2 : q11EdgeS001G010082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G010082E0LogY = N3.frac (-305090154875) (1893933100677) := rfl
  have hInt4 : (1893933100677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1893933100677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3586982589839995417858329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-305090154875 : Int) * (-305090154875 : Int) * (3586982589839995417858329 : Int) = (93080002601651486265625 : Int) * 1893933100677 * 1893933100677 := rfl
  have hBridge8 : (q11EdgeS001G010082E0LogY * q11EdgeS001G010082E0LogY) = N3.frac (93080002601651486265625) (3586982589839995417858329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082E0LogY ^ 2) = (q11EdgeS001G010082E0LogY * q11EdgeS001G010082E0LogY) := pow_two q11EdgeS001G010082E0LogY
  have hBridge10 : (q11EdgeS001G010082E0LogY ^ 2) = N3.frac (93080002601651486265625) (3586982589839995417858329) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3586982589839995417858329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3586982589839995417858329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (93080002601651486265625 : Int) * (3586982589839995417858329 : Int) = (93080002601651486265625 : Int) * 1 * 3586982589839995417858329 := rfl
  have hBridge15 : (q11EdgeS001G010082E0LogP0 * (q11EdgeS001G010082E0LogY ^ 2)) = N3.frac (93080002601651486265625) (3586982589839995417858329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3586982589839995417858329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3586982589839995417858329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (93080002601651486265625 : Int) * 3586982589839995417858329 = (93080002601651486265625 : Int) * 3586982589839995417858329 := rfl
  have hBridge19 : (q11EdgeS001G010082E0LogP0 * (q11EdgeS001G010082E0LogY ^ 2)) = q11EdgeS001G010082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082E0LogY ^ 2) 0 q11EdgeS001G010082E0LogP0 q11EdgeS001G010082E0LogP1 q11EdgeS001G010082E0LogP0_exact hBridge19
theorem q11EdgeS001G010082E0LogP2_exact : (q11EdgeS001G010082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G010082E0LogP2 := by
  have hBridge1 : q11EdgeS001G010082E0LogP2 = N3.frac (8663886884323447451799205988135548008056640625) (12866444099815240799100803885290550742293114672241) := rfl
  have hBridge2 : q11EdgeS001G010082E0LogP1 = N3.frac (93080002601651486265625) (3586982589839995417858329) := rfl
  have hBridge3 : q11EdgeS001G010082E0LogY = N3.frac (-305090154875) (1893933100677) := rfl
  have hInt4 : (1893933100677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1893933100677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3586982589839995417858329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-305090154875 : Int) * (-305090154875 : Int) * (3586982589839995417858329 : Int) = (93080002601651486265625 : Int) * 1893933100677 * 1893933100677 := rfl
  have hBridge8 : (q11EdgeS001G010082E0LogY * q11EdgeS001G010082E0LogY) = N3.frac (93080002601651486265625) (3586982589839995417858329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082E0LogY ^ 2) = (q11EdgeS001G010082E0LogY * q11EdgeS001G010082E0LogY) := pow_two q11EdgeS001G010082E0LogY
  have hBridge10 : (q11EdgeS001G010082E0LogY ^ 2) = N3.frac (93080002601651486265625) (3586982589839995417858329) := hBridge9.trans hBridge8
  have hInt11 : (3586982589839995417858329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3586982589839995417858329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12866444099815240799100803885290550742293114672241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (93080002601651486265625 : Int) * (93080002601651486265625 : Int) * (12866444099815240799100803885290550742293114672241 : Int) = (8663886884323447451799205988135548008056640625 : Int) * 3586982589839995417858329 * 3586982589839995417858329 := rfl
  have hBridge15 : (q11EdgeS001G010082E0LogP1 * (q11EdgeS001G010082E0LogY ^ 2)) = N3.frac (8663886884323447451799205988135548008056640625) (12866444099815240799100803885290550742293114672241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12866444099815240799100803885290550742293114672241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12866444099815240799100803885290550742293114672241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8663886884323447451799205988135548008056640625 : Int) * 12866444099815240799100803885290550742293114672241 = (8663886884323447451799205988135548008056640625 : Int) * 12866444099815240799100803885290550742293114672241 := rfl
  have hBridge19 : (q11EdgeS001G010082E0LogP1 * (q11EdgeS001G010082E0LogY ^ 2)) = q11EdgeS001G010082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082E0LogY ^ 2) 1 q11EdgeS001G010082E0LogP1 q11EdgeS001G010082E0LogP2 q11EdgeS001G010082E0LogP1_exact hBridge19
theorem q11EdgeS001G010082E0LogP3_exact : (q11EdgeS001G010082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G010082E0LogP3 := by
  have hBridge1 : q11EdgeS001G010082E0LogP3 = N3.frac (806434613733240678250822214640390170627023044558403993839263916015625) (46151710979186800951192165308187167523337678498898626135368603943006945289) := rfl
  have hBridge2 : q11EdgeS001G010082E0LogP2 = N3.frac (8663886884323447451799205988135548008056640625) (12866444099815240799100803885290550742293114672241) := rfl
  have hBridge3 : q11EdgeS001G010082E0LogY = N3.frac (-305090154875) (1893933100677) := rfl
  have hInt4 : (1893933100677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1893933100677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3586982589839995417858329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-305090154875 : Int) * (-305090154875 : Int) * (3586982589839995417858329 : Int) = (93080002601651486265625 : Int) * 1893933100677 * 1893933100677 := rfl
  have hBridge8 : (q11EdgeS001G010082E0LogY * q11EdgeS001G010082E0LogY) = N3.frac (93080002601651486265625) (3586982589839995417858329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082E0LogY ^ 2) = (q11EdgeS001G010082E0LogY * q11EdgeS001G010082E0LogY) := pow_two q11EdgeS001G010082E0LogY
  have hBridge10 : (q11EdgeS001G010082E0LogY ^ 2) = N3.frac (93080002601651486265625) (3586982589839995417858329) := hBridge9.trans hBridge8
  have hInt11 : (12866444099815240799100803885290550742293114672241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3586982589839995417858329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (46151710979186800951192165308187167523337678498898626135368603943006945289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8663886884323447451799205988135548008056640625 : Int) * (93080002601651486265625 : Int) * (46151710979186800951192165308187167523337678498898626135368603943006945289 : Int) = (806434613733240678250822214640390170627023044558403993839263916015625 : Int) * 12866444099815240799100803885290550742293114672241 * 3586982589839995417858329 := rfl
  have hBridge15 : (q11EdgeS001G010082E0LogP2 * (q11EdgeS001G010082E0LogY ^ 2)) = N3.frac (806434613733240678250822214640390170627023044558403993839263916015625) (46151710979186800951192165308187167523337678498898626135368603943006945289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (46151710979186800951192165308187167523337678498898626135368603943006945289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (46151710979186800951192165308187167523337678498898626135368603943006945289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (806434613733240678250822214640390170627023044558403993839263916015625 : Int) * 46151710979186800951192165308187167523337678498898626135368603943006945289 = (806434613733240678250822214640390170627023044558403993839263916015625 : Int) * 46151710979186800951192165308187167523337678498898626135368603943006945289 := rfl
  have hBridge19 : (q11EdgeS001G010082E0LogP2 * (q11EdgeS001G010082E0LogY ^ 2)) = q11EdgeS001G010082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082E0LogY ^ 2) 2 q11EdgeS001G010082E0LogP2 q11EdgeS001G010082E0LogP3 q11EdgeS001G010082E0LogP2_exact hBridge19
theorem q11EdgeS001G010082E0LogP4_exact : (q11EdgeS001G010082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G010082E0LogP4 := by
  have hBridge1 : q11EdgeS001G010082E0LogP4 = N3.frac (75062935944351853726717344178519067683319998782937938450977645873816248111784458160400390625) (165545383773670422139373782872624276278257937297854901419220731190389868847677334916726948855962081) := rfl
  have hBridge2 : q11EdgeS001G010082E0LogP3 = N3.frac (806434613733240678250822214640390170627023044558403993839263916015625) (46151710979186800951192165308187167523337678498898626135368603943006945289) := rfl
  have hBridge3 : q11EdgeS001G010082E0LogY = N3.frac (-305090154875) (1893933100677) := rfl
  have hInt4 : (1893933100677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1893933100677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3586982589839995417858329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-305090154875 : Int) * (-305090154875 : Int) * (3586982589839995417858329 : Int) = (93080002601651486265625 : Int) * 1893933100677 * 1893933100677 := rfl
  have hBridge8 : (q11EdgeS001G010082E0LogY * q11EdgeS001G010082E0LogY) = N3.frac (93080002601651486265625) (3586982589839995417858329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082E0LogY ^ 2) = (q11EdgeS001G010082E0LogY * q11EdgeS001G010082E0LogY) := pow_two q11EdgeS001G010082E0LogY
  have hBridge10 : (q11EdgeS001G010082E0LogY ^ 2) = N3.frac (93080002601651486265625) (3586982589839995417858329) := hBridge9.trans hBridge8
  have hInt11 : (46151710979186800951192165308187167523337678498898626135368603943006945289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3586982589839995417858329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (165545383773670422139373782872624276278257937297854901419220731190389868847677334916726948855962081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (806434613733240678250822214640390170627023044558403993839263916015625 : Int) * (93080002601651486265625 : Int) * (165545383773670422139373782872624276278257937297854901419220731190389868847677334916726948855962081 : Int) = (75062935944351853726717344178519067683319998782937938450977645873816248111784458160400390625 : Int) * 46151710979186800951192165308187167523337678498898626135368603943006945289 * 3586982589839995417858329 := rfl
  have hBridge15 : (q11EdgeS001G010082E0LogP3 * (q11EdgeS001G010082E0LogY ^ 2)) = N3.frac (75062935944351853726717344178519067683319998782937938450977645873816248111784458160400390625) (165545383773670422139373782872624276278257937297854901419220731190389868847677334916726948855962081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (165545383773670422139373782872624276278257937297854901419220731190389868847677334916726948855962081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (165545383773670422139373782872624276278257937297854901419220731190389868847677334916726948855962081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (75062935944351853726717344178519067683319998782937938450977645873816248111784458160400390625 : Int) * 165545383773670422139373782872624276278257937297854901419220731190389868847677334916726948855962081 = (75062935944351853726717344178519067683319998782937938450977645873816248111784458160400390625 : Int) * 165545383773670422139373782872624276278257937297854901419220731190389868847677334916726948855962081 := rfl
  have hBridge19 : (q11EdgeS001G010082E0LogP3 * (q11EdgeS001G010082E0LogY ^ 2)) = q11EdgeS001G010082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082E0LogY ^ 2) 3 q11EdgeS001G010082E0LogP3 q11EdgeS001G010082E0LogP4 q11EdgeS001G010082E0LogP3_exact hBridge19
theorem q11EdgeS001G010082E0LogP5_exact : (q11EdgeS001G010082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G010082E0LogP5 := by
  have hBridge1 : q11EdgeS001G010082E0LogP5 = N3.frac (6986858272987869407967256311323832350140301751779042911547552971415236815681644941771238948778249323368072509765625) (593808409424536284655695614101769756376260986854414444946768490913840413270186848693417508576412206272348575450371854022649) := rfl
  have hBridge2 : q11EdgeS001G010082E0LogP4 = N3.frac (75062935944351853726717344178519067683319998782937938450977645873816248111784458160400390625) (165545383773670422139373782872624276278257937297854901419220731190389868847677334916726948855962081) := rfl
  have hBridge3 : q11EdgeS001G010082E0LogY = N3.frac (-305090154875) (1893933100677) := rfl
  have hInt4 : (1893933100677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1893933100677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3586982589839995417858329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-305090154875 : Int) * (-305090154875 : Int) * (3586982589839995417858329 : Int) = (93080002601651486265625 : Int) * 1893933100677 * 1893933100677 := rfl
  have hBridge8 : (q11EdgeS001G010082E0LogY * q11EdgeS001G010082E0LogY) = N3.frac (93080002601651486265625) (3586982589839995417858329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082E0LogY ^ 2) = (q11EdgeS001G010082E0LogY * q11EdgeS001G010082E0LogY) := pow_two q11EdgeS001G010082E0LogY
  have hBridge10 : (q11EdgeS001G010082E0LogY ^ 2) = N3.frac (93080002601651486265625) (3586982589839995417858329) := hBridge9.trans hBridge8
  have hInt11 : (165545383773670422139373782872624276278257937297854901419220731190389868847677334916726948855962081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3586982589839995417858329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (593808409424536284655695614101769756376260986854414444946768490913840413270186848693417508576412206272348575450371854022649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (75062935944351853726717344178519067683319998782937938450977645873816248111784458160400390625 : Int) * (93080002601651486265625 : Int) * (593808409424536284655695614101769756376260986854414444946768490913840413270186848693417508576412206272348575450371854022649 : Int) = (6986858272987869407967256311323832350140301751779042911547552971415236815681644941771238948778249323368072509765625 : Int) * 165545383773670422139373782872624276278257937297854901419220731190389868847677334916726948855962081 * 3586982589839995417858329 := rfl
  have hBridge15 : (q11EdgeS001G010082E0LogP4 * (q11EdgeS001G010082E0LogY ^ 2)) = N3.frac (6986858272987869407967256311323832350140301751779042911547552971415236815681644941771238948778249323368072509765625) (593808409424536284655695614101769756376260986854414444946768490913840413270186848693417508576412206272348575450371854022649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (593808409424536284655695614101769756376260986854414444946768490913840413270186848693417508576412206272348575450371854022649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (593808409424536284655695614101769756376260986854414444946768490913840413270186848693417508576412206272348575450371854022649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6986858272987869407967256311323832350140301751779042911547552971415236815681644941771238948778249323368072509765625 : Int) * 593808409424536284655695614101769756376260986854414444946768490913840413270186848693417508576412206272348575450371854022649 = (6986858272987869407967256311323832350140301751779042911547552971415236815681644941771238948778249323368072509765625 : Int) * 593808409424536284655695614101769756376260986854414444946768490913840413270186848693417508576412206272348575450371854022649 := rfl
  have hBridge19 : (q11EdgeS001G010082E0LogP4 * (q11EdgeS001G010082E0LogY ^ 2)) = q11EdgeS001G010082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082E0LogY ^ 2) 4 q11EdgeS001G010082E0LogP4 q11EdgeS001G010082E0LogP5 q11EdgeS001G010082E0LogP4_exact hBridge19
theorem q11EdgeS001G010082E0LogP6_exact : (q11EdgeS001G010082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G010082E0LogP6 := by
  have hBridge1 : q11EdgeS001G010082E0LogP6 = N3.frac (650336786227081094739760551432377748340888805708374643217214017881096263929632653772298866201243667827095771597247221507132053375244140625) (2129980426306391505461081092180655533673145620468366181588442705281397298969071720093994665889278112909907736569951443757221323400821397291039293521) := rfl
  have hBridge2 : q11EdgeS001G010082E0LogP5 = N3.frac (6986858272987869407967256311323832350140301751779042911547552971415236815681644941771238948778249323368072509765625) (593808409424536284655695614101769756376260986854414444946768490913840413270186848693417508576412206272348575450371854022649) := rfl
  have hBridge3 : q11EdgeS001G010082E0LogY = N3.frac (-305090154875) (1893933100677) := rfl
  have hInt4 : (1893933100677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1893933100677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3586982589839995417858329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-305090154875 : Int) * (-305090154875 : Int) * (3586982589839995417858329 : Int) = (93080002601651486265625 : Int) * 1893933100677 * 1893933100677 := rfl
  have hBridge8 : (q11EdgeS001G010082E0LogY * q11EdgeS001G010082E0LogY) = N3.frac (93080002601651486265625) (3586982589839995417858329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082E0LogY ^ 2) = (q11EdgeS001G010082E0LogY * q11EdgeS001G010082E0LogY) := pow_two q11EdgeS001G010082E0LogY
  have hBridge10 : (q11EdgeS001G010082E0LogY ^ 2) = N3.frac (93080002601651486265625) (3586982589839995417858329) := hBridge9.trans hBridge8
  have hInt11 : (593808409424536284655695614101769756376260986854414444946768490913840413270186848693417508576412206272348575450371854022649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3586982589839995417858329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2129980426306391505461081092180655533673145620468366181588442705281397298969071720093994665889278112909907736569951443757221323400821397291039293521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6986858272987869407967256311323832350140301751779042911547552971415236815681644941771238948778249323368072509765625 : Int) * (93080002601651486265625 : Int) * (2129980426306391505461081092180655533673145620468366181588442705281397298969071720093994665889278112909907736569951443757221323400821397291039293521 : Int) = (650336786227081094739760551432377748340888805708374643217214017881096263929632653772298866201243667827095771597247221507132053375244140625 : Int) * 593808409424536284655695614101769756376260986854414444946768490913840413270186848693417508576412206272348575450371854022649 * 3586982589839995417858329 := rfl
  have hBridge15 : (q11EdgeS001G010082E0LogP5 * (q11EdgeS001G010082E0LogY ^ 2)) = N3.frac (650336786227081094739760551432377748340888805708374643217214017881096263929632653772298866201243667827095771597247221507132053375244140625) (2129980426306391505461081092180655533673145620468366181588442705281397298969071720093994665889278112909907736569951443757221323400821397291039293521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2129980426306391505461081092180655533673145620468366181588442705281397298969071720093994665889278112909907736569951443757221323400821397291039293521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2129980426306391505461081092180655533673145620468366181588442705281397298969071720093994665889278112909907736569951443757221323400821397291039293521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (650336786227081094739760551432377748340888805708374643217214017881096263929632653772298866201243667827095771597247221507132053375244140625 : Int) * 2129980426306391505461081092180655533673145620468366181588442705281397298969071720093994665889278112909907736569951443757221323400821397291039293521 = (650336786227081094739760551432377748340888805708374643217214017881096263929632653772298866201243667827095771597247221507132053375244140625 : Int) * 2129980426306391505461081092180655533673145620468366181588442705281397298969071720093994665889278112909907736569951443757221323400821397291039293521 := rfl
  have hBridge19 : (q11EdgeS001G010082E0LogP5 * (q11EdgeS001G010082E0LogY ^ 2)) = q11EdgeS001G010082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082E0LogY ^ 2) 5 q11EdgeS001G010082E0LogP5 q11EdgeS001G010082E0LogP6 q11EdgeS001G010082E0LogP5_exact hBridge19
def q11EdgeS001G010082E0LogPositive : QI := ⟨((1929020911743 : Rat) / 1099511627776), ((1929020911967 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G010082E0LogPositive_exact : logPos q11EdgeS001G010082E0LogArgument q11EdgeS001G010082E0LogK = q11EdgeS001G010082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G010082E0LogArgument q11EdgeS001G010082E0LogK q11EdgeS001G010082E0LogDown q11EdgeS001G010082E0LogUp q11EdgeS001G010082E0LogY q11EdgeS001G010082E0LogH0 q11EdgeS001G010082E0LogP6 q11EdgeS001G010082E0LogPositive
    q11EdgeS001G010082E0LogDown_exact q11EdgeS001G010082E0LogUp_exact q11EdgeS001G010082E0LogY_exact q11EdgeS001G010082E0LogH0_exact q11EdgeS001G010082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082E0LogDown = N3.frac (794421472901) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G010082E0LogUp = N3.frac (397210736451) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G010082E0LogY = N3.frac (-305090154875) (1893933100677) := rfl
  have hBridge7 : q11EdgeS001G010082E0LogH0 = N3.frac (155303092642728565878427453308740086812452130755072915333714189323706419025479167460430554160936167110808957325866786152284) (153950328369324221947772936989347714616067663258551893134347386533217884921900294105700835556847609033571852894540851042909) := rfl
  have hBridge8 : q11EdgeS001G010082E0LogP6 = N3.frac (650336786227081094739760551432377748340888805708374643217214017881096263929632653772298866201243667827095771597247221507132053375244140625) (2129980426306391505461081092180655533673145620468366181588442705281397298969071720093994665889278112909907736569951443757221323400821397291039293521) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (794421472901 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 794421472900 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G010082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1893933100677 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1893933100676 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-305090154875 : Int) * 1 < (0 : Int) * 1893933100677 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 305090154874 rfl
  have hBridge16 : q11EdgeS001G010082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G010082E0LogY) = N3.frac (305090154875) (1893933100677) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-305090154875) (1893933100677))
  have hInt18 : (1893933100677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (153950328369324221947772936989347714616067663258551893134347386533217884921900294105700835556847609033571852894540851042909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (291571622758756540884666134906982262462512742080103096500842893905708782448566389998648210268330084076526574741029871501939031543949393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-305090154875 : Int) * (155303092642728565878427453308740086812452130755072915333714189323706419025479167460430554160936167110808957325866786152284 : Int) * (291571622758756540884666134906982262462512742080103096500842893905708782448566389998648210268330084076526574741029871501939031543949393 : Int) = (-47381444586936531206436072151415344276731965650588946431080624329754662889515085771588818203142090898825586077085963630818830894984500 : Int) * 1893933100677 * 153950328369324221947772936989347714616067663258551893134347386533217884921900294105700835556847609033571852894540851042909 := rfl
  have hBridge22 : (q11EdgeS001G010082E0LogY * q11EdgeS001G010082E0LogH0) = N3.frac (-47381444586936531206436072151415344276731965650588946431080624329754662889515085771588818203142090898825586077085963630818830894984500) (291571622758756540884666134906982262462512742080103096500842893905708782448566389998648210268330084076526574741029871501939031543949393) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (291571622758756540884666134906982262462512742080103096500842893905708782448566389998648210268330084076526574741029871501939031543949393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (291571622758756540884666134906982262462512742080103096500842893905708782448566389998648210268330084076526574741029871501939031543949393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-47381444586936531206436072151415344276731965650588946431080624329754662889515085771588818203142090898825586077085963630818830894984500 : Int) * (291571622758756540884666134906982262462512742080103096500842893905708782448566389998648210268330084076526574741029871501939031543949393 : Int) = (-94762889173873062412872144302830688553463931301177892862161248659509325779030171543177636406284181797651172154171927261637661789969000 : Int) * 1 * 291571622758756540884666134906982262462512742080103096500842893905708782448566389998648210268330084076526574741029871501939031543949393 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G010082E0LogY * q11EdgeS001G010082E0LogH0)) = N3.frac (-94762889173873062412872144302830688553463931301177892862161248659509325779030171543177636406284181797651172154171927261637661789969000) (291571622758756540884666134906982262462512742080103096500842893905708782448566389998648210268330084076526574741029871501939031543949393) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1893933100677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2129980426306391505461081092180655533673145620468366181588442705281397298969071720093994665889278112909907736569951443757221323400821397291039293521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4034040433175782362360999291462246594328038868021795799288046121921358870243626778362013163454779141952652862675919042382446955838259047460105737366071046813717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (305090154875 : Int) * (650336786227081094739760551432377748340888805708374643217214017881096263929632653772298866201243667827095771597247221507132053375244140625 : Int) * (4034040433175782362360999291462246594328038868021795799288046121921358870243626778362013163454779141952652862675919042382446955838259047460105737366071046813717 : Int) = (198411350830929938113338094456919530330825540028721803983662692981364678497075502441247914074124333534981703678061780933274349081330001354217529296875 : Int) * 1893933100677 * 2129980426306391505461081092180655533673145620468366181588442705281397298969071720093994665889278112909907736569951443757221323400821397291039293521 := rfl
  have hBridge32 : ((-q11EdgeS001G010082E0LogY) * q11EdgeS001G010082E0LogP6) = N3.frac (198411350830929938113338094456919530330825540028721803983662692981364678497075502441247914074124333534981703678061780933274349081330001354217529296875) (4034040433175782362360999291462246594328038868021795799288046121921358870243626778362013163454779141952652862675919042382446955838259047460105737366071046813717) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1893933100677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1893933100677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3586982589839995417858329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-305090154875 : Int) * (-305090154875 : Int) * (3586982589839995417858329 : Int) = (93080002601651486265625 : Int) * 1893933100677 * 1893933100677 := rfl
  have hBridge37 : (q11EdgeS001G010082E0LogY * q11EdgeS001G010082E0LogY) = N3.frac (93080002601651486265625) (3586982589839995417858329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G010082E0LogY ^ 2) = (q11EdgeS001G010082E0LogY * q11EdgeS001G010082E0LogY) := pow_two q11EdgeS001G010082E0LogY
  have hBridge39 : (q11EdgeS001G010082E0LogY ^ 2) = N3.frac (93080002601651486265625) (3586982589839995417858329) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3586982589839995417858329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3586982589839995417858329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3586982589839995417858329 - (93080002601651486265625 : Int) * 1) * (3586982589839995417858329 : Int) = (3493902587238343931592704 : Int) * 1 * 3586982589839995417858329 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G010082E0LogY ^ 2)) = N3.frac (3493902587238343931592704) (3586982589839995417858329) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4034040433175782362360999291462246594328038868021795799288046121921358870243626778362013163454779141952652862675919042382446955838259047460105737366071046813717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3586982589839995417858329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3929359553185250116321558880547147089936263284911013046542398178412997157552445795874267231711705973847361855111382674136104992331423152427505318473219904110592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3493902587238343931592704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (198411350830929938113338094456919530330825540028721803983662692981364678497075502441247914074124333534981703678061780933274349081330001354217529296875 : Int) * 3586982589839995417858329 * (3929359553185250116321558880547147089936263284911013046542398178412997157552445795874267231711705973847361855111382674136104992331423152427505318473219904110592 : Int) = (198411350830929938113338094456919530330825540028721803983662692981364678497075502441247914074124333534981703678061780933274349081330001354217529296875 : Int) * 4034040433175782362360999291462246594328038868021795799288046121921358870243626778362013163454779141952652862675919042382446955838259047460105737366071046813717 * (3493902587238343931592704 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G010082E0LogY) * q11EdgeS001G010082E0LogP6) / ((1 : Rat) - (q11EdgeS001G010082E0LogY ^ 2))) = N3.frac (198411350830929938113338094456919530330825540028721803983662692981364678497075502441247914074124333534981703678061780933274349081330001354217529296875) (3929359553185250116321558880547147089936263284911013046542398178412997157552445795874267231711705973847361855111382674136104992331423152427505318473219904110592) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3929359553185250116321558880547147089936263284911013046542398178412997157552445795874267231711705973847361855111382674136104992331423152427505318473219904110592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1964679776592625058160779440273573544968131642455506523271199089206498578776222897937133615855852986923680927555691337068052496165711576213752659236609952055296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (198411350830929938113338094456919530330825540028721803983662692981364678497075502441247914074124333534981703678061780933274349081330001354217529296875 : Int) * (1964679776592625058160779440273573544968131642455506523271199089206498578776222897937133615855852986923680927555691337068052496165711576213752659236609952055296 : Int) = (198411350830929938113338094456919530330825540028721803983662692981364678497075502441247914074124333534981703678061780933274349081330001354217529296875 : Int) * 1 * 3929359553185250116321558880547147089936263284911013046542398178412997157552445795874267231711705973847361855111382674136104992331423152427505318473219904110592 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G010082E0LogY) * q11EdgeS001G010082E0LogP6) / ((1 : Rat) - (q11EdgeS001G010082E0LogY ^ 2)))) = N3.frac (198411350830929938113338094456919530330825540028721803983662692981364678497075502441247914074124333534981703678061780933274349081330001354217529296875) (1964679776592625058160779440273573544968131642455506523271199089206498578776222897937133615855852986923680927555691337068052496165711576213752659236609952055296) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS001G010082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS001G010082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G010082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G010082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((397210736451 : Int) * 1099511627776 - (794421472901 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G010082E0LogUp - q11EdgeS001G010082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (794421472901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (794421472901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (794421472901 : Int) = (1 : Int) * 1099511627776 * (794421472901 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G010082E0LogUp - q11EdgeS001G010082E0LogDown) / q11EdgeS001G010082E0LogDown) = N3.frac (1) (794421472901) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (291571622758756540884666134906982262462512742080103096500842893905708782448566389998648210268330084076526574741029871501939031543949393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1964679776592625058160779440273573544968131642455506523271199089206498578776222897937133615855852986923680927555691337068052496165711576213752659236609952055296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (280668539513232151165825634324796220709733091779358074753028441315214082682317556848161945122264712417668703936527333866864642309387368030536094176658564579328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-94762889173873062412872144302830688553463931301177892862161248659509325779030171543177636406284181797651172154171927261637661789969000 : Int) * 1964679776592625058160779440273573544968131642455506523271199089206498578776222897937133615855852986923680927555691337068052496165711576213752659236609952055296 - (198411350830929938113338094456919530330825540028721803983662692981364678497075502441247914074124333534981703678061780933274349081330001354217529296875 : Int) * 291571622758756540884666134906982262462512742080103096500842893905708782448566389998648210268330084076526574741029871501939031543949393) * (280668539513232151165825634324796220709733091779358074753028441315214082682317556848161945122264712417668703936527333866864642309387368030536094176658564579328 : Int) = (-91219308179231618680089358973876127286514145736442110662195571546660032492061289153171031041050054312838253365077469356728455784327772066946823724948639152125 : Int) * 291571622758756540884666134906982262462512742080103096500842893905708782448566389998648210268330084076526574741029871501939031543949393 * 1964679776592625058160779440273573544968131642455506523271199089206498578776222897937133615855852986923680927555691337068052496165711576213752659236609952055296 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G010082E0LogY * q11EdgeS001G010082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G010082E0LogY) * q11EdgeS001G010082E0LogP6) / ((1 : Rat) - (q11EdgeS001G010082E0LogY ^ 2))))) = N3.frac (-91219308179231618680089358973876127286514145736442110662195571546660032492061289153171031041050054312838253365077469356728455784327772066946823724948639152125) (280668539513232151165825634324796220709733091779358074753028441315214082682317556848161945122264712417668703936527333866864642309387368030536094176658564579328) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G010082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (280668539513232151165825634324796220709733091779358074753028441315214082682317556848161945122264712417668703936527333866864642309387368030536094176658564579328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (133833188778511119444763962900541410784594102754286801697267742784125367489966181205826733170635563095888473480476061757500001101201709761875197494820864000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-91219308179231618680089358973876127286514145736442110662195571546660032492061289153171031041050054312838253365077469356728455784327772066946823724948639152125 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 280668539513232151165825634324796220709733091779358074753028441315214082682317556848161945122264712417668703936527333866864642309387368030536094176658564579328) * (133833188778511119444763962900541410784594102754286801697267742784125367489966181205826733170635563095888473480476061757500001101201709761875197494820864000000000000000000000 : Int) = (234801536716075798378825519461086865595397031147260066401151256041199752960534472417662986443221163993954250540721447812121964770666412654771202412632293656019908853876438239 : Int) * 280668539513232151165825634324796220709733091779358074753028441315214082682317556848161945122264712417668703936527333866864642309387368030536094176658564579328 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G010082E0LogY * q11EdgeS001G010082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G010082E0LogY) * q11EdgeS001G010082E0LogP6) / ((1 : Rat) - (q11EdgeS001G010082E0LogY ^ 2))))) + ((q11EdgeS001G010082E0LogK : Rat) * L2.lo)) = N3.frac (234801536716075798378825519461086865595397031147260066401151256041199752960534472417662986443221163993954250540721447812121964770666412654771202412632293656019908853876438239) (133833188778511119444763962900541410784594102754286801697267742784125367489966181205826733170635563095888473480476061757500001101201709761875197494820864000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (291571622758756540884666134906982262462512742080103096500842893905708782448566389998648210268330084076526574741029871501939031543949393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1964679776592625058160779440273573544968131642455506523271199089206498578776222897937133615855852986923680927555691337068052496165711576213752659236609952055296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1964679776592625058160779440273573544968131642455506523271199089206498578776222897937133615855852986923680927555691337068052496165711576213752659236609952055296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-94762889173873062412872144302830688553463931301177892862161248659509325779030171543177636406284181797651172154171927261637661789969000 : Int) * 1964679776592625058160779440273573544968131642455506523271199089206498578776222897937133615855852986923680927555691337068052496165711576213752659236609952055296 + (198411350830929938113338094456919530330825540028721803983662692981364678497075502441247914074124333534981703678061780933274349081330001354217529296875 : Int) * 291571622758756540884666134906982262462512742080103096500842893905708782448566389998648210268330084076526574741029871501939031543949393) * (1964679776592625058160779440273573544968131642455506523271199089206498578776222897937133615855852986923680927555691337068052496165711576213752659236609952055296 : Int) = (-638535156857798629098765636590456702091759959493443694577925392859294841481699667078046212404854552041619106485578878140975628623745706305967763366205415471125 : Int) * 291571622758756540884666134906982262462512742080103096500842893905708782448566389998648210268330084076526574741029871501939031543949393 * 1964679776592625058160779440273573544968131642455506523271199089206498578776222897937133615855852986923680927555691337068052496165711576213752659236609952055296 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G010082E0LogY * q11EdgeS001G010082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G010082E0LogY) * q11EdgeS001G010082E0LogP6) / ((1 : Rat) - (q11EdgeS001G010082E0LogY ^ 2))))) = N3.frac (-638535156857798629098765636590456702091759959493443694577925392859294841481699667078046212404854552041619106485578878140975628623745706305967763366205415471125) (1964679776592625058160779440273573544968131642455506523271199089206498578776222897937133615855852986923680927555691337068052496165711576213752659236609952055296) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1964679776592625058160779440273573544968131642455506523271199089206498578776222897937133615855852986923680927555691337068052496165711576213752659236609952055296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (794421472901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1964679776592625058160779440273573544968131642455506523271199089206498578776222897937133615855852986923680927555691337068052496165711576213752659236609952055296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-638535156857798629098765636590456702091759959493443694577925392859294841481699667078046212404854552041619106485578878140975628623745706305967763366205415471125 : Int) * 794421472901 + (1 : Int) * 1964679776592625058160779440273573544968131642455506523271199089206498578776222897937133615855852986923680927555691337068052496165711576213752659236609952055296) * (1964679776592625058160779440273573544968131642455506523271199089206498578776222897937133615855852986923680927555691337068052496165711576213752659236609952055296 : Int) = (-638535156855325534093644266383400635908649468348529651870771633999003534607149288504182171878410129475042975151557500385966471494864877260294530850579037534229 : Int) * 1964679776592625058160779440273573544968131642455506523271199089206498578776222897937133615855852986923680927555691337068052496165711576213752659236609952055296 * 794421472901 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G010082E0LogY * q11EdgeS001G010082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G010082E0LogY) * q11EdgeS001G010082E0LogP6) / ((1 : Rat) - (q11EdgeS001G010082E0LogY ^ 2))))) + ((q11EdgeS001G010082E0LogUp - q11EdgeS001G010082E0LogDown) / q11EdgeS001G010082E0LogDown)) = N3.frac (-638535156855325534093644266383400635908649468348529651870771633999003534607149288504182171878410129475042975151557500385966471494864877260294530850579037534229) (1964679776592625058160779440273573544968131642455506523271199089206498578776222897937133615855852986923680927555691337068052496165711576213752659236609952055296) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G010082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1964679776592625058160779440273573544968131642455506523271199089206498578776222897937133615855852986923680927555691337068052496165711576213752659236609952055296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (936832321449577836113347740303789875492158719280007611880874199488877572429763268440787132194448941671219314363332432302500007708411968333126382463746048000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-638535156855325534093644266383400635908649468348529651870771633999003534607149288504182171878410129475042975151557500385966471494864877260294530850579037534229 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 1964679776592625058160779440273573544968131642455506523271199089206498578776222897937133615855852986923680927555691337068052496165711576213752659236609952055296) * (936832321449577836113347740303789875492158719280007611880874199488877572429763268440787132194448941671219314363332432302500007708411968333126382463746048000000000000000000000 : Int) = (1643610757202929661619725301878695882211331564321115991026235520420161353422130995813923794061130510804357628946961309493310060700046950169557833426930928514696838963881774567 : Int) * 1964679776592625058160779440273573544968131642455506523271199089206498578776222897937133615855852986923680927555691337068052496165711576213752659236609952055296 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G010082E0LogY * q11EdgeS001G010082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G010082E0LogY) * q11EdgeS001G010082E0LogP6) / ((1 : Rat) - (q11EdgeS001G010082E0LogY ^ 2))))) + ((q11EdgeS001G010082E0LogUp - q11EdgeS001G010082E0LogDown) / q11EdgeS001G010082E0LogDown)) + ((q11EdgeS001G010082E0LogK : Rat) * L2.hi)) = N3.frac (1643610757202929661619725301878695882211331564321115991026235520420161353422130995813923794061130510804357628946961309493310060700046950169557833426930928514696838963881774567) (936832321449577836113347740303789875492158719280007611880874199488877572429763268440787132194448941671219314363332432302500007708411968333126382463746048000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (133833188778511119444763962900541410784594102754286801697267742784125367489966181205826733170635563095888473480476061757500001101201709761875197494820864000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1929020911743 : Int) * 133833188778511119444763962900541410784594102754286801697267742784125367489966181205826733170635563095888473480476061757500001101201709761875197494820864000000000000000000000 ≤ (234801536716075798378825519461086865595397031147260066401151256041199752960534472417662986443221163993954250540721447812121964770666412654771202412632293656019908853876438239 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2174505099073151916166820903512056466334659356802672829368475296838581006168393068927505755092586950358096163028217075127736535053404724579028935882253388837135736020926464 rfl
  have hInt115 : (234801536716075798378825519461086865595397031147260066401151256041199752960534472417662986443221163993954250540721447812121964770666412654771202412632293656019908853876438239 : Int) * 1099511627776 < ((1929020911743 : Int)+1) * 133833188778511119444763962900541410784594102754286801697267742784125367489966181205826733170635563095888473480476061757500001101201709761875197494820864000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131658683679437967528597141997029354318259443397484128867899267487286786483797788136899227415542976145530377317447844682372264566148305037296168558938610611162864263979073535 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G010082E0LogY * q11EdgeS001G010082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G010082E0LogY) * q11EdgeS001G010082E0LogP6) / ((1 : Rat) - (q11EdgeS001G010082E0LogY ^ 2))))) + ((q11EdgeS001G010082E0LogK : Rat) * L2.lo))) = N3.frac (1929020911743) 1099511627776 := root129_rdn_cert (1929020911743 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (936832321449577836113347740303789875492158719280007611880874199488877572429763268440787132194448941671219314363332432302500007708411968333126382463746048000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1929020911967 : Int)-1) * 936832321449577836113347740303789875492158719280007611880874199488877572429763268440787132194448941671219314363332432302500007708411968333126382463746048000000000000000000000 < (1643610757202929661619725301878695882211331564321115991026235520420161353422130995813923794061130510804357628946961309493310060700046950169557833426930928514696838963881774567 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 447608498466092432515820838327924971619817280293900927367271307548320700935132197157713279838589749168474938888344571183103296958325445266778121525004980339391225781647572991 rfl
  have hInt119 : (1643610757202929661619725301878695882211331564321115991026235520420161353422130995813923794061130510804357628946961309493310060700046950169557833426930928514696838963881774567 : Int) * 1099511627776 ≤ (1929020911967 : Int) * 936832321449577836113347740303789875492158719280007611880874199488877572429763268440787132194448941671219314363332432302500007708411968333126382463746048000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 489223822983485403597526901975864903872341438986106684513602891940556871494631071283073852355859192502744375474987861119396710750086523066348260938741067660608774218352427008 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G010082E0LogY * q11EdgeS001G010082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G010082E0LogY) * q11EdgeS001G010082E0LogP6) / ((1 : Rat) - (q11EdgeS001G010082E0LogY ^ 2))))) + ((q11EdgeS001G010082E0LogUp - q11EdgeS001G010082E0LogDown) / q11EdgeS001G010082E0LogDown)) + ((q11EdgeS001G010082E0LogK : Rat) * L2.hi))) = N3.frac (1929020911967) 1099511627776 := root129_rup_cert (1929020911967 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G010082E0LogPositive.lo = N3.frac (1929020911743) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G010082E0LogPositive.hi = N3.frac (1929020911967) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1929020911743 : Int) * 1099511627776 = (1929020911743 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G010082E0LogY * q11EdgeS001G010082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G010082E0LogY) * q11EdgeS001G010082E0LogP6) / ((1 : Rat) - (q11EdgeS001G010082E0LogY ^ 2))))) + ((q11EdgeS001G010082E0LogK : Rat) * L2.lo))) = q11EdgeS001G010082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1929020911967 : Int) * 1099511627776 = (1929020911967 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G010082E0LogY * q11EdgeS001G010082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G010082E0LogY) * q11EdgeS001G010082E0LogP6) / ((1 : Rat) - (q11EdgeS001G010082E0LogY ^ 2))))) + ((q11EdgeS001G010082E0LogUp - q11EdgeS001G010082E0LogDown) / q11EdgeS001G010082E0LogDown)) + ((q11EdgeS001G010082E0LogK : Rat) * L2.hi))) = q11EdgeS001G010082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G010082E0LogValue : QI := ⟨((1929020911743 : Rat) / 1099511627776), ((1929020911967 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G010082E0LogValue_exact : logI q11EdgeS001G010082E0LogArgument = q11EdgeS001G010082E0LogValue := by
  refine q11LogI082_exact q11EdgeS001G010082E0LogArgument q11EdgeS001G010082E0LogK q11EdgeS001G010082E0LogPositive q11EdgeS001G010082E0LogValue q11EdgeS001G010082E0LogK_exact q11EdgeS001G010082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082E0LogArgument = N3.frac (566167064551909077760969717416900273871601) (97949780433508304960567109672690025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97949780433508304960567109672690025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97949780433508304960567109672690024999999 rfl
  have hInt7 : (0 : Int) * 97949780433508304960567109672690025000000 < (566167064551909077760969717416900273871601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 566167064551909077760969717416900273871600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G010082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G010082E0LogPositive.lo = N3.frac (1929020911743) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G010082E0LogPositive.hi = N3.frac (1929020911967) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G010082E0LogValue.lo = N3.frac (1929020911743) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G010082E0LogValue.hi = N3.frac (1929020911967) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1929020911743 : Int) * 1099511627776 = (1929020911743 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G010082E0LogPositive.lo = q11EdgeS001G010082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1929020911967 : Int) * 1099511627776 = (1929020911967 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G010082E0LogPositive.hi = q11EdgeS001G010082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G010082E0AtanMagnitude : Rat := ((751929511694062415449 : Rat) / 27732183387500000000)
def q11EdgeS001G010082E0AtanReduced : Rat := ((27732183387500000000 : Rat) / 751929511694062415449)
def q11EdgeS001G010082E0AtanRatio : Rat := ((27732183387500000000 : Rat) / 751929511694062415449)
def q11EdgeS001G010082E0AtanDown : Rat := ((5068935589 : Rat) / 137438953472)
def q11EdgeS001G010082E0AtanUp : Rat := ((40551484713 : Rat) / 1099511627776)
def q11EdgeS001G010082E0AtanIndex : Nat := 0
theorem q11EdgeS001G010082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G010082E0AtanArgument = q11EdgeS001G010082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS001G010082E0AtanArgument = N3.frac (751929511694062415449) (27732183387500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (27732183387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27732183387499999999 rfl
  have hInt5 : (0 : Int) * 27732183387500000000 ≤ (751929511694062415449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 751929511694062415449 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G010082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G010082E0AtanMagnitude = N3.frac (751929511694062415449) (27732183387500000000) := rfl
  have hInt8 : (27732183387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (27732183387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (751929511694062415449 : Int) * 27732183387500000000 = (751929511694062415449 : Int) * 27732183387500000000 := rfl
  have hBridge11 : q11EdgeS001G010082E0AtanArgument = q11EdgeS001G010082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G010082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS001G010082E0AtanMagnitude = q11EdgeS001G010082E0AtanReduced := by
  have hBridge1 : q11EdgeS001G010082E0AtanMagnitude = N3.frac (751929511694062415449) (27732183387500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (27732183387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27732183387499999999 rfl
  have hInt5 : (1 : Int) * 27732183387500000000 < (751929511694062415449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 724197328306562415448 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G010082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (27732183387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (751929511694062415449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (751929511694062415449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 27732183387500000000 * (751929511694062415449 : Int) = (27732183387500000000 : Int) * 1 * (751929511694062415449 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G010082E0AtanMagnitude) = N3.frac (27732183387500000000) (751929511694062415449) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G010082E0AtanReduced = N3.frac (27732183387500000000) (751929511694062415449) := rfl
  have hInt14 : (751929511694062415449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (751929511694062415449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (27732183387500000000 : Int) * 751929511694062415449 = (27732183387500000000 : Int) * 751929511694062415449 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G010082E0AtanMagnitude) = q11EdgeS001G010082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G010082E0AtanIndex_exact : atIdx q11EdgeS001G010082E0AtanReduced = q11EdgeS001G010082E0AtanIndex := by
  have hBridge1 : q11EdgeS001G010082E0AtanReduced = N3.frac (27732183387500000000) (751929511694062415449) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (751929511694062415449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 751929511694062415448 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (27732183387500000000 : Int) * 8 < (1 : Int) * 751929511694062415449 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 530072044594062415448 rfl
  have hBridge13 : q11EdgeS001G010082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G010082E0AtanIndex]
theorem q11EdgeS001G010082E0AtanRatio_exact : (q11EdgeS001G010082E0AtanReduced - (q11EdgeS001G010082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS001G010082E0AtanReduced * ((q11EdgeS001G010082E0AtanIndex : Rat) / 4)) = q11EdgeS001G010082E0AtanRatio := by
  have hBridge1 : q11EdgeS001G010082E0AtanReduced = N3.frac (27732183387500000000) (751929511694062415449) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G010082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G010082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G010082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G010082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (751929511694062415449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (751929511694062415449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((27732183387500000000 : Int) * 1 - (0 : Int) * 751929511694062415449) * (751929511694062415449 : Int) = (27732183387500000000 : Int) * 751929511694062415449 * 1 := rfl
  have hBridge16 : (q11EdgeS001G010082E0AtanReduced - ((q11EdgeS001G010082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (27732183387500000000) (751929511694062415449) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (751929511694062415449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (27732183387500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 751929511694062415449 * 1 := rfl
  have hBridge22 : (q11EdgeS001G010082E0AtanReduced * ((q11EdgeS001G010082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G010082E0AtanReduced * ((q11EdgeS001G010082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (751929511694062415449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (751929511694062415449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (27732183387500000000 : Int) * 1 * (751929511694062415449 : Int) = (27732183387500000000 : Int) * 751929511694062415449 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G010082E0AtanReduced - ((q11EdgeS001G010082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G010082E0AtanReduced * ((q11EdgeS001G010082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (27732183387500000000) (751929511694062415449) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G010082E0AtanRatio = N3.frac (27732183387500000000) (751929511694062415449) := rfl
  have hInt35 : (751929511694062415449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (751929511694062415449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (27732183387500000000 : Int) * 751929511694062415449 = (27732183387500000000 : Int) * 751929511694062415449 := rfl
  have hBridge38 : ((q11EdgeS001G010082E0AtanReduced - ((q11EdgeS001G010082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G010082E0AtanReduced * ((q11EdgeS001G010082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G010082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G010082E0AtanDown_exact : rdn q11EdgeS001G010082E0AtanRatio = q11EdgeS001G010082E0AtanDown := by
  have hBridge1 : q11EdgeS001G010082E0AtanRatio = N3.frac (27732183387500000000) (751929511694062415449) := rfl
  have hInt2 : 0 < (751929511694062415449 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (40551484712 : Int) * 751929511694062415449 ≤ (27732183387500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 209273509946083884312 rfl
  have hInt4 : (27732183387500000000 : Int) * 1099511627776 < ((40551484712 : Int)+1) * 751929511694062415449 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 542656001747978531136 rfl
  have hBridge5 : (rdn q11EdgeS001G010082E0AtanRatio) = N3.frac (40551484712) 1099511627776 := root129_rdn_cert (40551484712 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G010082E0AtanDown = N3.frac (5068935589) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (40551484712 : Int) * 137438953472 = (5068935589 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G010082E0AtanRatio) = q11EdgeS001G010082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G010082E0AtanUp_exact : rup q11EdgeS001G010082E0AtanRatio = q11EdgeS001G010082E0AtanUp := by
  have hBridge1 : q11EdgeS001G010082E0AtanRatio = N3.frac (27732183387500000000) (751929511694062415449) := rfl
  have hInt2 : 0 < (751929511694062415449 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((40551484713 : Int)-1) * 751929511694062415449 < (27732183387500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 209273509946083884311 rfl
  have hInt4 : (27732183387500000000 : Int) * 1099511627776 ≤ (40551484713 : Int) * 751929511694062415449 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 542656001747978531137 rfl
  have hBridge5 : (rup q11EdgeS001G010082E0AtanRatio) = N3.frac (40551484713) 1099511627776 := root129_rup_cert (40551484713 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G010082E0AtanUp = N3.frac (40551484713) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (40551484713 : Int) * 1099511627776 = (40551484713 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G010082E0AtanRatio) = q11EdgeS001G010082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G010082E0AtanH0 : Rat := ((8329229650182806490492508020647816310950692731497334287596304400579183036498000279383371440407691924927654723574237 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS001G010082E0AtanH1 : Rat := ((146928638705795068492514878870789833886759768671335318326892153310707023290827373050131295963 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS001G010082E0AtanH2 : Rat := ((4666277413689720160874802875333318732735200181628390195664037350095277 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS001G010082E0AtanH3 : Rat := ((35287050191973997013586021205832496970673829199 : Rat) / (693 * 2 ^ 148))
def q11EdgeS001G010082E0AtanH4 : Rat := ((207552878274215512410335 : Rat) / (99 * 2 ^ 74))
def q11EdgeS001G010082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G010082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G010082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G010082E0AtanP1 : Rat := ((25694108005430776921 : Rat) / (1 * 2 ^ 74))
def q11EdgeS001G010082E0AtanP2 : Rat := ((660187186194741937493656273965666240241 : Rat) / (1 * 2 ^ 148))
def q11EdgeS001G010082E0AtanP3 : Rat := ((16962920865889137708417587943842789745265793391889664277961 : Rat) / (1 * 2 ^ 222))
def q11EdgeS001G010082E0AtanP4 : Rat := ((435847120815730859458174078940059638772061050717744297805100651127188727738081 : Rat) / (1 * 2 ^ 296))
def q11EdgeS001G010082E0AtanP5 : Rat := ((11198702996095425286661516112379364237758432048342105438029355298631600479108458104959322827628601 : Rat) / (1 * 2 ^ 370))
def q11EdgeS001G010082E0AtanP6 : Rat := ((287740684302417093397740543195696692538282324659834527613396624738811013399382025025534933272263144038981867470317521 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS001G010082E0AtanH6_exact : hsum (-q11EdgeS001G010082E0AtanDown ^ 2) 6 0 = q11EdgeS001G010082E0AtanH6 := by
  have hBridge1 : q11EdgeS001G010082E0AtanDown = N3.frac (5068935589) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5068935589 : Int) * (5068935589 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (25694108005430776921 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G010082E0AtanDown * q11EdgeS001G010082E0AtanDown) = N3.frac (25694108005430776921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082E0AtanDown ^ 2) = (q11EdgeS001G010082E0AtanDown * q11EdgeS001G010082E0AtanDown) := pow_two q11EdgeS001G010082E0AtanDown
  have hBridge8 : (q11EdgeS001G010082E0AtanDown ^ 2) = N3.frac (25694108005430776921) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082E0AtanDown ^ 2)) = N3.frac (-25694108005430776921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25694108005430776921) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G010082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G010082E0AtanH5_exact : hsum (-q11EdgeS001G010082E0AtanDown ^ 2) 5 1 = q11EdgeS001G010082E0AtanH5 := by
  have hBridge1 : q11EdgeS001G010082E0AtanDown = N3.frac (5068935589) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5068935589 : Int) * (5068935589 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (25694108005430776921 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G010082E0AtanDown * q11EdgeS001G010082E0AtanDown) = N3.frac (25694108005430776921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082E0AtanDown ^ 2) = (q11EdgeS001G010082E0AtanDown * q11EdgeS001G010082E0AtanDown) := pow_two q11EdgeS001G010082E0AtanDown
  have hBridge8 : (q11EdgeS001G010082E0AtanDown ^ 2) = N3.frac (25694108005430776921) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082E0AtanDown ^ 2)) = N3.frac (-25694108005430776921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25694108005430776921) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G010082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-25694108005430776921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G010082E0AtanDown ^ 2)) * q11EdgeS001G010082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G010082E0AtanDown ^ 2)) * q11EdgeS001G010082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G010082E0AtanDown ^ 2)) * q11EdgeS001G010082E0AtanH6)) = q11EdgeS001G010082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G010082E0AtanDown ^ 2) 5 0 q11EdgeS001G010082E0AtanH6 q11EdgeS001G010082E0AtanH5 q11EdgeS001G010082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_70a61bb1612c4a09 : q11EdgeS001G010082E0AtanH4 = N3.frac (207552878274215512410335) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS001G010082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082E0AtanH4_exact : hsum (-q11EdgeS001G010082E0AtanDown ^ 2) 4 2 = q11EdgeS001G010082E0AtanH4 := by
  have hBridge1 : q11EdgeS001G010082E0AtanDown = N3.frac (5068935589) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5068935589 : Int) * (5068935589 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (25694108005430776921 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G010082E0AtanDown * q11EdgeS001G010082E0AtanDown) = N3.frac (25694108005430776921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082E0AtanDown ^ 2) = (q11EdgeS001G010082E0AtanDown * q11EdgeS001G010082E0AtanDown) := pow_two q11EdgeS001G010082E0AtanDown
  have hBridge8 : (q11EdgeS001G010082E0AtanDown ^ 2) = N3.frac (25694108005430776921) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082E0AtanDown ^ 2)) = N3.frac (-25694108005430776921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25694108005430776921) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082E0AtanH4 = N3.frac (207552878274215512410335) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_70a61bb1612c4a09
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G010082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-25694108005430776921 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-25694108005430776921 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G010082E0AtanDown ^ 2)) * q11EdgeS001G010082E0AtanH5) = N3.frac (-25694108005430776921) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-25694108005430776921 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207552878274215512410335 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G010082E0AtanDown ^ 2)) * q11EdgeS001G010082E0AtanH5)) = N3.frac (207552878274215512410335) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207552878274215512410335 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207552878274215512410335 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G010082E0AtanDown ^ 2)) * q11EdgeS001G010082E0AtanH5)) = q11EdgeS001G010082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G010082E0AtanDown ^ 2) 4 1 q11EdgeS001G010082E0AtanH5 q11EdgeS001G010082E0AtanH4 q11EdgeS001G010082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f6563bdbd453591a : q11EdgeS001G010082E0AtanH3 = N3.frac (35287050191973997013586021205832496970673829199) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS001G010082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082E0AtanH3_exact : hsum (-q11EdgeS001G010082E0AtanDown ^ 2) 3 3 = q11EdgeS001G010082E0AtanH3 := by
  have hBridge1 : q11EdgeS001G010082E0AtanDown = N3.frac (5068935589) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5068935589 : Int) * (5068935589 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (25694108005430776921 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G010082E0AtanDown * q11EdgeS001G010082E0AtanDown) = N3.frac (25694108005430776921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082E0AtanDown ^ 2) = (q11EdgeS001G010082E0AtanDown * q11EdgeS001G010082E0AtanDown) := pow_two q11EdgeS001G010082E0AtanDown
  have hBridge8 : (q11EdgeS001G010082E0AtanDown ^ 2) = N3.frac (25694108005430776921) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082E0AtanDown ^ 2)) = N3.frac (-25694108005430776921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25694108005430776921) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082E0AtanH3 = N3.frac (35287050191973997013586021205832496970673829199) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_f6563bdbd453591a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G010082E0AtanH4 = N3.frac (207552878274215512410335) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_70a61bb1612c4a09
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-25694108005430776921 : Int) * (207552878274215512410335 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-5332886071215720372365219720358236399878535 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G010082E0AtanDown ^ 2)) * q11EdgeS001G010082E0AtanH4) = N3.frac (-5332886071215720372365219720358236399878535) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-5332886071215720372365219720358236399878535 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35287050191973997013586021205832496970673829199 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G010082E0AtanDown ^ 2)) * q11EdgeS001G010082E0AtanH4)) = N3.frac (35287050191973997013586021205832496970673829199) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35287050191973997013586021205832496970673829199 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35287050191973997013586021205832496970673829199 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G010082E0AtanDown ^ 2)) * q11EdgeS001G010082E0AtanH4)) = q11EdgeS001G010082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G010082E0AtanDown ^ 2) 3 2 q11EdgeS001G010082E0AtanH4 q11EdgeS001G010082E0AtanH3 q11EdgeS001G010082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f888285a4f34c668 : q11EdgeS001G010082E0AtanH2 = N3.frac (4666277413689720160874802875333318732735200181628390195664037350095277) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS001G010082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082E0AtanH2_exact : hsum (-q11EdgeS001G010082E0AtanDown ^ 2) 2 4 = q11EdgeS001G010082E0AtanH2 := by
  have hBridge1 : q11EdgeS001G010082E0AtanDown = N3.frac (5068935589) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5068935589 : Int) * (5068935589 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (25694108005430776921 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G010082E0AtanDown * q11EdgeS001G010082E0AtanDown) = N3.frac (25694108005430776921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082E0AtanDown ^ 2) = (q11EdgeS001G010082E0AtanDown * q11EdgeS001G010082E0AtanDown) := pow_two q11EdgeS001G010082E0AtanDown
  have hBridge8 : (q11EdgeS001G010082E0AtanDown ^ 2) = N3.frac (25694108005430776921) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082E0AtanDown ^ 2)) = N3.frac (-25694108005430776921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25694108005430776921) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082E0AtanH2 = N3.frac (4666277413689720160874802875333318732735200181628390195664037350095277) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_f888285a4f34c668
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G010082E0AtanH3 = N3.frac (35287050191973997013586021205832496970673829199) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_f6563bdbd453591a
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-25694108005430776921 : Int) * (35287050191973997013586021205832496970673829199 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-906669278825636710251497698566456294487017915352797337432625116279 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G010082E0AtanDown ^ 2)) * q11EdgeS001G010082E0AtanH3) = N3.frac (-906669278825636710251497698566456294487017915352797337432625116279) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-906669278825636710251497698566456294487017915352797337432625116279 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4666277413689720160874802875333318732735200181628390195664037350095277 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G010082E0AtanDown ^ 2)) * q11EdgeS001G010082E0AtanH3)) = N3.frac (4666277413689720160874802875333318732735200181628390195664037350095277) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4666277413689720160874802875333318732735200181628390195664037350095277 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4666277413689720160874802875333318732735200181628390195664037350095277 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G010082E0AtanDown ^ 2)) * q11EdgeS001G010082E0AtanH3)) = q11EdgeS001G010082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G010082E0AtanDown ^ 2) 2 3 q11EdgeS001G010082E0AtanH3 q11EdgeS001G010082E0AtanH2 q11EdgeS001G010082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0a93db133330ba8a : q11EdgeS001G010082E0AtanH1 = N3.frac (146928638705795068492514878870789833886759768671335318326892153310707023290827373050131295963) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS001G010082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082E0AtanH1_exact : hsum (-q11EdgeS001G010082E0AtanDown ^ 2) 1 5 = q11EdgeS001G010082E0AtanH1 := by
  have hBridge1 : q11EdgeS001G010082E0AtanDown = N3.frac (5068935589) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5068935589 : Int) * (5068935589 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (25694108005430776921 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G010082E0AtanDown * q11EdgeS001G010082E0AtanDown) = N3.frac (25694108005430776921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082E0AtanDown ^ 2) = (q11EdgeS001G010082E0AtanDown * q11EdgeS001G010082E0AtanDown) := pow_two q11EdgeS001G010082E0AtanDown
  have hBridge8 : (q11EdgeS001G010082E0AtanDown ^ 2) = N3.frac (25694108005430776921) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082E0AtanDown ^ 2)) = N3.frac (-25694108005430776921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25694108005430776921) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082E0AtanH1 = N3.frac (146928638705795068492514878870789833886759768671335318326892153310707023290827373050131295963) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_0a93db133330ba8a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G010082E0AtanH2 = N3.frac (4666277413689720160874802875333318732735200181628390195664037350095277) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_f888285a4f34c668
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-25694108005430776921 : Int) * (4666277413689720160874802875333318732735200181628390195664037350095277 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-119895835850645859988544261262152114143105996424454765904235377062376785838495427482702117 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G010082E0AtanDown ^ 2)) * q11EdgeS001G010082E0AtanH2) = N3.frac (-119895835850645859988544261262152114143105996424454765904235377062376785838495427482702117) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-119895835850645859988544261262152114143105996424454765904235377062376785838495427482702117 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (146928638705795068492514878870789833886759768671335318326892153310707023290827373050131295963 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G010082E0AtanDown ^ 2)) * q11EdgeS001G010082E0AtanH2)) = N3.frac (146928638705795068492514878870789833886759768671335318326892153310707023290827373050131295963) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (146928638705795068492514878870789833886759768671335318326892153310707023290827373050131295963 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (146928638705795068492514878870789833886759768671335318326892153310707023290827373050131295963 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G010082E0AtanDown ^ 2)) * q11EdgeS001G010082E0AtanH2)) = q11EdgeS001G010082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G010082E0AtanDown ^ 2) 1 4 q11EdgeS001G010082E0AtanH2 q11EdgeS001G010082E0AtanH1 q11EdgeS001G010082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_32e6c8818d826a2e : q11EdgeS001G010082E0AtanH0 = N3.frac (8329229650182806490492508020647816310950692731497334287596304400579183036498000279383371440407691924927654723574237) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS001G010082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082E0AtanH0_exact : hsum (-q11EdgeS001G010082E0AtanDown ^ 2) 0 6 = q11EdgeS001G010082E0AtanH0 := by
  have hBridge1 : q11EdgeS001G010082E0AtanDown = N3.frac (5068935589) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5068935589 : Int) * (5068935589 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (25694108005430776921 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G010082E0AtanDown * q11EdgeS001G010082E0AtanDown) = N3.frac (25694108005430776921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082E0AtanDown ^ 2) = (q11EdgeS001G010082E0AtanDown * q11EdgeS001G010082E0AtanDown) := pow_two q11EdgeS001G010082E0AtanDown
  have hBridge8 : (q11EdgeS001G010082E0AtanDown ^ 2) = N3.frac (25694108005430776921) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082E0AtanDown ^ 2)) = N3.frac (-25694108005430776921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25694108005430776921) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082E0AtanH0 = N3.frac (8329229650182806490492508020647816310950692731497334287596304400579183036498000279383371440407691924927654723574237) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_32e6c8818d826a2e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G010082E0AtanH1 = N3.frac (146928638705795068492514878870789833886759768671335318326892153310707023290827373050131295963) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_0a93db133330ba8a
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-25694108005430776921 : Int) * (146928638705795068492514878870789833886759768671335318326892153310707023290827373050131295963 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-3775200311997615375831453656237756102609061237209944852477132972539738052648815376786797701208996422135680869923 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G010082E0AtanDown ^ 2)) * q11EdgeS001G010082E0AtanH1) = N3.frac (-3775200311997615375831453656237756102609061237209944852477132972539738052648815376786797701208996422135680869923) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-3775200311997615375831453656237756102609061237209944852477132972539738052648815376786797701208996422135680869923 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8329229650182806490492508020647816310950692731497334287596304400579183036498000279383371440407691924927654723574237 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G010082E0AtanDown ^ 2)) * q11EdgeS001G010082E0AtanH1)) = N3.frac (8329229650182806490492508020647816310950692731497334287596304400579183036498000279383371440407691924927654723574237) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8329229650182806490492508020647816310950692731497334287596304400579183036498000279383371440407691924927654723574237 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8329229650182806490492508020647816310950692731497334287596304400579183036498000279383371440407691924927654723574237 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G010082E0AtanDown ^ 2)) * q11EdgeS001G010082E0AtanH1)) = q11EdgeS001G010082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G010082E0AtanDown ^ 2) 0 5 q11EdgeS001G010082E0AtanH1 q11EdgeS001G010082E0AtanH0 q11EdgeS001G010082E0AtanH1_exact hBridge33
theorem q11EdgeS001G010082E0AtanP0_exact : (q11EdgeS001G010082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G010082E0AtanP0 := by
  have hBridge1 : q11EdgeS001G010082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G010082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_dfe3729c9de68549 : q11EdgeS001G010082E0AtanP1 = N3.frac (25694108005430776921) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS001G010082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082E0AtanP1_exact : (q11EdgeS001G010082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G010082E0AtanP1 := by
  have hBridge1 : q11EdgeS001G010082E0AtanP1 = N3.frac (25694108005430776921) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_dfe3729c9de68549
  have hBridge2 : q11EdgeS001G010082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G010082E0AtanDown = N3.frac (5068935589) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5068935589 : Int) * (5068935589 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (25694108005430776921 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G010082E0AtanDown * q11EdgeS001G010082E0AtanDown) = N3.frac (25694108005430776921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082E0AtanDown ^ 2) = (q11EdgeS001G010082E0AtanDown * q11EdgeS001G010082E0AtanDown) := pow_two q11EdgeS001G010082E0AtanDown
  have hBridge10 : (q11EdgeS001G010082E0AtanDown ^ 2) = N3.frac (25694108005430776921) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (25694108005430776921 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (25694108005430776921 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082E0AtanP0 * (q11EdgeS001G010082E0AtanDown ^ 2)) = N3.frac (25694108005430776921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25694108005430776921 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (25694108005430776921 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G010082E0AtanP0 * (q11EdgeS001G010082E0AtanDown ^ 2)) = q11EdgeS001G010082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082E0AtanDown ^ 2) 0 q11EdgeS001G010082E0AtanP0 q11EdgeS001G010082E0AtanP1 q11EdgeS001G010082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1734c36a30160421 : q11EdgeS001G010082E0AtanP2 = N3.frac (660187186194741937493656273965666240241) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS001G010082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082E0AtanP2_exact : (q11EdgeS001G010082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G010082E0AtanP2 := by
  have hBridge1 : q11EdgeS001G010082E0AtanP2 = N3.frac (660187186194741937493656273965666240241) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_1734c36a30160421
  have hBridge2 : q11EdgeS001G010082E0AtanP1 = N3.frac (25694108005430776921) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_dfe3729c9de68549
  have hBridge3 : q11EdgeS001G010082E0AtanDown = N3.frac (5068935589) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5068935589 : Int) * (5068935589 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (25694108005430776921 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G010082E0AtanDown * q11EdgeS001G010082E0AtanDown) = N3.frac (25694108005430776921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082E0AtanDown ^ 2) = (q11EdgeS001G010082E0AtanDown * q11EdgeS001G010082E0AtanDown) := pow_two q11EdgeS001G010082E0AtanDown
  have hBridge10 : (q11EdgeS001G010082E0AtanDown ^ 2) = N3.frac (25694108005430776921) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (25694108005430776921 : Int) * (25694108005430776921 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (660187186194741937493656273965666240241 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082E0AtanP1 * (q11EdgeS001G010082E0AtanDown ^ 2)) = N3.frac (660187186194741937493656273965666240241) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (660187186194741937493656273965666240241 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (660187186194741937493656273965666240241 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G010082E0AtanP1 * (q11EdgeS001G010082E0AtanDown ^ 2)) = q11EdgeS001G010082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082E0AtanDown ^ 2) 1 q11EdgeS001G010082E0AtanP1 q11EdgeS001G010082E0AtanP2 q11EdgeS001G010082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e5acb138b7332f2a : q11EdgeS001G010082E0AtanP3 = N3.frac (16962920865889137708417587943842789745265793391889664277961) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS001G010082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082E0AtanP3_exact : (q11EdgeS001G010082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G010082E0AtanP3 := by
  have hBridge1 : q11EdgeS001G010082E0AtanP3 = N3.frac (16962920865889137708417587943842789745265793391889664277961) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_e5acb138b7332f2a
  have hBridge2 : q11EdgeS001G010082E0AtanP2 = N3.frac (660187186194741937493656273965666240241) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_1734c36a30160421
  have hBridge3 : q11EdgeS001G010082E0AtanDown = N3.frac (5068935589) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5068935589 : Int) * (5068935589 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (25694108005430776921 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G010082E0AtanDown * q11EdgeS001G010082E0AtanDown) = N3.frac (25694108005430776921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082E0AtanDown ^ 2) = (q11EdgeS001G010082E0AtanDown * q11EdgeS001G010082E0AtanDown) := pow_two q11EdgeS001G010082E0AtanDown
  have hBridge10 : (q11EdgeS001G010082E0AtanDown ^ 2) = N3.frac (25694108005430776921) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (660187186194741937493656273965666240241 : Int) * (25694108005430776921 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (16962920865889137708417587943842789745265793391889664277961 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082E0AtanP2 * (q11EdgeS001G010082E0AtanDown ^ 2)) = N3.frac (16962920865889137708417587943842789745265793391889664277961) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16962920865889137708417587943842789745265793391889664277961 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (16962920865889137708417587943842789745265793391889664277961 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G010082E0AtanP2 * (q11EdgeS001G010082E0AtanDown ^ 2)) = q11EdgeS001G010082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082E0AtanDown ^ 2) 2 q11EdgeS001G010082E0AtanP2 q11EdgeS001G010082E0AtanP3 q11EdgeS001G010082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_70e414535a54a6a1 : q11EdgeS001G010082E0AtanP4 = N3.frac (435847120815730859458174078940059638772061050717744297805100651127188727738081) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS001G010082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082E0AtanP4_exact : (q11EdgeS001G010082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G010082E0AtanP4 := by
  have hBridge1 : q11EdgeS001G010082E0AtanP4 = N3.frac (435847120815730859458174078940059638772061050717744297805100651127188727738081) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_70e414535a54a6a1
  have hBridge2 : q11EdgeS001G010082E0AtanP3 = N3.frac (16962920865889137708417587943842789745265793391889664277961) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_e5acb138b7332f2a
  have hBridge3 : q11EdgeS001G010082E0AtanDown = N3.frac (5068935589) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5068935589 : Int) * (5068935589 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (25694108005430776921 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G010082E0AtanDown * q11EdgeS001G010082E0AtanDown) = N3.frac (25694108005430776921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082E0AtanDown ^ 2) = (q11EdgeS001G010082E0AtanDown * q11EdgeS001G010082E0AtanDown) := pow_two q11EdgeS001G010082E0AtanDown
  have hBridge10 : (q11EdgeS001G010082E0AtanDown ^ 2) = N3.frac (25694108005430776921) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16962920865889137708417587943842789745265793391889664277961 : Int) * (25694108005430776921 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (435847120815730859458174078940059638772061050717744297805100651127188727738081 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082E0AtanP3 * (q11EdgeS001G010082E0AtanDown ^ 2)) = N3.frac (435847120815730859458174078940059638772061050717744297805100651127188727738081) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (435847120815730859458174078940059638772061050717744297805100651127188727738081 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (435847120815730859458174078940059638772061050717744297805100651127188727738081 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G010082E0AtanP3 * (q11EdgeS001G010082E0AtanDown ^ 2)) = q11EdgeS001G010082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082E0AtanDown ^ 2) 3 q11EdgeS001G010082E0AtanP3 q11EdgeS001G010082E0AtanP4 q11EdgeS001G010082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7304b1a5f13a625e : q11EdgeS001G010082E0AtanP5 = N3.frac (11198702996095425286661516112379364237758432048342105438029355298631600479108458104959322827628601) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS001G010082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082E0AtanP5_exact : (q11EdgeS001G010082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G010082E0AtanP5 := by
  have hBridge1 : q11EdgeS001G010082E0AtanP5 = N3.frac (11198702996095425286661516112379364237758432048342105438029355298631600479108458104959322827628601) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_7304b1a5f13a625e
  have hBridge2 : q11EdgeS001G010082E0AtanP4 = N3.frac (435847120815730859458174078940059638772061050717744297805100651127188727738081) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_70e414535a54a6a1
  have hBridge3 : q11EdgeS001G010082E0AtanDown = N3.frac (5068935589) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5068935589 : Int) * (5068935589 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (25694108005430776921 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G010082E0AtanDown * q11EdgeS001G010082E0AtanDown) = N3.frac (25694108005430776921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082E0AtanDown ^ 2) = (q11EdgeS001G010082E0AtanDown * q11EdgeS001G010082E0AtanDown) := pow_two q11EdgeS001G010082E0AtanDown
  have hBridge10 : (q11EdgeS001G010082E0AtanDown ^ 2) = N3.frac (25694108005430776921) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (435847120815730859458174078940059638772061050717744297805100651127188727738081 : Int) * (25694108005430776921 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (11198702996095425286661516112379364237758432048342105438029355298631600479108458104959322827628601 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082E0AtanP4 * (q11EdgeS001G010082E0AtanDown ^ 2)) = N3.frac (11198702996095425286661516112379364237758432048342105438029355298631600479108458104959322827628601) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11198702996095425286661516112379364237758432048342105438029355298631600479108458104959322827628601 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (11198702996095425286661516112379364237758432048342105438029355298631600479108458104959322827628601 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G010082E0AtanP4 * (q11EdgeS001G010082E0AtanDown ^ 2)) = q11EdgeS001G010082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082E0AtanDown ^ 2) 4 q11EdgeS001G010082E0AtanP4 q11EdgeS001G010082E0AtanP5 q11EdgeS001G010082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ee96264b36c5e397 : q11EdgeS001G010082E0AtanP6 = N3.frac (287740684302417093397740543195696692538282324659834527613396624738811013399382025025534933272263144038981867470317521) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS001G010082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082E0AtanP6_exact : (q11EdgeS001G010082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G010082E0AtanP6 := by
  have hBridge1 : q11EdgeS001G010082E0AtanP6 = N3.frac (287740684302417093397740543195696692538282324659834527613396624738811013399382025025534933272263144038981867470317521) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_ee96264b36c5e397
  have hBridge2 : q11EdgeS001G010082E0AtanP5 = N3.frac (11198702996095425286661516112379364237758432048342105438029355298631600479108458104959322827628601) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_7304b1a5f13a625e
  have hBridge3 : q11EdgeS001G010082E0AtanDown = N3.frac (5068935589) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5068935589 : Int) * (5068935589 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (25694108005430776921 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G010082E0AtanDown * q11EdgeS001G010082E0AtanDown) = N3.frac (25694108005430776921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082E0AtanDown ^ 2) = (q11EdgeS001G010082E0AtanDown * q11EdgeS001G010082E0AtanDown) := pow_two q11EdgeS001G010082E0AtanDown
  have hBridge10 : (q11EdgeS001G010082E0AtanDown ^ 2) = N3.frac (25694108005430776921) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11198702996095425286661516112379364237758432048342105438029355298631600479108458104959322827628601 : Int) * (25694108005430776921 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (287740684302417093397740543195696692538282324659834527613396624738811013399382025025534933272263144038981867470317521 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082E0AtanP5 * (q11EdgeS001G010082E0AtanDown ^ 2)) = N3.frac (287740684302417093397740543195696692538282324659834527613396624738811013399382025025534933272263144038981867470317521) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (287740684302417093397740543195696692538282324659834527613396624738811013399382025025534933272263144038981867470317521 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (287740684302417093397740543195696692538282324659834527613396624738811013399382025025534933272263144038981867470317521 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G010082E0AtanP5 * (q11EdgeS001G010082E0AtanDown ^ 2)) = q11EdgeS001G010082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082E0AtanDown ^ 2) 5 q11EdgeS001G010082E0AtanP5 q11EdgeS001G010082E0AtanP6 q11EdgeS001G010082E0AtanP5_exact hBridge19
def q11EdgeS001G010082E0AtanSeries : QI := ⟨((10367752963851040993983085134317605663947816559226301329253225697115808632372083158663016104772411897302289940744430086990910866233844200491919348771 : Rat) / (45045 * 2 ^ 481)), ((10367752964106825772339944841865499070888659503067623254406975429296448504102583335165596167930609384213755014959151216895258774394381228592547490781 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS001G010082E0AtanShifted : QI := ⟨((10367752963851040993983085134317605663947816559226301329253225697115808632372083158663016104772411897302289940744430086990910866233844200491919348771 : Rat) / (45045 * 2 ^ 481)), ((10367752964106825772339944841865499070888659503067623254406975429296448504102583335165596167930609384213755014959151216895258774394381228592547490781 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS001G010082E0AtanPositive : QI := ⟨((8228309209464326334607944637442488084795195559337114810407776492242235513859780669534621097893500343417548977256797205733117542778477931587793434334873764362231639 : Rat) / (859165191650390625 * 2 ^ 481)), ((8228309209469205042107697661391877201226750037333972523870190390053058499063237689893008639910665735539715743582550819935870456239861267490653745512217808248725673 : Rat) / (859165191650390625 * 2 ^ 481))⟩
def q11EdgeS001G010082E0AtanValue : QI := ⟨((1686575712987 : Rat) / 1099511627776), ((1686575712989 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_5416eec9291b9130 : q11EdgeS001G010082E0AtanSeries.lo = N3.frac (10367752963851040993983085134317605663947816559226301329253225697115808632372083158663016104772411897302289940744430086990910866233844200491919348771) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G010082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c87ef8f81fefa3e2 : q11EdgeS001G010082E0AtanSeries.hi = N3.frac (10367752964106825772339944841865499070888659503067623254406975429296448504102583335165596167930609384213755014959151216895258774394381228592547490781) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G010082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082E0AtanSeries_exact : atser q11EdgeS001G010082E0AtanRatio = q11EdgeS001G010082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G010082E0AtanRatio q11EdgeS001G010082E0AtanDown q11EdgeS001G010082E0AtanUp q11EdgeS001G010082E0AtanH0 q11EdgeS001G010082E0AtanP6 q11EdgeS001G010082E0AtanSeries
    q11EdgeS001G010082E0AtanDown_exact q11EdgeS001G010082E0AtanUp_exact q11EdgeS001G010082E0AtanH0_exact q11EdgeS001G010082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082E0AtanDown = N3.frac (5068935589) (137438953472) := rfl
  have hBridge5 : q11EdgeS001G010082E0AtanUp = N3.frac (40551484713) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G010082E0AtanH0 = N3.frac (8329229650182806490492508020647816310950692731497334287596304400579183036498000279383371440407691924927654723574237) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_32e6c8818d826a2e
  have hBridge7 : q11EdgeS001G010082E0AtanP6 = N3.frac (287740684302417093397740543195696692538282324659834527613396624738811013399382025025534933272263144038981867470317521) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_ee96264b36c5e397
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (5068935589 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5068935589 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G010082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (5068935589 : Int) * (8329229650182806490492508020647816310950692731497334287596304400579183036498000279383371440407691924927654723574237 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (42220328602765648175557664043729662933712656810890459029026868640973133106249799543498314469088742267613705278629407212820593 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G010082E0AtanDown * q11EdgeS001G010082E0AtanH0) = N3.frac (42220328602765648175557664043729662933712656810890459029026868640973133106249799543498314469088742267613705278629407212820593) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (5068935589 : Int) * (287740684302417093397740543195696692538282324659834527613396624738811013399382025025534933272263144038981867470317521 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (1458538995063735643445743971592858756456890020397887555870549384311036975365283417258822657026514877392228391345973883327154869 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G010082E0AtanDown * q11EdgeS001G010082E0AtanP6) = N3.frac (1458538995063735643445743971592858756456890020397887555870549384311036975365283417258822657026514877392228391345973883327154869) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1458538995063735643445743971592858756456890020397887555870549384311036975365283417258822657026514877392228391345973883327154869 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (1458538995063735643445743971592858756456890020397887555870549384311036975365283417258822657026514877392228391345973883327154869 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G010082E0AtanDown * q11EdgeS001G010082E0AtanP6) / (13 : Rat)) = N3.frac (1458538995063735643445743971592858756456890020397887555870549384311036975365283417258822657026514877392228391345973883327154869) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((42220328602765648175557664043729662933712656810890459029026868640973133106249799543498314469088742267613705278629407212820593 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (1458538995063735643445743971592858756456890020397887555870549384311036975365283417258822657026514877392228391345973883327154869 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (10367752963851040993983085134317605663947816559226301329253225697115808632372083158663016104772411897302289940744430086990910866233844200491919348771 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G010082E0AtanDown * q11EdgeS001G010082E0AtanH0) - ((q11EdgeS001G010082E0AtanDown * q11EdgeS001G010082E0AtanP6) / (13 : Rat))) = N3.frac (10367752963851040993983085134317605663947816559226301329253225697115808632372083158663016104772411897302289940744430086990910866233844200491919348771) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((42220328602765648175557664043729662933712656810890459029026868640973133106249799543498314469088742267613705278629407212820593 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (1458538995063735643445743971592858756456890020397887555870549384311036975365283417258822657026514877392228391345973883327154869 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (10367752963851041004090760370109293673026822282364812511499473538473169394554990391938502344053825978905930953938178187319053618261443211949102590941 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G010082E0AtanDown * q11EdgeS001G010082E0AtanH0) + ((q11EdgeS001G010082E0AtanDown * q11EdgeS001G010082E0AtanP6) / (13 : Rat))) = N3.frac (10367752963851041004090760370109293673026822282364812511499473538473169394554990391938502344053825978905930953938178187319053618261443211949102590941) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((40551484713 : Int) * 137438953472 - (5068935589 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS001G010082E0AtanUp - q11EdgeS001G010082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((10367752963851041004090760370109293673026822282364812511499473538473169394554990391938502344053825978905930953938178187319053618261443211949102590941 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (10367752964106825772339944841865499070888659503067623254406975429296448504102583335165596167930609384213755014959151216895258774394381228592547490781 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G010082E0AtanDown * q11EdgeS001G010082E0AtanH0) + ((q11EdgeS001G010082E0AtanDown * q11EdgeS001G010082E0AtanP6) / (13 : Rat))) + (q11EdgeS001G010082E0AtanUp - q11EdgeS001G010082E0AtanDown)) = N3.frac (10367752964106825772339944841865499070888659503067623254406975429296448504102583335165596167930609384213755014959151216895258774394381228592547490781) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G010082E0AtanSeries.lo = N3.frac (10367752963851040993983085134317605663947816559226301329253225697115808632372083158663016104772411897302289940744430086990910866233844200491919348771) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5416eec9291b9130
  have hBridge52 : q11EdgeS001G010082E0AtanSeries.hi = N3.frac (10367752964106825772339944841865499070888659503067623254406975429296448504102583335165596167930609384213755014959151216895258774394381228592547490781) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c87ef8f81fefa3e2
  have hInt53 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (10367752963851040993983085134317605663947816559226301329253225697115808632372083158663016104772411897302289940744430086990910866233844200491919348771 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (10367752963851040993983085134317605663947816559226301329253225697115808632372083158663016104772411897302289940744430086990910866233844200491919348771 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G010082E0AtanDown * q11EdgeS001G010082E0AtanH0) - ((q11EdgeS001G010082E0AtanDown * q11EdgeS001G010082E0AtanP6) / (13 : Rat))) = q11EdgeS001G010082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (10367752964106825772339944841865499070888659503067623254406975429296448504102583335165596167930609384213755014959151216895258774394381228592547490781 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (10367752964106825772339944841865499070888659503067623254406975429296448504102583335165596167930609384213755014959151216895258774394381228592547490781 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G010082E0AtanDown * q11EdgeS001G010082E0AtanH0) + ((q11EdgeS001G010082E0AtanDown * q11EdgeS001G010082E0AtanP6) / (13 : Rat))) + (q11EdgeS001G010082E0AtanUp - q11EdgeS001G010082E0AtanDown)) = q11EdgeS001G010082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_4f7d6382bdc88f8d : q11EdgeS001G010082E0AtanShifted.lo = N3.frac (10367752963851040993983085134317605663947816559226301329253225697115808632372083158663016104772411897302289940744430086990910866233844200491919348771) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G010082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b1145b0434f8f1b6 : q11EdgeS001G010082E0AtanShifted.hi = N3.frac (10367752964106825772339944841865499070888659503067623254406975429296448504102583335165596167930609384213755014959151216895258774394381228592547490781) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G010082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082E0AtanShifted_exact : atanS q11EdgeS001G010082E0AtanReduced = q11EdgeS001G010082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G010082E0AtanReduced q11EdgeS001G010082E0AtanRatio q11EdgeS001G010082E0AtanIndex q11EdgeS001G010082E0AtanSeries q11EdgeS001G010082E0AtanShifted
    q11EdgeS001G010082E0AtanIndex_exact q11EdgeS001G010082E0AtanRatio_exact q11EdgeS001G010082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082E0AtanSeries.lo = N3.frac (10367752963851040993983085134317605663947816559226301329253225697115808632372083158663016104772411897302289940744430086990910866233844200491919348771) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5416eec9291b9130
  have hBridge5 : q11EdgeS001G010082E0AtanSeries.hi = N3.frac (10367752964106825772339944841865499070888659503067623254406975429296448504102583335165596167930609384213755014959151216895258774394381228592547490781) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c87ef8f81fefa3e2
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (10367752963851040993983085134317605663947816559226301329253225697115808632372083158663016104772411897302289940744430086990910866233844200491919348771 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (10367752963851040993983085134317605663947816559226301329253225697115808632372083158663016104772411897302289940744430086990910866233844200491919348771 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G010082E0AtanSeries.lo) = N3.frac (10367752963851040993983085134317605663947816559226301329253225697115808632372083158663016104772411897302289940744430086990910866233844200491919348771) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (10367752964106825772339944841865499070888659503067623254406975429296448504102583335165596167930609384213755014959151216895258774394381228592547490781 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (10367752964106825772339944841865499070888659503067623254406975429296448504102583335165596167930609384213755014959151216895258774394381228592547490781 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G010082E0AtanSeries.hi) = N3.frac (10367752964106825772339944841865499070888659503067623254406975429296448504102583335165596167930609384213755014959151216895258774394381228592547490781) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G010082E0AtanShifted.lo = N3.frac (10367752963851040993983085134317605663947816559226301329253225697115808632372083158663016104772411897302289940744430086990910866233844200491919348771) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_4f7d6382bdc88f8d
  have hBridge17 : q11EdgeS001G010082E0AtanShifted.hi = N3.frac (10367752964106825772339944841865499070888659503067623254406975429296448504102583335165596167930609384213755014959151216895258774394381228592547490781) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b1145b0434f8f1b6
  have hInt18 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (10367752963851040993983085134317605663947816559226301329253225697115808632372083158663016104772411897302289940744430086990910866233844200491919348771 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (10367752963851040993983085134317605663947816559226301329253225697115808632372083158663016104772411897302289940744430086990910866233844200491919348771 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G010082E0AtanSeries.lo) = q11EdgeS001G010082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (10367752964106825772339944841865499070888659503067623254406975429296448504102583335165596167930609384213755014959151216895258774394381228592547490781 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (10367752964106825772339944841865499070888659503067623254406975429296448504102583335165596167930609384213755014959151216895258774394381228592547490781 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G010082E0AtanSeries.hi) = q11EdgeS001G010082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G010082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_31e7cb60203c6f95 : q11EdgeS001G010082E0AtanPositive.lo = N3.frac (8228309209464326334607944637442488084795195559337114810407776492242235513859780669534621097893500343417548977256797205733117542778477931587793434334873764362231639) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G010082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_666e27ba04245bb0 : q11EdgeS001G010082E0AtanPositive.hi = N3.frac (8228309209469205042107697661391877201226750037333972523870190390053058499063237689893008639910665735539715743582550819935870456239861267490653745512217808248725673) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G010082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082E0AtanPositive_exact : atanP q11EdgeS001G010082E0AtanMagnitude = q11EdgeS001G010082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G010082E0AtanMagnitude q11EdgeS001G010082E0AtanReduced q11EdgeS001G010082E0AtanShifted q11EdgeS001G010082E0AtanPositive
    q11EdgeS001G010082E0AtanReduced_exact q11EdgeS001G010082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082E0AtanMagnitude = N3.frac (751929511694062415449) (27732183387500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27732183387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27732183387499999999 rfl
  have hInt7 : (1 : Int) * 27732183387500000000 < (751929511694062415449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 724197328306562415448 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G010082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G010082E0AtanShifted.lo = N3.frac (10367752963851040993983085134317605663947816559226301329253225697115808632372083158663016104772411897302289940744430086990910866233844200491919348771) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_4f7d6382bdc88f8d
  have hBridge24 : q11EdgeS001G010082E0AtanShifted.hi = N3.frac (10367752964106825772339944841865499070888659503067623254406975429296448504102583335165596167930609384213755014959151216895258774394381228592547490781) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b1145b0434f8f1b6
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (10367752964106825772339944841865499070888659503067623254406975429296448504102583335165596167930609384213755014959151216895258774394381228592547490781 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8228309209464326334607944637442488084795195559337114810407776492242235513859780669534621097893500343417548977256797205733117542778477931587793434334873764362231639 : Int) * 100000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G010082E0AtanShifted.hi) = N3.frac (8228309209464326334607944637442488084795195559337114810407776492242235513859780669534621097893500343417548977256797205733117542778477931587793434334873764362231639) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (10367752963851040993983085134317605663947816559226301329253225697115808632372083158663016104772411897302289940744430086990910866233844200491919348771 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8228309209469205042107697661391877201226750037333972523870190390053058499063237689893008639910665735539715743582550819935870456239861267490653745512217808248725673 : Int) * 200000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G010082E0AtanShifted.lo) = N3.frac (8228309209469205042107697661391877201226750037333972523870190390053058499063237689893008639910665735539715743582550819935870456239861267490653745512217808248725673) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G010082E0AtanPositive.lo = N3.frac (8228309209464326334607944637442488084795195559337114810407776492242235513859780669534621097893500343417548977256797205733117542778477931587793434334873764362231639) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_31e7cb60203c6f95
  have hBridge46 : q11EdgeS001G010082E0AtanPositive.hi = N3.frac (8228309209469205042107697661391877201226750037333972523870190390053058499063237689893008639910665735539715743582550819935870456239861267490653745512217808248725673) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_666e27ba04245bb0
  have hInt47 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (8228309209464326334607944637442488084795195559337114810407776492242235513859780669534621097893500343417548977256797205733117542778477931587793434334873764362231639 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8228309209464326334607944637442488084795195559337114810407776492242235513859780669534621097893500343417548977256797205733117542778477931587793434334873764362231639 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G010082E0AtanShifted.hi) = q11EdgeS001G010082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (8228309209469205042107697661391877201226750037333972523870190390053058499063237689893008639910665735539715743582550819935870456239861267490653745512217808248725673 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8228309209469205042107697661391877201226750037333972523870190390053058499063237689893008639910665735539715743582550819935870456239861267490653745512217808248725673 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G010082E0AtanShifted.lo) = q11EdgeS001G010082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G010082E0AtanValue_exact : atanI q11EdgeS001G010082E0AtanArgument = q11EdgeS001G010082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G010082E0AtanArgument q11EdgeS001G010082E0AtanMagnitude q11EdgeS001G010082E0AtanPositive q11EdgeS001G010082E0AtanValue
    q11EdgeS001G010082E0AtanMagnitude_exact q11EdgeS001G010082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082E0AtanArgument = N3.frac (751929511694062415449) (27732183387500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27732183387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27732183387499999999 rfl
  have hInt7 : (0 : Int) * 27732183387500000000 ≤ (751929511694062415449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 751929511694062415449 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G010082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G010082E0AtanPositive.lo = N3.frac (8228309209464326334607944637442488084795195559337114810407776492242235513859780669534621097893500343417548977256797205733117542778477931587793434334873764362231639) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_31e7cb60203c6f95
  have hBridge10 : q11EdgeS001G010082E0AtanPositive.hi = N3.frac (8228309209469205042107697661391877201226750037333972523870190390053058499063237689893008639910665735539715743582550819935870456239861267490653745512217808248725673) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_666e27ba04245bb0
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1686575712987 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) ≤ (8228309209464326334607944637442488084795195559337114810407776492242235513859780669534621097893500343417548977256797205733117542778477931587793434334873764362231639 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1686370220914504988855704759206527363565644741809496212072983715718681979079966044205033800987769324238687389506744642772858770728989501187258937393967892858404864 rfl
  have hInt13 : (8228309209464326334607944637442488084795195559337114810407776492242235513859780669534621097893500343417548977256797205733117542778477931587793434334873764362231639 : Int) * 1099511627776 < ((1686575712987 : Int)+1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3677825162118632144268991866160949147147764809290037841365230595740854381665896625103406919093369127943868919711233313172173504069348084705297862606032107141595135 rfl
  have hBridge14 : (rdn q11EdgeS001G010082E0AtanPositive.lo) = N3.frac (1686575712987) 1099511627776 := root129_rdn_cert (1686575712987 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1686575712989 : Int)-1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) < (8228309209469205042107697661391877201226750037333972523870190390053058499063237689893008639910665735539715743582550819935870456239861267490653745512217808248725673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1686370462377794336302147782315903445199235532830055934857672775507736615039560592829707906563539167015710102272735067079880671205575272242138843411404597911093247 rfl
  have hInt17 : (8228309209469205042107697661391877201226750037333972523870190390053058499063237689893008639910665735539715743582550819935870456239861267490653745512217808248725673 : Int) * 1099511627776 ≤ (1686575712989 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3677824920655342796822548843051573065514174018269478118580541535951799745706302076478732813517599285166846206945242888865151603592762313650417956588595402088906752 rfl
  have hBridge18 : (rup q11EdgeS001G010082E0AtanPositive.hi) = N3.frac (1686575712989) 1099511627776 := root129_rup_cert (1686575712989 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G010082E0AtanValue.lo = N3.frac (1686575712987) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G010082E0AtanValue.hi = N3.frac (1686575712989) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1686575712987 : Int) * 1099511627776 = (1686575712987 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G010082E0AtanPositive.lo) = q11EdgeS001G010082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1686575712989 : Int) * 1099511627776 = (1686575712989 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G010082E0AtanPositive.hi) = q11EdgeS001G010082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G010082E0 : EV := ⟨⟨((-87450971939 : Rat) / 549755813888), ((-21862742951 : Rat) / 137438953472)⟩, ⟨((1929020911743 : Rat) / 2199023255552), ((1929020911967 : Rat) / 2199023255552)⟩, ⟨((1686575712987 : Rat) / 1099511627776), ((1686575712989 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G010082E0AtU_exact : edge q11EdgeS001G010082E0U q11EdgeS001G010082Y = q11EdgeS001G010082E0 := by
  refine q11Edge082_exact q11EdgeS001G010082E0U q11EdgeS001G010082Y q11EdgeS001G010082E0LogArgument q11EdgeS001G010082E0AtanArgument q11EdgeS001G010082E0LogValue q11EdgeS001G010082E0AtanValue q11EdgeS001G010082E0
    q11EdgeS001G010082E0LogArgument_exact q11EdgeS001G010082E0AtanArgument_exact q11EdgeS001G010082E0LogValue_exact q11EdgeS001G010082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082E0U = N3.frac (751929511694062415449) (312969296311169005000) := rfl
  have hBridge5 : q11EdgeS001G010082Y = N3.frac (5546436677500000) (62593859262233801) := rfl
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
  have hInt17 : 0 < (312969296311169005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 312969296311169004999 rfl
  have hInt18 : (0 : Int) * 312969296311169005000 ≤ (751929511694062415449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 751929511694062415449 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G010082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62593859262233801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62593859262233800 rfl
  have hInt22 : (0 : Int) * 62593859262233801 ≤ (5546436677500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5546436677500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G010082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G010082E0LogValue.lo = N3.frac (1929020911743) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G010082E0LogValue.hi = N3.frac (1929020911967) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1929020911743 : Int) * (2199023255552 : Int) = (1929020911743 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082E0LogValue.lo) = N3.frac (1929020911743) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1929020911967 : Int) * (2199023255552 : Int) = (1929020911967 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082E0LogValue.hi) = N3.frac (1929020911967) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G010082E0AtanValue.lo = N3.frac (1686575712987) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G010082E0AtanValue.hi = N3.frac (1686575712989) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1929020911743 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-270002343809 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082E0LogValue.lo) - (1 : Rat)) = N3.frac (-270002343809) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (688226760862005409793976565760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (751929511694062415449 : Int) * (-270002343809 : Int) * (688226760862005409793976565760000 : Int) = (-203022730536553726319965891105241 : Int) * 312969296311169005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G010082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082E0LogValue.lo) - (1 : Rat))) = N3.frac (-203022730536553726319965891105241) (688226760862005409793976565760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62593859262233801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2150708627693766905606176768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5546436677500000 : Int) * (1686575712987 : Int) * (2150708627693766905606176768 : Int) = (292327668559119058771640625 : Int) * 62593859262233801 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G010082Y * q11EdgeS001G010082E0AtanValue.lo) = N3.frac (292327668559119058771640625) (2150708627693766905606176768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (688226760862005409793976565760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2150708627693766905606176768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (688226760862005409793976565760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-203022730536553726319965891105241 : Int) * 2150708627693766905606176768 + (292327668559119058771640625 : Int) * 688226760862005409793976565760000) * (688226760862005409793976565760000 : Int) = (-109477876597635627513040891105241 : Int) * 688226760862005409793976565760000 * 2150708627693766905606176768 := rfl
  have hBridge57 : ((q11EdgeS001G010082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G010082Y * q11EdgeS001G010082E0AtanValue.lo)) = N3.frac (-109477876597635627513040891105241) (688226760862005409793976565760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1929020911967 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-270002343585 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082E0LogValue.hi) - (1 : Rat)) = N3.frac (-270002343585) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (137645352172401081958795313152000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (751929511694062415449 : Int) * (-270002343585 : Int) * (137645352172401081958795313152000 : Int) = (-40604546073624303140099182008933 : Int) * 312969296311169005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G010082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082E0LogValue.hi) - (1 : Rat))) = N3.frac (-40604546073624303140099182008933) (137645352172401081958795313152000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62593859262233801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2150708627693766905606176768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5546436677500000 : Int) * (1686575712989 : Int) * (2150708627693766905606176768 : Int) = (292327668559465711063984375 : Int) * 62593859262233801 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G010082Y * q11EdgeS001G010082E0AtanValue.hi) = N3.frac (292327668559465711063984375) (2150708627693766905606176768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (137645352172401081958795313152000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2150708627693766905606176768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (137645352172401081958795313152000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-40604546073624303140099182008933 : Int) * 2150708627693766905606176768 + (292327668559465711063984375 : Int) * 137645352172401081958795313152000) * (137645352172401081958795313152000 : Int) = (-21895575285818497632004182008933 : Int) * 137645352172401081958795313152000 * 2150708627693766905606176768 := rfl
  have hBridge77 : ((q11EdgeS001G010082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G010082Y * q11EdgeS001G010082E0AtanValue.hi)) = N3.frac (-21895575285818497632004182008933) (137645352172401081958795313152000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (688226760862005409793976565760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-174901943878 : Int) * 688226760862005409793976565760000 ≤ (-109477876597635627513040891105241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 297791686523680000229604782505984 rfl
  have hInt80 : (-109477876597635627513040891105241 : Int) * 1099511627776 < ((-174901943878 : Int)+1) * 688226760862005409793976565760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 390435074338325409564371783254015 rfl
  have hBridge81 : (rdn ((q11EdgeS001G010082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G010082Y * q11EdgeS001G010082E0AtanValue.lo))) = N3.frac (-174901943878) 1099511627776 := root129_rdn_cert (-174901943878 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (137645352172401081958795313152000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-174901943608 : Int)-1) * 137645352172401081958795313152000 < (-21895575285818497632004182008933 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 95986903032085528603303442644991 rfl
  have hInt84 : (-21895575285818497632004182008933 : Int) * 1099511627776 ≤ (-174901943608 : Int) * 137645352172401081958795313152000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41658449140315553355491870507008 rfl
  have hBridge85 : (rup ((q11EdgeS001G010082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G010082Y * q11EdgeS001G010082E0AtanValue.hi))) = N3.frac (-174901943608) 1099511627776 := root129_rup_cert (-174901943608 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G010082E0.g.lo = N3.frac (-87450971939) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-174901943878 : Int) * 549755813888 = (-87450971939 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G010082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G010082Y * q11EdgeS001G010082E0AtanValue.lo))) = q11EdgeS001G010082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G010082E0.g.hi = N3.frac (-21862742951) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-174901943608 : Int) * 137438953472 = (-21862742951 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G010082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G010082Y * q11EdgeS001G010082E0AtanValue.hi))) = q11EdgeS001G010082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G010082E0.l.lo = N3.frac (1929020911743) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1929020911743 : Int) * 2199023255552 = (1929020911743 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082E0LogValue.lo) = q11EdgeS001G010082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G010082E0.l.hi = N3.frac (1929020911967) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1929020911967 : Int) * 2199023255552 = (1929020911967 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082E0LogValue.hi) = q11EdgeS001G010082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G010082E0.a.lo = N3.frac (1686575712987) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1686575712987 : Int) * 1099511627776 = (1686575712987 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G010082E0AtanValue.lo = q11EdgeS001G010082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G010082E0.a.hi = N3.frac (1686575712989) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1686575712989 : Int) * 1099511627776 = (1686575712989 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G010082E0AtanValue.hi = q11EdgeS001G010082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G010082E0_exact : edge (q11EdgeS001G010082X) q11EdgeS001G010082Y = q11EdgeS001G010082E0 := by
  rw [q11EdgeS001G010082E0U_exact]
  exact q11EdgeS001G010082E0AtU_exact

end Li2Lean.P0.Q11Data
end
