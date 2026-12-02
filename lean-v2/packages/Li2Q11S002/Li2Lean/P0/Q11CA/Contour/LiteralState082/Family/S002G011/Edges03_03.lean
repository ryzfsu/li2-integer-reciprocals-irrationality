/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G011.Coordinates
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
def q11EdgeS002G011082P03U : Rat := ((34718152925842837359 : Rat) / 19627761641069611250)
def q11EdgeS002G011082P03LogArgument : Rat := ((1215235234319185122097607031213726094881 : Rat) / 385249027038643638926068968226126562500)
def q11EdgeS002G011082P03AtanArgument : Rat := ((11572717641947612453 : Rat) / 1048018857812500000)
theorem q11EdgeS002G011082P03U_exact : q11EdgeS002G011082X - pinnedEdge 3 = q11EdgeS002G011082P03U := by
  have hBridge1 : q11EdgeS002G011082X = N3.frac (187942015806045377561) (78511046564278445000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19627761641069611250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187942015806045377561 : Int) * 32 - (20 : Int) * 78511046564278445000) * (19627761641069611250 : Int) = (34718152925842837359 : Int) * 78511046564278445000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G011082X - pinnedEdge 3) = N3.frac (34718152925842837359) (19627761641069611250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G011082P03U = N3.frac (34718152925842837359) (19627761641069611250) := rfl
  have hInt9 : (19627761641069611250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19627761641069611250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34718152925842837359 : Int) * 19627761641069611250 = (34718152925842837359 : Int) * 19627761641069611250 := rfl
  have hBridge12 : (q11EdgeS002G011082X - pinnedEdge 3) = q11EdgeS002G011082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G011082P03LogArgument_exact : q11EdgeS002G011082P03U ^ 2 + q11EdgeS002G011082Y ^ 2 = q11EdgeS002G011082P03LogArgument := by
  have hBridge1 : q11EdgeS002G011082P03U = N3.frac (34718152925842837359) (19627761641069611250) := rfl
  have hInt2 : (19627761641069611250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (19627761641069611250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (385249027038643638926068968226126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34718152925842837359 : Int) * (34718152925842837359 : Int) * (385249027038643638926068968226126562500 : Int) = (1205350142582209568267040624963726094881 : Int) * 19627761641069611250 * 19627761641069611250 := rfl
  have hBridge6 : (q11EdgeS002G011082P03U * q11EdgeS002G011082P03U) = N3.frac (1205350142582209568267040624963726094881) (385249027038643638926068968226126562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P03U ^ 2) = (q11EdgeS002G011082P03U * q11EdgeS002G011082P03U) := pow_two q11EdgeS002G011082P03U
  have hBridge8 : (q11EdgeS002G011082P03U ^ 2) = N3.frac (1205350142582209568267040624963726094881) (385249027038643638926068968226126562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082Y = N3.frac (2515245258750000) (15702209312855689) := rfl
  have hInt10 : (15702209312855689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15702209312855689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (246559377304731928912684139664721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2515245258750000 : Int) * (2515245258750000 : Int) * (246559377304731928912684139664721 : Int) = (6326458711664354451562500000000 : Int) * 15702209312855689 * 15702209312855689 := rfl
  have hBridge14 : (q11EdgeS002G011082Y * q11EdgeS002G011082Y) = N3.frac (6326458711664354451562500000000) (246559377304731928912684139664721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G011082Y ^ 2) = (q11EdgeS002G011082Y * q11EdgeS002G011082Y) := pow_two q11EdgeS002G011082Y
  have hBridge16 : (q11EdgeS002G011082Y ^ 2) = N3.frac (6326458711664354451562500000000) (246559377304731928912684139664721) := hBridge15.trans hBridge14
  have hInt17 : (385249027038643638926068968226126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (246559377304731928912684139664721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (385249027038643638926068968226126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1205350142582209568267040624963726094881 : Int) * 246559377304731928912684139664721 + (6326458711664354451562500000000 : Int) * 385249027038643638926068968226126562500) * (385249027038643638926068968226126562500 : Int) = (1215235234319185122097607031213726094881 : Int) * 385249027038643638926068968226126562500 * 246559377304731928912684139664721 := rfl
  have hBridge21 : ((q11EdgeS002G011082P03U ^ 2) + (q11EdgeS002G011082Y ^ 2)) = N3.frac (1215235234319185122097607031213726094881) (385249027038643638926068968226126562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G011082P03LogArgument = N3.frac (1215235234319185122097607031213726094881) (385249027038643638926068968226126562500) := rfl
  have hInt23 : (385249027038643638926068968226126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (385249027038643638926068968226126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1215235234319185122097607031213726094881 : Int) * 385249027038643638926068968226126562500 = (1215235234319185122097607031213726094881 : Int) * 385249027038643638926068968226126562500 := rfl
  have hBridge26 : ((q11EdgeS002G011082P03U ^ 2) + (q11EdgeS002G011082Y ^ 2)) = q11EdgeS002G011082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G011082P03AtanArgument_exact : q11EdgeS002G011082P03U / q11EdgeS002G011082Y = q11EdgeS002G011082P03AtanArgument := by
  have hBridge1 : q11EdgeS002G011082P03U = N3.frac (34718152925842837359) (19627761641069611250) := rfl
  have hBridge2 : q11EdgeS002G011082Y = N3.frac (2515245258750000) (15702209312855689) := rfl
  have hInt3 : (19627761641069611250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15702209312855689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1048018857812500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2515245258750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34718152925842837359 : Int) * 15702209312855689 * (1048018857812500000 : Int) = (11572717641947612453 : Int) * 19627761641069611250 * (2515245258750000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G011082P03U / q11EdgeS002G011082Y) = N3.frac (11572717641947612453) (1048018857812500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G011082P03AtanArgument = N3.frac (11572717641947612453) (1048018857812500000) := rfl
  have hInt10 : (1048018857812500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1048018857812500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (11572717641947612453 : Int) * 1048018857812500000 = (11572717641947612453 : Int) * 1048018857812500000 := rfl
  have hBridge13 : (q11EdgeS002G011082P03U / q11EdgeS002G011082Y) = q11EdgeS002G011082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G011082P03LogK : Int := 2
def q11EdgeS002G011082P03LogDown : Rat := ((216769734775 : Rat) / 274877906944)
def q11EdgeS002G011082P03LogUp : Rat := ((867078939101 : Rat) / 1099511627776)
def q11EdgeS002G011082P03LogY : Rat := ((-58108172169 : Rat) / 491647641719)
theorem q11EdgeS002G011082P03LogK_exact : logRed q11EdgeS002G011082P03LogArgument = q11EdgeS002G011082P03LogK := by
  have hBridge1 : q11EdgeS002G011082P03LogArgument = N3.frac (1215235234319185122097607031213726094881) (385249027038643638926068968226126562500) := rfl
  have hInt2 : (385249027038643638926068968226126562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (22223289945336135916920518694578095021 : Int) * 1215235234319185122097607031213726094881 + (-70101474808798864983431107598045140547 : Int) * 385249027038643638926068968226126562500 = 1 := rfl
  have hBridge4 : q11EdgeS002G011082P03LogArgument.num = (1215235234319185122097607031213726094881 : Int) ∧ q11EdgeS002G011082P03LogArgument.den = (385249027038643638926068968226126562500 : Nat) := N3.canonical hInt2 (22223289945336135916920518694578095021) (-70101474808798864983431107598045140547) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 129 ≤ 1215235234319185122097607031213726094881 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1215235234319185122097607031213726094881 : Nat) < 2 ^ (129 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1215235234319185122097607031213726094881 = 129 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 128 ≤ 385249027038643638926068968226126562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (385249027038643638926068968226126562500 : Nat) < 2 ^ (128 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 385249027038643638926068968226126562500 = 128 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (385249027038643638926068968226126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (770498054077287277852137936452253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1215235234319185122097607031213726094881 : Int) * 1 * (770498054077287277852137936452253125000 : Int) = (1215235234319185122097607031213726094881 : Int) * 385249027038643638926068968226126562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G011082P03LogArgument / pow2z (1 : Int)) = N3.frac (1215235234319185122097607031213726094881) (770498054077287277852137936452253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (770498054077287277852137936452253125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 770498054077287277852137936452253124999 rfl
  have hInt41 : (4 : Int) * 770498054077287277852137936452253125000 < (1215235234319185122097607031213726094881 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 563713486648406254884269347832165784642 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G011082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (129 : Int) - 128 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G011082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G011082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1215235234319185122097607031213726094881 : Int) - (Nat.log2 385249027038643638926068968226126562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G011082P03LogArgument (1) he hBridge42
theorem q11EdgeS002G011082P03LogDown_exact : rdn (q11EdgeS002G011082P03LogArgument / pow2z q11EdgeS002G011082P03LogK) = q11EdgeS002G011082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G011082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G011082P03LogK]
  have hBridge8 : pow2z q11EdgeS002G011082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082P03LogArgument = N3.frac (1215235234319185122097607031213726094881) (385249027038643638926068968226126562500) := rfl
  have hInt10 : (385249027038643638926068968226126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1540996108154574555704275872904506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1215235234319185122097607031213726094881 : Int) * 1 * (1540996108154574555704275872904506250000 : Int) = (1215235234319185122097607031213726094881 : Int) * 385249027038643638926068968226126562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082P03LogArgument / pow2z q11EdgeS002G011082P03LogK) = N3.frac (1215235234319185122097607031213726094881) (1540996108154574555704275872904506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1540996108154574555704275872904506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (867078939100 : Int) * 1540996108154574555704275872904506250000 ≤ (1215235234319185122097607031213726094881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1138648171503837232421104677496756014656 rfl
  have hInt18 : (1215235234319185122097607031213726094881 : Int) * 1099511627776 < ((867078939100 : Int)+1) * 1540996108154574555704275872904506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 402347936650737323283171195407750235343 rfl
  have hBridge19 : (rdn (q11EdgeS002G011082P03LogArgument / pow2z q11EdgeS002G011082P03LogK)) = N3.frac (867078939100) 1099511627776 := root129_rdn_cert (867078939100 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G011082P03LogDown = N3.frac (216769734775) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (867078939100 : Int) * 274877906944 = (216769734775 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G011082P03LogArgument / pow2z q11EdgeS002G011082P03LogK)) = q11EdgeS002G011082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G011082P03LogUp_exact : rup (q11EdgeS002G011082P03LogArgument / pow2z q11EdgeS002G011082P03LogK) = q11EdgeS002G011082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G011082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G011082P03LogK]
  have hBridge8 : pow2z q11EdgeS002G011082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082P03LogArgument = N3.frac (1215235234319185122097607031213726094881) (385249027038643638926068968226126562500) := rfl
  have hInt10 : (385249027038643638926068968226126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1540996108154574555704275872904506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1215235234319185122097607031213726094881 : Int) * 1 * (1540996108154574555704275872904506250000 : Int) = (1215235234319185122097607031213726094881 : Int) * 385249027038643638926068968226126562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082P03LogArgument / pow2z q11EdgeS002G011082P03LogK) = N3.frac (1215235234319185122097607031213726094881) (1540996108154574555704275872904506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1540996108154574555704275872904506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((867078939101 : Int)-1) * 1540996108154574555704275872904506250000 < (1215235234319185122097607031213726094881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1138648171503837232421104677496756014655 rfl
  have hInt18 : (1215235234319185122097607031213726094881 : Int) * 1099511627776 ≤ (867078939101 : Int) * 1540996108154574555704275872904506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 402347936650737323283171195407750235344 rfl
  have hBridge19 : (rup (q11EdgeS002G011082P03LogArgument / pow2z q11EdgeS002G011082P03LogK)) = N3.frac (867078939101) 1099511627776 := root129_rup_cert (867078939101 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G011082P03LogUp = N3.frac (867078939101) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (867078939101 : Int) * 1099511627776 = (867078939101 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G011082P03LogArgument / pow2z q11EdgeS002G011082P03LogK)) = q11EdgeS002G011082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G011082P03LogY_exact : logCoordinate q11EdgeS002G011082P03LogDown = q11EdgeS002G011082P03LogY := by
  have hBridge1 : q11EdgeS002G011082P03LogDown = N3.frac (216769734775) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((216769734775 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-58108172169 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS002G011082P03LogDown - (1 : Rat)) = N3.frac (-58108172169) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((216769734775 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (491647641719 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS002G011082P03LogDown + (1 : Rat)) = N3.frac (491647641719) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (491647641719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (491647641719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-58108172169 : Int) * 274877906944 * (491647641719 : Int) = (-58108172169 : Int) * 274877906944 * (491647641719 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G011082P03LogDown - (1 : Rat)) / (q11EdgeS002G011082P03LogDown + (1 : Rat))) = N3.frac (-58108172169) (491647641719) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G011082P03LogDown = ((q11EdgeS002G011082P03LogDown - (1 : Rat)) / (q11EdgeS002G011082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G011082P03LogDown = N3.frac (-58108172169) (491647641719) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G011082P03LogY = N3.frac (-58108172169) (491647641719) := rfl
  have hInt23 : (491647641719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (491647641719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-58108172169 : Int) * 491647641719 = (-58108172169 : Int) * 491647641719 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G011082P03LogDown = q11EdgeS002G011082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G011082P03LogH0 : Rat := ((319179437553638530216050736963649041443147786905617911886591898355069515740857920986755950195963939906563746085039345612 : Rat) / 317687650496471833018870795527726277982869600879743279204759562580273874094654350710549053965000901675518122921168058385)
def q11EdgeS002G011082P03LogH1 : Rat := ((1325420429415826497220810534897120477620046524154969638047794463760486536020198346457181121341921 : Rat) / 3942880972838843473359622617712308790751823164054164236336796506034018571113057933528934712524355)
def q11EdgeS002G011082P03LogH2 : Rat := ((1098432811404441425671986201665621996133204235823159475866366700273860192 : Rat) / 5437314971929651008033965178333349480979883913738751544392278876654787185)
def q11EdgeS002G011082P03LogH3 : Rat := ((649762958836891743981320561979812371397043325591 : Rat) / 4498902346933015670719437067599830654712339467117)
def q11EdgeS002G011082P03LogH4 : Rat := ((2689280476741795397505620 : Rat) / 23930022957177564738221139)
def q11EdgeS002G011082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G011082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G011082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G011082P03LogP1 : Rat := ((3376559672822146164561 : Rat) / 241717403607854189274961)
def q11EdgeS002G011082P03LogP2 : Rat := ((11401155224128798752168220683886362892322721 : Rat) / 58427303206922281437914767111686112398861551521)
def q11EdgeS002G011082P03LogP3 : Rat := ((38496680953378839239457236737966298590903179805402831702785290481 : Rat) / 14122896030986106514373935528138570080467230944775978037382542536765681)
def q11EdgeS002G011082P03LogP4 : Rat := ((129986340444679399308271370272311808556648478345276757324138790342963585501842412843841 : Rat) / 3413749760033630712865474127889444840477768973207068602889001303925557204426889985739337413441)
def q11EdgeS002G011082P03LogP5 : Rat := ((438906635163234777915407364234252414534108807000344638227903821507013763712954590502116680298753802781318801 : Rat) / 825162728562264501347716352020068254500960002285047478453920941766945127518582729118309231077924419936410708886150801)
def q11EdgeS002G011082P03LogP6 : Rat := ((1481994444426241094876868342346310655397583417529766002929354320519501166360885563053964148465762590187764769016667938463549211361 : Rat) / 199456192302043120454989990069339042074981649191332371459834370241622235118326865087620873532336349906495390263508933735131516399600299393761)
theorem q11EdgeS002G011082P03LogH6_exact : hsum (q11EdgeS002G011082P03LogY ^ 2) 6 0 = q11EdgeS002G011082P03LogH6 := by
  have hBridge1 : q11EdgeS002G011082P03LogY = N3.frac (-58108172169) (491647641719) := rfl
  have hInt2 : (491647641719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (491647641719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (241717403607854189274961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58108172169 : Int) * (-58108172169 : Int) * (241717403607854189274961 : Int) = (3376559672822146164561 : Int) * 491647641719 * 491647641719 := rfl
  have hBridge6 : (q11EdgeS002G011082P03LogY * q11EdgeS002G011082P03LogY) = N3.frac (3376559672822146164561) (241717403607854189274961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P03LogY ^ 2) = (q11EdgeS002G011082P03LogY * q11EdgeS002G011082P03LogY) := pow_two q11EdgeS002G011082P03LogY
  have hBridge8 : (q11EdgeS002G011082P03LogY ^ 2) = N3.frac (3376559672822146164561) (241717403607854189274961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G011082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G011082P03LogH5_exact : hsum (q11EdgeS002G011082P03LogY ^ 2) 5 1 = q11EdgeS002G011082P03LogH5 := by
  have hBridge1 : q11EdgeS002G011082P03LogY = N3.frac (-58108172169) (491647641719) := rfl
  have hInt2 : (491647641719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (491647641719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (241717403607854189274961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58108172169 : Int) * (-58108172169 : Int) * (241717403607854189274961 : Int) = (3376559672822146164561 : Int) * 491647641719 * 491647641719 := rfl
  have hBridge6 : (q11EdgeS002G011082P03LogY * q11EdgeS002G011082P03LogY) = N3.frac (3376559672822146164561) (241717403607854189274961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P03LogY ^ 2) = (q11EdgeS002G011082P03LogY * q11EdgeS002G011082P03LogY) := pow_two q11EdgeS002G011082P03LogY
  have hBridge8 : (q11EdgeS002G011082P03LogY ^ 2) = N3.frac (3376559672822146164561) (241717403607854189274961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G011082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (241717403607854189274961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3376559672822146164561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 241717403607854189274961 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G011082P03LogY ^ 2) * q11EdgeS002G011082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G011082P03LogY ^ 2) * q11EdgeS002G011082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G011082P03LogY ^ 2) * q11EdgeS002G011082P03LogH6)) = q11EdgeS002G011082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G011082P03LogY ^ 2) 5 0 q11EdgeS002G011082P03LogH6 q11EdgeS002G011082P03LogH5 q11EdgeS002G011082P03LogH6_exact hBridge32
theorem q11EdgeS002G011082P03LogH4_exact : hsum (q11EdgeS002G011082P03LogY ^ 2) 4 2 = q11EdgeS002G011082P03LogH4 := by
  have hBridge1 : q11EdgeS002G011082P03LogY = N3.frac (-58108172169) (491647641719) := rfl
  have hInt2 : (491647641719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (491647641719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (241717403607854189274961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58108172169 : Int) * (-58108172169 : Int) * (241717403607854189274961 : Int) = (3376559672822146164561 : Int) * 491647641719 * 491647641719 := rfl
  have hBridge6 : (q11EdgeS002G011082P03LogY * q11EdgeS002G011082P03LogY) = N3.frac (3376559672822146164561) (241717403607854189274961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P03LogY ^ 2) = (q11EdgeS002G011082P03LogY * q11EdgeS002G011082P03LogY) := pow_two q11EdgeS002G011082P03LogY
  have hBridge8 : (q11EdgeS002G011082P03LogY ^ 2) = N3.frac (3376559672822146164561) (241717403607854189274961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082P03LogH4 = N3.frac (2689280476741795397505620) (23930022957177564738221139) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G011082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (241717403607854189274961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2658891439686396082024571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3376559672822146164561 : Int) * (1 : Int) * (2658891439686396082024571 : Int) = (3376559672822146164561 : Int) * 241717403607854189274961 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G011082P03LogY ^ 2) * q11EdgeS002G011082P03LogH5) = N3.frac (3376559672822146164561) (2658891439686396082024571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2658891439686396082024571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (23930022957177564738221139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2658891439686396082024571 + (3376559672822146164561 : Int) * 9) * (23930022957177564738221139 : Int) = (2689280476741795397505620 : Int) * 9 * 2658891439686396082024571 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G011082P03LogY ^ 2) * q11EdgeS002G011082P03LogH5)) = N3.frac (2689280476741795397505620) (23930022957177564738221139) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23930022957177564738221139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23930022957177564738221139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2689280476741795397505620 : Int) * 23930022957177564738221139 = (2689280476741795397505620 : Int) * 23930022957177564738221139 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G011082P03LogY ^ 2) * q11EdgeS002G011082P03LogH5)) = q11EdgeS002G011082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G011082P03LogY ^ 2) 4 1 q11EdgeS002G011082P03LogH5 q11EdgeS002G011082P03LogH4 q11EdgeS002G011082P03LogH5_exact hBridge32
theorem q11EdgeS002G011082P03LogH3_exact : hsum (q11EdgeS002G011082P03LogY ^ 2) 3 3 = q11EdgeS002G011082P03LogH3 := by
  have hBridge1 : q11EdgeS002G011082P03LogY = N3.frac (-58108172169) (491647641719) := rfl
  have hInt2 : (491647641719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (491647641719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (241717403607854189274961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58108172169 : Int) * (-58108172169 : Int) * (241717403607854189274961 : Int) = (3376559672822146164561 : Int) * 491647641719 * 491647641719 := rfl
  have hBridge6 : (q11EdgeS002G011082P03LogY * q11EdgeS002G011082P03LogY) = N3.frac (3376559672822146164561) (241717403607854189274961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P03LogY ^ 2) = (q11EdgeS002G011082P03LogY * q11EdgeS002G011082P03LogY) := pow_two q11EdgeS002G011082P03LogY
  have hBridge8 : (q11EdgeS002G011082P03LogY ^ 2) = N3.frac (3376559672822146164561) (241717403607854189274961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082P03LogH3 = N3.frac (649762958836891743981320561979812371397043325591) (4498902346933015670719437067599830654712339467117) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G011082P03LogH4 = N3.frac (2689280476741795397505620) (23930022957177564738221139) := rfl
  have hInt19 : (241717403607854189274961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23930022957177564738221139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (642700335276145095817062438228547236387477066731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3376559672822146164561 : Int) * (2689280476741795397505620 : Int) * (642700335276145095817062438228547236387477066731 : Int) = (1008946222963806880608303393037876429938036980 : Int) * 241717403607854189274961 * 23930022957177564738221139 := rfl
  have hBridge23 : ((q11EdgeS002G011082P03LogY ^ 2) * q11EdgeS002G011082P03LogH4) = N3.frac (1008946222963806880608303393037876429938036980) (642700335276145095817062438228547236387477066731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (642700335276145095817062438228547236387477066731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4498902346933015670719437067599830654712339467117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 642700335276145095817062438228547236387477066731 + (1008946222963806880608303393037876429938036980 : Int) * 7) * (4498902346933015670719437067599830654712339467117 : Int) = (649762958836891743981320561979812371397043325591 : Int) * 7 * 642700335276145095817062438228547236387477066731 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G011082P03LogY ^ 2) * q11EdgeS002G011082P03LogH4)) = N3.frac (649762958836891743981320561979812371397043325591) (4498902346933015670719437067599830654712339467117) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4498902346933015670719437067599830654712339467117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4498902346933015670719437067599830654712339467117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (649762958836891743981320561979812371397043325591 : Int) * 4498902346933015670719437067599830654712339467117 = (649762958836891743981320561979812371397043325591 : Int) * 4498902346933015670719437067599830654712339467117 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G011082P03LogY ^ 2) * q11EdgeS002G011082P03LogH4)) = q11EdgeS002G011082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G011082P03LogY ^ 2) 3 2 q11EdgeS002G011082P03LogH4 q11EdgeS002G011082P03LogH3 q11EdgeS002G011082P03LogH4_exact hBridge32
theorem q11EdgeS002G011082P03LogH2_exact : hsum (q11EdgeS002G011082P03LogY ^ 2) 2 4 = q11EdgeS002G011082P03LogH2 := by
  have hBridge1 : q11EdgeS002G011082P03LogY = N3.frac (-58108172169) (491647641719) := rfl
  have hInt2 : (491647641719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (491647641719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (241717403607854189274961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58108172169 : Int) * (-58108172169 : Int) * (241717403607854189274961 : Int) = (3376559672822146164561 : Int) * 491647641719 * 491647641719 := rfl
  have hBridge6 : (q11EdgeS002G011082P03LogY * q11EdgeS002G011082P03LogY) = N3.frac (3376559672822146164561) (241717403607854189274961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P03LogY ^ 2) = (q11EdgeS002G011082P03LogY * q11EdgeS002G011082P03LogY) := pow_two q11EdgeS002G011082P03LogY
  have hBridge8 : (q11EdgeS002G011082P03LogY ^ 2) = N3.frac (3376559672822146164561) (241717403607854189274961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082P03LogH2 = N3.frac (1098432811404441425671986201665621996133204235823159475866366700273860192) (5437314971929651008033965178333349480979883913738751544392278876654787185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G011082P03LogH3 = N3.frac (649762958836891743981320561979812371397043325591) (4498902346933015670719437067599830654712339467117) := rfl
  have hInt19 : (241717403607854189274961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4498902346933015670719437067599830654712339467117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1087462994385930201606793035666669896195976782747750308878455775330957437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3376559672822146164561 : Int) * (649762958836891743981320561979812371397043325591 : Int) * (1087462994385930201606793035666669896195976782747750308878455775330957437 : Int) = (2193963403702244813038633199790419987445490615081833397582184988580551 : Int) * 241717403607854189274961 * 4498902346933015670719437067599830654712339467117 := rfl
  have hBridge23 : ((q11EdgeS002G011082P03LogY ^ 2) * q11EdgeS002G011082P03LogH3) = N3.frac (2193963403702244813038633199790419987445490615081833397582184988580551) (1087462994385930201606793035666669896195976782747750308878455775330957437) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1087462994385930201606793035666669896195976782747750308878455775330957437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5437314971929651008033965178333349480979883913738751544392278876654787185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1087462994385930201606793035666669896195976782747750308878455775330957437 + (2193963403702244813038633199790419987445490615081833397582184988580551 : Int) * 5) * (5437314971929651008033965178333349480979883913738751544392278876654787185 : Int) = (1098432811404441425671986201665621996133204235823159475866366700273860192 : Int) * 5 * 1087462994385930201606793035666669896195976782747750308878455775330957437 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G011082P03LogY ^ 2) * q11EdgeS002G011082P03LogH3)) = N3.frac (1098432811404441425671986201665621996133204235823159475866366700273860192) (5437314971929651008033965178333349480979883913738751544392278876654787185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5437314971929651008033965178333349480979883913738751544392278876654787185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5437314971929651008033965178333349480979883913738751544392278876654787185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1098432811404441425671986201665621996133204235823159475866366700273860192 : Int) * 5437314971929651008033965178333349480979883913738751544392278876654787185 = (1098432811404441425671986201665621996133204235823159475866366700273860192 : Int) * 5437314971929651008033965178333349480979883913738751544392278876654787185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G011082P03LogY ^ 2) * q11EdgeS002G011082P03LogH3)) = q11EdgeS002G011082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G011082P03LogY ^ 2) 2 3 q11EdgeS002G011082P03LogH3 q11EdgeS002G011082P03LogH2 q11EdgeS002G011082P03LogH3_exact hBridge32
theorem q11EdgeS002G011082P03LogH1_exact : hsum (q11EdgeS002G011082P03LogY ^ 2) 1 5 = q11EdgeS002G011082P03LogH1 := by
  have hBridge1 : q11EdgeS002G011082P03LogY = N3.frac (-58108172169) (491647641719) := rfl
  have hInt2 : (491647641719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (491647641719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (241717403607854189274961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58108172169 : Int) * (-58108172169 : Int) * (241717403607854189274961 : Int) = (3376559672822146164561 : Int) * 491647641719 * 491647641719 := rfl
  have hBridge6 : (q11EdgeS002G011082P03LogY * q11EdgeS002G011082P03LogY) = N3.frac (3376559672822146164561) (241717403607854189274961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P03LogY ^ 2) = (q11EdgeS002G011082P03LogY * q11EdgeS002G011082P03LogY) := pow_two q11EdgeS002G011082P03LogY
  have hBridge8 : (q11EdgeS002G011082P03LogY ^ 2) = N3.frac (3376559672822146164561) (241717403607854189274961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082P03LogH1 = N3.frac (1325420429415826497220810534897120477620046524154969638047794463760486536020198346457181121341921) (3942880972838843473359622617712308790751823164054164236336796506034018571113057933528934712524355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G011082P03LogH2 = N3.frac (1098432811404441425671986201665621996133204235823159475866366700273860192) (5437314971929651008033965178333349480979883913738751544392278876654787185) := rfl
  have hInt19 : (241717403607854189274961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5437314971929651008033965178333349480979883913738751544392278876654787185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1314293657612947824453207539237436263583941054684721412112265502011339523704352644509644904174785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3376559672822146164561 : Int) * (1098432811404441425671986201665621996133204235823159475866366700273860192 : Int) * (1314293657612947824453207539237436263583941054684721412112265502011339523704352644509644904174785 : Int) = (3708923934292890922534331886561404678701823156749408645176320583049004105281900649178739055712 : Int) * 241717403607854189274961 * 5437314971929651008033965178333349480979883913738751544392278876654787185 := rfl
  have hBridge23 : ((q11EdgeS002G011082P03LogY ^ 2) * q11EdgeS002G011082P03LogH2) = N3.frac (3708923934292890922534331886561404678701823156749408645176320583049004105281900649178739055712) (1314293657612947824453207539237436263583941054684721412112265502011339523704352644509644904174785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1314293657612947824453207539237436263583941054684721412112265502011339523704352644509644904174785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3942880972838843473359622617712308790751823164054164236336796506034018571113057933528934712524355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1314293657612947824453207539237436263583941054684721412112265502011339523704352644509644904174785 + (3708923934292890922534331886561404678701823156749408645176320583049004105281900649178739055712 : Int) * 3) * (3942880972838843473359622617712308790751823164054164236336796506034018571113057933528934712524355 : Int) = (1325420429415826497220810534897120477620046524154969638047794463760486536020198346457181121341921 : Int) * 3 * 1314293657612947824453207539237436263583941054684721412112265502011339523704352644509644904174785 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G011082P03LogY ^ 2) * q11EdgeS002G011082P03LogH2)) = N3.frac (1325420429415826497220810534897120477620046524154969638047794463760486536020198346457181121341921) (3942880972838843473359622617712308790751823164054164236336796506034018571113057933528934712524355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3942880972838843473359622617712308790751823164054164236336796506034018571113057933528934712524355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3942880972838843473359622617712308790751823164054164236336796506034018571113057933528934712524355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1325420429415826497220810534897120477620046524154969638047794463760486536020198346457181121341921 : Int) * 3942880972838843473359622617712308790751823164054164236336796506034018571113057933528934712524355 = (1325420429415826497220810534897120477620046524154969638047794463760486536020198346457181121341921 : Int) * 3942880972838843473359622617712308790751823164054164236336796506034018571113057933528934712524355 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G011082P03LogY ^ 2) * q11EdgeS002G011082P03LogH2)) = q11EdgeS002G011082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G011082P03LogY ^ 2) 1 4 q11EdgeS002G011082P03LogH2 q11EdgeS002G011082P03LogH1 q11EdgeS002G011082P03LogH2_exact hBridge32
theorem q11EdgeS002G011082P03LogH0_exact : hsum (q11EdgeS002G011082P03LogY ^ 2) 0 6 = q11EdgeS002G011082P03LogH0 := by
  have hBridge1 : q11EdgeS002G011082P03LogY = N3.frac (-58108172169) (491647641719) := rfl
  have hInt2 : (491647641719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (491647641719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (241717403607854189274961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58108172169 : Int) * (-58108172169 : Int) * (241717403607854189274961 : Int) = (3376559672822146164561 : Int) * 491647641719 * 491647641719 := rfl
  have hBridge6 : (q11EdgeS002G011082P03LogY * q11EdgeS002G011082P03LogY) = N3.frac (3376559672822146164561) (241717403607854189274961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P03LogY ^ 2) = (q11EdgeS002G011082P03LogY * q11EdgeS002G011082P03LogY) := pow_two q11EdgeS002G011082P03LogY
  have hBridge8 : (q11EdgeS002G011082P03LogY ^ 2) = N3.frac (3376559672822146164561) (241717403607854189274961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082P03LogH0 = N3.frac (319179437553638530216050736963649041443147786905617911886591898355069515740857920986755950195963939906563746085039345612) (317687650496471833018870795527726277982869600879743279204759562580273874094654350710549053965000901675518122921168058385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G011082P03LogH1 = N3.frac (1325420429415826497220810534897120477620046524154969638047794463760486536020198346457181121341921) (3942880972838843473359622617712308790751823164054164236336796506034018571113057933528934712524355) := rfl
  have hInt19 : (241717403607854189274961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3942880972838843473359622617712308790751823164054164236336796506034018571113057933528934712524355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (317687650496471833018870795527726277982869600879743279204759562580273874094654350710549053965000901675518122921168058385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3376559672822146164561 : Int) * (1325420429415826497220810534897120477620046524154969638047794463760486536020198346457181121341921 : Int) * (317687650496471833018870795527726277982869600879743279204759562580273874094654350710549053965000901675518122921168058385 : Int) = (1491787057166697197179941435922763460278186025874632681832335774795641646203570276206896230963038231045623163871287227 : Int) * 241717403607854189274961 * 3942880972838843473359622617712308790751823164054164236336796506034018571113057933528934712524355 := rfl
  have hBridge23 : ((q11EdgeS002G011082P03LogY ^ 2) * q11EdgeS002G011082P03LogH1) = N3.frac (1491787057166697197179941435922763460278186025874632681832335774795641646203570276206896230963038231045623163871287227) (317687650496471833018870795527726277982869600879743279204759562580273874094654350710549053965000901675518122921168058385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (317687650496471833018870795527726277982869600879743279204759562580273874094654350710549053965000901675518122921168058385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (317687650496471833018870795527726277982869600879743279204759562580273874094654350710549053965000901675518122921168058385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 317687650496471833018870795527726277982869600879743279204759562580273874094654350710549053965000901675518122921168058385 + (1491787057166697197179941435922763460278186025874632681832335774795641646203570276206896230963038231045623163871287227 : Int) * 1) * (317687650496471833018870795527726277982869600879743279204759562580273874094654350710549053965000901675518122921168058385 : Int) = (319179437553638530216050736963649041443147786905617911886591898355069515740857920986755950195963939906563746085039345612 : Int) * 1 * 317687650496471833018870795527726277982869600879743279204759562580273874094654350710549053965000901675518122921168058385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G011082P03LogY ^ 2) * q11EdgeS002G011082P03LogH1)) = N3.frac (319179437553638530216050736963649041443147786905617911886591898355069515740857920986755950195963939906563746085039345612) (317687650496471833018870795527726277982869600879743279204759562580273874094654350710549053965000901675518122921168058385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (317687650496471833018870795527726277982869600879743279204759562580273874094654350710549053965000901675518122921168058385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (317687650496471833018870795527726277982869600879743279204759562580273874094654350710549053965000901675518122921168058385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (319179437553638530216050736963649041443147786905617911886591898355069515740857920986755950195963939906563746085039345612 : Int) * 317687650496471833018870795527726277982869600879743279204759562580273874094654350710549053965000901675518122921168058385 = (319179437553638530216050736963649041443147786905617911886591898355069515740857920986755950195963939906563746085039345612 : Int) * 317687650496471833018870795527726277982869600879743279204759562580273874094654350710549053965000901675518122921168058385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G011082P03LogY ^ 2) * q11EdgeS002G011082P03LogH1)) = q11EdgeS002G011082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G011082P03LogY ^ 2) 0 5 q11EdgeS002G011082P03LogH1 q11EdgeS002G011082P03LogH0 q11EdgeS002G011082P03LogH1_exact hBridge32
theorem q11EdgeS002G011082P03LogP0_exact : (q11EdgeS002G011082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G011082P03LogP0 := by
  have hBridge1 : q11EdgeS002G011082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G011082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G011082P03LogP1_exact : (q11EdgeS002G011082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G011082P03LogP1 := by
  have hBridge1 : q11EdgeS002G011082P03LogP1 = N3.frac (3376559672822146164561) (241717403607854189274961) := rfl
  have hBridge2 : q11EdgeS002G011082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G011082P03LogY = N3.frac (-58108172169) (491647641719) := rfl
  have hInt4 : (491647641719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (491647641719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (241717403607854189274961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-58108172169 : Int) * (-58108172169 : Int) * (241717403607854189274961 : Int) = (3376559672822146164561 : Int) * 491647641719 * 491647641719 := rfl
  have hBridge8 : (q11EdgeS002G011082P03LogY * q11EdgeS002G011082P03LogY) = N3.frac (3376559672822146164561) (241717403607854189274961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P03LogY ^ 2) = (q11EdgeS002G011082P03LogY * q11EdgeS002G011082P03LogY) := pow_two q11EdgeS002G011082P03LogY
  have hBridge10 : (q11EdgeS002G011082P03LogY ^ 2) = N3.frac (3376559672822146164561) (241717403607854189274961) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (241717403607854189274961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (241717403607854189274961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3376559672822146164561 : Int) * (241717403607854189274961 : Int) = (3376559672822146164561 : Int) * 1 * 241717403607854189274961 := rfl
  have hBridge15 : (q11EdgeS002G011082P03LogP0 * (q11EdgeS002G011082P03LogY ^ 2)) = N3.frac (3376559672822146164561) (241717403607854189274961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (241717403607854189274961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (241717403607854189274961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3376559672822146164561 : Int) * 241717403607854189274961 = (3376559672822146164561 : Int) * 241717403607854189274961 := rfl
  have hBridge19 : (q11EdgeS002G011082P03LogP0 * (q11EdgeS002G011082P03LogY ^ 2)) = q11EdgeS002G011082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P03LogY ^ 2) 0 q11EdgeS002G011082P03LogP0 q11EdgeS002G011082P03LogP1 q11EdgeS002G011082P03LogP0_exact hBridge19
theorem q11EdgeS002G011082P03LogP2_exact : (q11EdgeS002G011082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G011082P03LogP2 := by
  have hBridge1 : q11EdgeS002G011082P03LogP2 = N3.frac (11401155224128798752168220683886362892322721) (58427303206922281437914767111686112398861551521) := rfl
  have hBridge2 : q11EdgeS002G011082P03LogP1 = N3.frac (3376559672822146164561) (241717403607854189274961) := rfl
  have hBridge3 : q11EdgeS002G011082P03LogY = N3.frac (-58108172169) (491647641719) := rfl
  have hInt4 : (491647641719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (491647641719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (241717403607854189274961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-58108172169 : Int) * (-58108172169 : Int) * (241717403607854189274961 : Int) = (3376559672822146164561 : Int) * 491647641719 * 491647641719 := rfl
  have hBridge8 : (q11EdgeS002G011082P03LogY * q11EdgeS002G011082P03LogY) = N3.frac (3376559672822146164561) (241717403607854189274961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P03LogY ^ 2) = (q11EdgeS002G011082P03LogY * q11EdgeS002G011082P03LogY) := pow_two q11EdgeS002G011082P03LogY
  have hBridge10 : (q11EdgeS002G011082P03LogY ^ 2) = N3.frac (3376559672822146164561) (241717403607854189274961) := hBridge9.trans hBridge8
  have hInt11 : (241717403607854189274961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (241717403607854189274961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (58427303206922281437914767111686112398861551521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3376559672822146164561 : Int) * (3376559672822146164561 : Int) * (58427303206922281437914767111686112398861551521 : Int) = (11401155224128798752168220683886362892322721 : Int) * 241717403607854189274961 * 241717403607854189274961 := rfl
  have hBridge15 : (q11EdgeS002G011082P03LogP1 * (q11EdgeS002G011082P03LogY ^ 2)) = N3.frac (11401155224128798752168220683886362892322721) (58427303206922281437914767111686112398861551521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (58427303206922281437914767111686112398861551521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (58427303206922281437914767111686112398861551521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11401155224128798752168220683886362892322721 : Int) * 58427303206922281437914767111686112398861551521 = (11401155224128798752168220683886362892322721 : Int) * 58427303206922281437914767111686112398861551521 := rfl
  have hBridge19 : (q11EdgeS002G011082P03LogP1 * (q11EdgeS002G011082P03LogY ^ 2)) = q11EdgeS002G011082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P03LogY ^ 2) 1 q11EdgeS002G011082P03LogP1 q11EdgeS002G011082P03LogP2 q11EdgeS002G011082P03LogP1_exact hBridge19
theorem q11EdgeS002G011082P03LogP3_exact : (q11EdgeS002G011082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G011082P03LogP3 := by
  have hBridge1 : q11EdgeS002G011082P03LogP3 = N3.frac (38496680953378839239457236737966298590903179805402831702785290481) (14122896030986106514373935528138570080467230944775978037382542536765681) := rfl
  have hBridge2 : q11EdgeS002G011082P03LogP2 = N3.frac (11401155224128798752168220683886362892322721) (58427303206922281437914767111686112398861551521) := rfl
  have hBridge3 : q11EdgeS002G011082P03LogY = N3.frac (-58108172169) (491647641719) := rfl
  have hInt4 : (491647641719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (491647641719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (241717403607854189274961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-58108172169 : Int) * (-58108172169 : Int) * (241717403607854189274961 : Int) = (3376559672822146164561 : Int) * 491647641719 * 491647641719 := rfl
  have hBridge8 : (q11EdgeS002G011082P03LogY * q11EdgeS002G011082P03LogY) = N3.frac (3376559672822146164561) (241717403607854189274961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P03LogY ^ 2) = (q11EdgeS002G011082P03LogY * q11EdgeS002G011082P03LogY) := pow_two q11EdgeS002G011082P03LogY
  have hBridge10 : (q11EdgeS002G011082P03LogY ^ 2) = N3.frac (3376559672822146164561) (241717403607854189274961) := hBridge9.trans hBridge8
  have hInt11 : (58427303206922281437914767111686112398861551521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (241717403607854189274961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14122896030986106514373935528138570080467230944775978037382542536765681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11401155224128798752168220683886362892322721 : Int) * (3376559672822146164561 : Int) * (14122896030986106514373935528138570080467230944775978037382542536765681 : Int) = (38496680953378839239457236737966298590903179805402831702785290481 : Int) * 58427303206922281437914767111686112398861551521 * 241717403607854189274961 := rfl
  have hBridge15 : (q11EdgeS002G011082P03LogP2 * (q11EdgeS002G011082P03LogY ^ 2)) = N3.frac (38496680953378839239457236737966298590903179805402831702785290481) (14122896030986106514373935528138570080467230944775978037382542536765681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14122896030986106514373935528138570080467230944775978037382542536765681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14122896030986106514373935528138570080467230944775978037382542536765681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38496680953378839239457236737966298590903179805402831702785290481 : Int) * 14122896030986106514373935528138570080467230944775978037382542536765681 = (38496680953378839239457236737966298590903179805402831702785290481 : Int) * 14122896030986106514373935528138570080467230944775978037382542536765681 := rfl
  have hBridge19 : (q11EdgeS002G011082P03LogP2 * (q11EdgeS002G011082P03LogY ^ 2)) = q11EdgeS002G011082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P03LogY ^ 2) 2 q11EdgeS002G011082P03LogP2 q11EdgeS002G011082P03LogP3 q11EdgeS002G011082P03LogP2_exact hBridge19
theorem q11EdgeS002G011082P03LogP4_exact : (q11EdgeS002G011082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G011082P03LogP4 := by
  have hBridge1 : q11EdgeS002G011082P03LogP4 = N3.frac (129986340444679399308271370272311808556648478345276757324138790342963585501842412843841) (3413749760033630712865474127889444840477768973207068602889001303925557204426889985739337413441) := rfl
  have hBridge2 : q11EdgeS002G011082P03LogP3 = N3.frac (38496680953378839239457236737966298590903179805402831702785290481) (14122896030986106514373935528138570080467230944775978037382542536765681) := rfl
  have hBridge3 : q11EdgeS002G011082P03LogY = N3.frac (-58108172169) (491647641719) := rfl
  have hInt4 : (491647641719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (491647641719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (241717403607854189274961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-58108172169 : Int) * (-58108172169 : Int) * (241717403607854189274961 : Int) = (3376559672822146164561 : Int) * 491647641719 * 491647641719 := rfl
  have hBridge8 : (q11EdgeS002G011082P03LogY * q11EdgeS002G011082P03LogY) = N3.frac (3376559672822146164561) (241717403607854189274961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P03LogY ^ 2) = (q11EdgeS002G011082P03LogY * q11EdgeS002G011082P03LogY) := pow_two q11EdgeS002G011082P03LogY
  have hBridge10 : (q11EdgeS002G011082P03LogY ^ 2) = N3.frac (3376559672822146164561) (241717403607854189274961) := hBridge9.trans hBridge8
  have hInt11 : (14122896030986106514373935528138570080467230944775978037382542536765681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (241717403607854189274961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3413749760033630712865474127889444840477768973207068602889001303925557204426889985739337413441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38496680953378839239457236737966298590903179805402831702785290481 : Int) * (3376559672822146164561 : Int) * (3413749760033630712865474127889444840477768973207068602889001303925557204426889985739337413441 : Int) = (129986340444679399308271370272311808556648478345276757324138790342963585501842412843841 : Int) * 14122896030986106514373935528138570080467230944775978037382542536765681 * 241717403607854189274961 := rfl
  have hBridge15 : (q11EdgeS002G011082P03LogP3 * (q11EdgeS002G011082P03LogY ^ 2)) = N3.frac (129986340444679399308271370272311808556648478345276757324138790342963585501842412843841) (3413749760033630712865474127889444840477768973207068602889001303925557204426889985739337413441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3413749760033630712865474127889444840477768973207068602889001303925557204426889985739337413441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3413749760033630712865474127889444840477768973207068602889001303925557204426889985739337413441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (129986340444679399308271370272311808556648478345276757324138790342963585501842412843841 : Int) * 3413749760033630712865474127889444840477768973207068602889001303925557204426889985739337413441 = (129986340444679399308271370272311808556648478345276757324138790342963585501842412843841 : Int) * 3413749760033630712865474127889444840477768973207068602889001303925557204426889985739337413441 := rfl
  have hBridge19 : (q11EdgeS002G011082P03LogP3 * (q11EdgeS002G011082P03LogY ^ 2)) = q11EdgeS002G011082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P03LogY ^ 2) 3 q11EdgeS002G011082P03LogP3 q11EdgeS002G011082P03LogP4 q11EdgeS002G011082P03LogP3_exact hBridge19
theorem q11EdgeS002G011082P03LogP5_exact : (q11EdgeS002G011082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G011082P03LogP5 := by
  have hBridge1 : q11EdgeS002G011082P03LogP5 = N3.frac (438906635163234777915407364234252414534108807000344638227903821507013763712954590502116680298753802781318801) (825162728562264501347716352020068254500960002285047478453920941766945127518582729118309231077924419936410708886150801) := rfl
  have hBridge2 : q11EdgeS002G011082P03LogP4 = N3.frac (129986340444679399308271370272311808556648478345276757324138790342963585501842412843841) (3413749760033630712865474127889444840477768973207068602889001303925557204426889985739337413441) := rfl
  have hBridge3 : q11EdgeS002G011082P03LogY = N3.frac (-58108172169) (491647641719) := rfl
  have hInt4 : (491647641719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (491647641719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (241717403607854189274961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-58108172169 : Int) * (-58108172169 : Int) * (241717403607854189274961 : Int) = (3376559672822146164561 : Int) * 491647641719 * 491647641719 := rfl
  have hBridge8 : (q11EdgeS002G011082P03LogY * q11EdgeS002G011082P03LogY) = N3.frac (3376559672822146164561) (241717403607854189274961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P03LogY ^ 2) = (q11EdgeS002G011082P03LogY * q11EdgeS002G011082P03LogY) := pow_two q11EdgeS002G011082P03LogY
  have hBridge10 : (q11EdgeS002G011082P03LogY ^ 2) = N3.frac (3376559672822146164561) (241717403607854189274961) := hBridge9.trans hBridge8
  have hInt11 : (3413749760033630712865474127889444840477768973207068602889001303925557204426889985739337413441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (241717403607854189274961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (825162728562264501347716352020068254500960002285047478453920941766945127518582729118309231077924419936410708886150801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (129986340444679399308271370272311808556648478345276757324138790342963585501842412843841 : Int) * (3376559672822146164561 : Int) * (825162728562264501347716352020068254500960002285047478453920941766945127518582729118309231077924419936410708886150801 : Int) = (438906635163234777915407364234252414534108807000344638227903821507013763712954590502116680298753802781318801 : Int) * 3413749760033630712865474127889444840477768973207068602889001303925557204426889985739337413441 * 241717403607854189274961 := rfl
  have hBridge15 : (q11EdgeS002G011082P03LogP4 * (q11EdgeS002G011082P03LogY ^ 2)) = N3.frac (438906635163234777915407364234252414534108807000344638227903821507013763712954590502116680298753802781318801) (825162728562264501347716352020068254500960002285047478453920941766945127518582729118309231077924419936410708886150801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (825162728562264501347716352020068254500960002285047478453920941766945127518582729118309231077924419936410708886150801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (825162728562264501347716352020068254500960002285047478453920941766945127518582729118309231077924419936410708886150801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (438906635163234777915407364234252414534108807000344638227903821507013763712954590502116680298753802781318801 : Int) * 825162728562264501347716352020068254500960002285047478453920941766945127518582729118309231077924419936410708886150801 = (438906635163234777915407364234252414534108807000344638227903821507013763712954590502116680298753802781318801 : Int) * 825162728562264501347716352020068254500960002285047478453920941766945127518582729118309231077924419936410708886150801 := rfl
  have hBridge19 : (q11EdgeS002G011082P03LogP4 * (q11EdgeS002G011082P03LogY ^ 2)) = q11EdgeS002G011082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P03LogY ^ 2) 4 q11EdgeS002G011082P03LogP4 q11EdgeS002G011082P03LogP5 q11EdgeS002G011082P03LogP4_exact hBridge19
theorem q11EdgeS002G011082P03LogP6_exact : (q11EdgeS002G011082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G011082P03LogP6 := by
  have hBridge1 : q11EdgeS002G011082P03LogP6 = N3.frac (1481994444426241094876868342346310655397583417529766002929354320519501166360885563053964148465762590187764769016667938463549211361) (199456192302043120454989990069339042074981649191332371459834370241622235118326865087620873532336349906495390263508933735131516399600299393761) := rfl
  have hBridge2 : q11EdgeS002G011082P03LogP5 = N3.frac (438906635163234777915407364234252414534108807000344638227903821507013763712954590502116680298753802781318801) (825162728562264501347716352020068254500960002285047478453920941766945127518582729118309231077924419936410708886150801) := rfl
  have hBridge3 : q11EdgeS002G011082P03LogY = N3.frac (-58108172169) (491647641719) := rfl
  have hInt4 : (491647641719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (491647641719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (241717403607854189274961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-58108172169 : Int) * (-58108172169 : Int) * (241717403607854189274961 : Int) = (3376559672822146164561 : Int) * 491647641719 * 491647641719 := rfl
  have hBridge8 : (q11EdgeS002G011082P03LogY * q11EdgeS002G011082P03LogY) = N3.frac (3376559672822146164561) (241717403607854189274961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P03LogY ^ 2) = (q11EdgeS002G011082P03LogY * q11EdgeS002G011082P03LogY) := pow_two q11EdgeS002G011082P03LogY
  have hBridge10 : (q11EdgeS002G011082P03LogY ^ 2) = N3.frac (3376559672822146164561) (241717403607854189274961) := hBridge9.trans hBridge8
  have hInt11 : (825162728562264501347716352020068254500960002285047478453920941766945127518582729118309231077924419936410708886150801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (241717403607854189274961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (199456192302043120454989990069339042074981649191332371459834370241622235118326865087620873532336349906495390263508933735131516399600299393761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (438906635163234777915407364234252414534108807000344638227903821507013763712954590502116680298753802781318801 : Int) * (3376559672822146164561 : Int) * (199456192302043120454989990069339042074981649191332371459834370241622235118326865087620873532336349906495390263508933735131516399600299393761 : Int) = (1481994444426241094876868342346310655397583417529766002929354320519501166360885563053964148465762590187764769016667938463549211361 : Int) * 825162728562264501347716352020068254500960002285047478453920941766945127518582729118309231077924419936410708886150801 * 241717403607854189274961 := rfl
  have hBridge15 : (q11EdgeS002G011082P03LogP5 * (q11EdgeS002G011082P03LogY ^ 2)) = N3.frac (1481994444426241094876868342346310655397583417529766002929354320519501166360885563053964148465762590187764769016667938463549211361) (199456192302043120454989990069339042074981649191332371459834370241622235118326865087620873532336349906495390263508933735131516399600299393761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (199456192302043120454989990069339042074981649191332371459834370241622235118326865087620873532336349906495390263508933735131516399600299393761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (199456192302043120454989990069339042074981649191332371459834370241622235118326865087620873532336349906495390263508933735131516399600299393761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1481994444426241094876868342346310655397583417529766002929354320519501166360885563053964148465762590187764769016667938463549211361 : Int) * 199456192302043120454989990069339042074981649191332371459834370241622235118326865087620873532336349906495390263508933735131516399600299393761 = (1481994444426241094876868342346310655397583417529766002929354320519501166360885563053964148465762590187764769016667938463549211361 : Int) * 199456192302043120454989990069339042074981649191332371459834370241622235118326865087620873532336349906495390263508933735131516399600299393761 := rfl
  have hBridge19 : (q11EdgeS002G011082P03LogP5 * (q11EdgeS002G011082P03LogY ^ 2)) = q11EdgeS002G011082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P03LogY ^ 2) 5 q11EdgeS002G011082P03LogP5 q11EdgeS002G011082P03LogP6 q11EdgeS002G011082P03LogP5_exact hBridge19
def q11EdgeS002G011082P03LogPositive : QI := ⟨((78945140817 : Rat) / 68719476736), ((631561126539 : Rat) / 549755813888)⟩
theorem q11EdgeS002G011082P03LogPositive_exact : logPos q11EdgeS002G011082P03LogArgument q11EdgeS002G011082P03LogK = q11EdgeS002G011082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G011082P03LogArgument q11EdgeS002G011082P03LogK q11EdgeS002G011082P03LogDown q11EdgeS002G011082P03LogUp q11EdgeS002G011082P03LogY q11EdgeS002G011082P03LogH0 q11EdgeS002G011082P03LogP6 q11EdgeS002G011082P03LogPositive
    q11EdgeS002G011082P03LogDown_exact q11EdgeS002G011082P03LogUp_exact q11EdgeS002G011082P03LogY_exact q11EdgeS002G011082P03LogH0_exact q11EdgeS002G011082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082P03LogDown = N3.frac (216769734775) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G011082P03LogUp = N3.frac (867078939101) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G011082P03LogY = N3.frac (-58108172169) (491647641719) := rfl
  have hBridge7 : q11EdgeS002G011082P03LogH0 = N3.frac (319179437553638530216050736963649041443147786905617911886591898355069515740857920986755950195963939906563746085039345612) (317687650496471833018870795527726277982869600879743279204759562580273874094654350710549053965000901675518122921168058385) := rfl
  have hBridge8 : q11EdgeS002G011082P03LogP6 = N3.frac (1481994444426241094876868342346310655397583417529766002929354320519501166360885563053964148465762590187764769016667938463549211361) (199456192302043120454989990069339042074981649191332371459834370241622235118326865087620873532336349906495390263508933735131516399600299393761) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (216769734775 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 216769734774 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G011082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (491647641719 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 491647641718 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-58108172169 : Int) * 1 < (0 : Int) * 491647641719 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58108172168 rfl
  have hBridge16 : q11EdgeS002G011082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G011082P03LogY) = N3.frac (58108172169) (491647641719) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-58108172169) (491647641719))
  have hInt18 : (491647641719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (317687650496471833018870795527726277982869600879743279204759562580273874094654350710549053965000901675518122921168058385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (156190384169840276233636983045568076648423271552820550939159812663005648827784737711284594357559159672477080891637835249855353763815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-58108172169 : Int) * (319179437553638530216050736963649041443147786905617911886591898355069515740857920986755950195963939906563746085039345612 : Int) * (156190384169840276233636983045568076648423271552820550939159812663005648827784737711284594357559159672477080891637835249855353763815 : Int) = (-18546933710171411886186384990723050794670247826822969377236353632256927314633227660465813122772261909006175930683066009961190672428 : Int) * 491647641719 * 317687650496471833018870795527726277982869600879743279204759562580273874094654350710549053965000901675518122921168058385 := rfl
  have hBridge22 : (q11EdgeS002G011082P03LogY * q11EdgeS002G011082P03LogH0) = N3.frac (-18546933710171411886186384990723050794670247826822969377236353632256927314633227660465813122772261909006175930683066009961190672428) (156190384169840276233636983045568076648423271552820550939159812663005648827784737711284594357559159672477080891637835249855353763815) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (156190384169840276233636983045568076648423271552820550939159812663005648827784737711284594357559159672477080891637835249855353763815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (156190384169840276233636983045568076648423271552820550939159812663005648827784737711284594357559159672477080891637835249855353763815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-18546933710171411886186384990723050794670247826822969377236353632256927314633227660465813122772261909006175930683066009961190672428 : Int) * (156190384169840276233636983045568076648423271552820550939159812663005648827784737711284594357559159672477080891637835249855353763815 : Int) = (-37093867420342823772372769981446101589340495653645938754472707264513854629266455320931626245544523818012351861366132019922381344856 : Int) * 1 * 156190384169840276233636983045568076648423271552820550939159812663005648827784737711284594357559159672477080891637835249855353763815 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G011082P03LogY * q11EdgeS002G011082P03LogH0)) = N3.frac (-37093867420342823772372769981446101589340495653645938754472707264513854629266455320931626245544523818012351861366132019922381344856) (156190384169840276233636983045568076648423271552820550939159812663005648827784737711284594357559159672477080891637835249855353763815) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (491647641719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (199456192302043120454989990069339042074981649191332371459834370241622235118326865087620873532336349906495390263508933735131516399600299393761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (98062166571550861917143678903341769325219244195119923843731269459635084112799146137331076772531911719828864783198721252765652218175860831148941031915159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (58108172169 : Int) * (1481994444426241094876868342346310655397583417529766002929354320519501166360885563053964148465762590187764769016667938463549211361 : Int) * (98062166571550861917143678903341769325219244195119923843731269459635084112799146137331076772531911719828864783198721252765652218175860831148941031915159 : Int) = (86115988330221519962608129492605052985802006372359055580501879200751183296894649485246254177002009792510025235293057398942214904569158812009 : Int) * 491647641719 * 199456192302043120454989990069339042074981649191332371459834370241622235118326865087620873532336349906495390263508933735131516399600299393761 := rfl
  have hBridge32 : ((-q11EdgeS002G011082P03LogY) * q11EdgeS002G011082P03LogP6) = N3.frac (86115988330221519962608129492605052985802006372359055580501879200751183296894649485246254177002009792510025235293057398942214904569158812009) (98062166571550861917143678903341769325219244195119923843731269459635084112799146137331076772531911719828864783198721252765652218175860831148941031915159) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (491647641719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (491647641719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (241717403607854189274961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-58108172169 : Int) * (-58108172169 : Int) * (241717403607854189274961 : Int) = (3376559672822146164561 : Int) * 491647641719 * 491647641719 := rfl
  have hBridge37 : (q11EdgeS002G011082P03LogY * q11EdgeS002G011082P03LogY) = N3.frac (3376559672822146164561) (241717403607854189274961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G011082P03LogY ^ 2) = (q11EdgeS002G011082P03LogY * q11EdgeS002G011082P03LogY) := pow_two q11EdgeS002G011082P03LogY
  have hBridge39 : (q11EdgeS002G011082P03LogY ^ 2) = N3.frac (3376559672822146164561) (241717403607854189274961) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (241717403607854189274961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (241717403607854189274961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 241717403607854189274961 - (3376559672822146164561 : Int) * 1) * (241717403607854189274961 : Int) = (238340843935032043110400 : Int) * 1 * 241717403607854189274961 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G011082P03LogY ^ 2)) = N3.frac (238340843935032043110400) (241717403607854189274961) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (98062166571550861917143678903341769325219244195119923843731269459635084112799146137331076772531911719828864783198721252765652218175860831148941031915159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (241717403607854189274961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (96692332409289871785459569812544682794600573753516075660590396878655580303498342521094553062552485710676426329574390516289602816460711407523922024857600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (238340843935032043110400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (86115988330221519962608129492605052985802006372359055580501879200751183296894649485246254177002009792510025235293057398942214904569158812009 : Int) * 241717403607854189274961 * (96692332409289871785459569812544682794600573753516075660590396878655580303498342521094553062552485710676426329574390516289602816460711407523922024857600 : Int) = (86115988330221519962608129492605052985802006372359055580501879200751183296894649485246254177002009792510025235293057398942214904569158812009 : Int) * 98062166571550861917143678903341769325219244195119923843731269459635084112799146137331076772531911719828864783198721252765652218175860831148941031915159 * (238340843935032043110400 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G011082P03LogY) * q11EdgeS002G011082P03LogP6) / ((1 : Rat) - (q11EdgeS002G011082P03LogY ^ 2))) = N3.frac (86115988330221519962608129492605052985802006372359055580501879200751183296894649485246254177002009792510025235293057398942214904569158812009) (96692332409289871785459569812544682794600573753516075660590396878655580303498342521094553062552485710676426329574390516289602816460711407523922024857600) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (96692332409289871785459569812544682794600573753516075660590396878655580303498342521094553062552485710676426329574390516289602816460711407523922024857600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (48346166204644935892729784906272341397300286876758037830295198439327790151749171260547276531276242855338213164787195258144801408230355703761961012428800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (86115988330221519962608129492605052985802006372359055580501879200751183296894649485246254177002009792510025235293057398942214904569158812009 : Int) * (48346166204644935892729784906272341397300286876758037830295198439327790151749171260547276531276242855338213164787195258144801408230355703761961012428800 : Int) = (86115988330221519962608129492605052985802006372359055580501879200751183296894649485246254177002009792510025235293057398942214904569158812009 : Int) * 1 * 96692332409289871785459569812544682794600573753516075660590396878655580303498342521094553062552485710676426329574390516289602816460711407523922024857600 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G011082P03LogY) * q11EdgeS002G011082P03LogP6) / ((1 : Rat) - (q11EdgeS002G011082P03LogY ^ 2)))) = N3.frac (86115988330221519962608129492605052985802006372359055580501879200751183296894649485246254177002009792510025235293057398942214904569158812009) (48346166204644935892729784906272341397300286876758037830295198439327790151749171260547276531276242855338213164787195258144801408230355703761961012428800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G011082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G011082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G011082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G011082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((867078939101 : Int) * 274877906944 - (216769734775 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS002G011082P03LogUp - q11EdgeS002G011082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (867078939100 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (216769734775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (867078939100 : Int) = (1 : Int) * 1099511627776 * (216769734775 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G011082P03LogUp - q11EdgeS002G011082P03LogDown) / q11EdgeS002G011082P03LogDown) = N3.frac (1) (867078939100) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (156190384169840276233636983045568076648423271552820550939159812663005648827784737711284594357559159672477080891637835249855353763815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (48346166204644935892729784906272341397300286876758037830295198439327790151749171260547276531276242855338213164787195258144801408230355703761961012428800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (338423163432514551249108494343906389781102008137306264812066389075294531062244198823830935718933699987367492153510366807013609857612489926333727087001600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-37093867420342823772372769981446101589340495653645938754472707264513854629266455320931626245544523818012351861366132019922381344856 : Int) * 48346166204644935892729784906272341397300286876758037830295198439327790151749171260547276531276242855338213164787195258144801408230355703761961012428800 - (86115988330221519962608129492605052985802006372359055580501879200751183296894649485246254177002009792510025235293057398942214904569158812009 : Int) * 156190384169840276233636983045568076648423271552820550939159812663005648827784737711284594357559159672477080891637835249855353763815) * (338423163432514551249108494343906389781102008137306264812066389075294531062244198823830935718933699987367492153510366807013609857612489926333727087001600 : Int) = (-80372578780409162898468090122460838994244851894046517275440770682940409493422869288742173509068929414997285137429279512594178705347274221724930668775903 : Int) * 156190384169840276233636983045568076648423271552820550939159812663005648827784737711284594357559159672477080891637835249855353763815 * 48346166204644935892729784906272341397300286876758037830295198439327790151749171260547276531276242855338213164787195258144801408230355703761961012428800 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G011082P03LogY * q11EdgeS002G011082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G011082P03LogY) * q11EdgeS002G011082P03LogP6) / ((1 : Rat) - (q11EdgeS002G011082P03LogY ^ 2))))) = N3.frac (-80372578780409162898468090122460838994244851894046517275440770682940409493422869288742173509068929414997285137429279512594178705347274221724930668775903) (338423163432514551249108494343906389781102008137306264812066389075294531062244198823830935718933699987367492153510366807013609857612489926333727087001600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G011082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (338423163432514551249108494343906389781102008137306264812066389075294531062244198823830935718933699987367492153510366807013609857612489926333727087001600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (6454909580850878739339990507963302417394676363702893539658859044557467099423297859646433557871507644412374346800048195019027897979974554564165632000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-80372578780409162898468090122460838994244851894046517275440770682940409493422869288742173509068929414997285137429279512594178705347274221724930668775903 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 338423163432514551249108494343906389781102008137306264812066389075294531062244198823830935718933699987367492153510366807013609857612489926333727087001600) * (6454909580850878739339990507963302417394676363702893539658859044557467099423297859646433557871507644412374346800048195019027897979974554564165632000000000000000000000 : Int) = (7415419470948046227270137996857879809357868428045280550338007754895708492829026830588641690545234024816365746532376765515696737145273739311413281232511770081403541213 : Int) * 338423163432514551249108494343906389781102008137306264812066389075294531062244198823830935718933699987367492153510366807013609857612489926333727087001600 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G011082P03LogY * q11EdgeS002G011082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G011082P03LogY) * q11EdgeS002G011082P03LogP6) / ((1 : Rat) - (q11EdgeS002G011082P03LogY ^ 2))))) + ((q11EdgeS002G011082P03LogK : Rat) * L2.lo)) = N3.frac (7415419470948046227270137996857879809357868428045280550338007754895708492829026830588641690545234024816365746532376765515696737145273739311413281232511770081403541213) (6454909580850878739339990507963302417394676363702893539658859044557467099423297859646433557871507644412374346800048195019027897979974554564165632000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (156190384169840276233636983045568076648423271552820550939159812663005648827784737711284594357559159672477080891637835249855353763815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (48346166204644935892729784906272341397300286876758037830295198439327790151749171260547276531276242855338213164787195258144801408230355703761961012428800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (338423163432514551249108494343906389781102008137306264812066389075294531062244198823830935718933699987367492153510366807013609857612489926333727087001600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-37093867420342823772372769981446101589340495653645938754472707264513854629266455320931626245544523818012351861366132019922381344856 : Int) * 48346166204644935892729784906272341397300286876758037830295198439327790151749171260547276531276242855338213164787195258144801408230355703761961012428800 + (86115988330221519962608129492605052985802006372359055580501879200751183296894649485246254177002009792510025235293057398942214904569158812009 : Int) * 156190384169840276233636983045568076648423271552820550939159812663005648827784737711284594357559159672477080891637835249855353763815) * (338423163432514551249108494343906389781102008137306264812066389075294531062244198823830935718933699987367492153510366807013609857612489926333727087001600 : Int) = (-80372578779203539061844988842984325181348381152245289186227743904813383184612352722585648416275481856519257000334139159300075901762083213060962445407777 : Int) * 156190384169840276233636983045568076648423271552820550939159812663005648827784737711284594357559159672477080891637835249855353763815 * 48346166204644935892729784906272341397300286876758037830295198439327790151749171260547276531276242855338213164787195258144801408230355703761961012428800 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G011082P03LogY * q11EdgeS002G011082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G011082P03LogY) * q11EdgeS002G011082P03LogP6) / ((1 : Rat) - (q11EdgeS002G011082P03LogY ^ 2))))) = N3.frac (-80372578779203539061844988842984325181348381152245289186227743904813383184612352722585648416275481856519257000334139159300075901762083213060962445407777) (338423163432514551249108494343906389781102008137306264812066389075294531062244198823830935718933699987367492153510366807013609857612489926333727087001600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (338423163432514551249108494343906389781102008137306264812066389075294531062244198823830935718933699987367492153510366807013609857612489926333727087001600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (867078939100 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (338423163432514551249108494343906389781102008137306264812066389075294531062244198823830935718933699987367492153510366807013609857612489926333727087001600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-80372578779203539061844988842984325181348381152245289186227743904813383184612352722585648416275481856519257000334139159300075901762083213060962445407777 : Int) * 867078939100 + (1 : Int) * 338423163432514551249108494343906389781102008137306264812066389075294531062244198823830935718933699987367492153510366807013609857612489926333727087001600) * (338423163432514551249108494343906389781102008137306264812066389075294531062244198823830935718933699987367492153510366807013609857612489926333727087001600 : Int) = (-80372578778813236462886943696239844077454957811476358718571196179524426977423933271950828817963973363187275780739357408760945125166089186503233902458401 : Int) * 338423163432514551249108494343906389781102008137306264812066389075294531062244198823830935718933699987367492153510366807013609857612489926333727087001600 * 867078939100 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G011082P03LogY * q11EdgeS002G011082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G011082P03LogY) * q11EdgeS002G011082P03LogP6) / ((1 : Rat) - (q11EdgeS002G011082P03LogY ^ 2))))) + ((q11EdgeS002G011082P03LogUp - q11EdgeS002G011082P03LogDown) / q11EdgeS002G011082P03LogDown)) = N3.frac (-80372578778813236462886943696239844077454957811476358718571196179524426977423933271950828817963973363187275780739357408760945125166089186503233902458401) (338423163432514551249108494343906389781102008137306264812066389075294531062244198823830935718933699987367492153510366807013609857612489926333727087001600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G011082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (338423163432514551249108494343906389781102008137306264812066389075294531062244198823830935718933699987367492153510366807013609857612489926333727087001600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (6454909580850878739339990507963302417394676363702893539658859044557467099423297859646433557871507644412374346800048195019027897979974554564165632000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-80372578778813236462886943696239844077454957811476358718571196179524426977423933271950828817963973363187275780739357408760945125166089186503233902458401 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 338423163432514551249108494343906389781102008137306264812066389075294531062244198823830935718933699987367492153510366807013609857612489926333727087001600) * (6454909580850878739339990507963302417394676363702893539658859044557467099423297859646433557871507644412374346800048195019027897979974554564165632000000000000000000000 : Int) = (7415419470978486108332798075919121417391775575858275914268362417212805108536864293871072983140705301089285806272973336556955903185469314431113216879193116590434216227 : Int) * 338423163432514551249108494343906389781102008137306264812066389075294531062244198823830935718933699987367492153510366807013609857612489926333727087001600 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G011082P03LogY * q11EdgeS002G011082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G011082P03LogY) * q11EdgeS002G011082P03LogP6) / ((1 : Rat) - (q11EdgeS002G011082P03LogY ^ 2))))) + ((q11EdgeS002G011082P03LogUp - q11EdgeS002G011082P03LogDown) / q11EdgeS002G011082P03LogDown)) + ((q11EdgeS002G011082P03LogK : Rat) * L2.hi)) = N3.frac (7415419470978486108332798075919121417391775575858275914268362417212805108536864293871072983140705301089285806272973336556955903185469314431113216879193116590434216227) (6454909580850878739339990507963302417394676363702893539658859044557467099423297859646433557871507644412374346800048195019027897979974554564165632000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (6454909580850878739339990507963302417394676363702893539658859044557467099423297859646433557871507644412374346800048195019027897979974554564165632000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1263122253072 : Int) * 6454909580850878739339990507963302417394676363702893539658859044557467099423297859646433557871507644412374346800048195019027897979974554564165632000000000000000000000 ≤ (7415419470948046227270137996857879809357868428045280550338007754895708492829026830588641690545234024816365746532376765515696737145273739311413281232511770081403541213 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3529949186493257151655095165966699855041739117084790959998596262162289437337228500198895101072585047211835367664217129682315597079804137395466351283063625836331532288 rfl
  have hInt115 : (7415419470948046227270137996857879809357868428045280550338007754895708492829026830588641690545234024816365746532376765515696737145273739311413281232511770081403541213 : Int) * 1099511627776 < ((1263122253072 : Int)+1) * 6454909580850878739339990507963302417394676363702893539658859044557467099423297859646433557871507644412374346800048195019027897979974554564165632000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2924960394357621587684895341996602562352937246618102579660262782395177662086069359447538456798922597200538979135831065336712300900170417168699280716936374163668467711 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G011082P03LogY * q11EdgeS002G011082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G011082P03LogY) * q11EdgeS002G011082P03LogP6) / ((1 : Rat) - (q11EdgeS002G011082P03LogY ^ 2))))) + ((q11EdgeS002G011082P03LogK : Rat) * L2.lo))) = N3.frac (1263122253072) 1099511627776 := root129_rdn_cert (1263122253072 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (6454909580850878739339990507963302417394676363702893539658859044557467099423297859646433557871507644412374346800048195019027897979974554564165632000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1263122253078 : Int)-1) * 6454909580850878739339990507963302417394676363702893539658859044557467099423297859646433557871507644412374346800048195019027897979974554564165632000000000000000000000 < (7415419470978486108332798075919121417391775575858275914268362417212805108536864293871072983140705301089285806272973336556955903185469314431113216879193116590434216227 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4724404458752083636153757067131194861176328339976095122966008850560053634721401746493086172405588139256463768562865064122873152433693652139692703802876194395523121151 rfl
  have hInt119 : (7415419470978486108332798075919121417391775575858275914268362417212805108536864293871072983140705301089285806272973336556955903185469314431113216879193116590434216227 : Int) * 1099511627776 ≤ (1263122253078 : Int) * 6454909580850878739339990507963302417394676363702893539658859044557467099423297859646433557871507644412374346800048195019027897979974554564165632000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1730505122098795103186233440832107556218348023726798416692850193997413464701896113153347385465919505155910578237183130896154745546280902424472928197123805604476878848 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G011082P03LogY * q11EdgeS002G011082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G011082P03LogY) * q11EdgeS002G011082P03LogP6) / ((1 : Rat) - (q11EdgeS002G011082P03LogY ^ 2))))) + ((q11EdgeS002G011082P03LogUp - q11EdgeS002G011082P03LogDown) / q11EdgeS002G011082P03LogDown)) + ((q11EdgeS002G011082P03LogK : Rat) * L2.hi))) = N3.frac (1263122253078) 1099511627776 := root129_rup_cert (1263122253078 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G011082P03LogPositive.lo = N3.frac (78945140817) (68719476736) := rfl
  have hBridge122 : q11EdgeS002G011082P03LogPositive.hi = N3.frac (631561126539) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1263122253072 : Int) * 68719476736 = (78945140817 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G011082P03LogY * q11EdgeS002G011082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G011082P03LogY) * q11EdgeS002G011082P03LogP6) / ((1 : Rat) - (q11EdgeS002G011082P03LogY ^ 2))))) + ((q11EdgeS002G011082P03LogK : Rat) * L2.lo))) = q11EdgeS002G011082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1263122253078 : Int) * 549755813888 = (631561126539 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G011082P03LogY * q11EdgeS002G011082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G011082P03LogY) * q11EdgeS002G011082P03LogP6) / ((1 : Rat) - (q11EdgeS002G011082P03LogY ^ 2))))) + ((q11EdgeS002G011082P03LogUp - q11EdgeS002G011082P03LogDown) / q11EdgeS002G011082P03LogDown)) + ((q11EdgeS002G011082P03LogK : Rat) * L2.hi))) = q11EdgeS002G011082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G011082P03LogValue : QI := ⟨((78945140817 : Rat) / 68719476736), ((631561126539 : Rat) / 549755813888)⟩
theorem q11EdgeS002G011082P03LogValue_exact : logI q11EdgeS002G011082P03LogArgument = q11EdgeS002G011082P03LogValue := by
  refine q11LogI082_exact q11EdgeS002G011082P03LogArgument q11EdgeS002G011082P03LogK q11EdgeS002G011082P03LogPositive q11EdgeS002G011082P03LogValue q11EdgeS002G011082P03LogK_exact q11EdgeS002G011082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082P03LogArgument = N3.frac (1215235234319185122097607031213726094881) (385249027038643638926068968226126562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (385249027038643638926068968226126562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 385249027038643638926068968226126562499 rfl
  have hInt7 : (0 : Int) * 385249027038643638926068968226126562500 < (1215235234319185122097607031213726094881 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1215235234319185122097607031213726094880 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G011082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G011082P03LogPositive.lo = N3.frac (78945140817) (68719476736) := rfl
  have hBridge10 : q11EdgeS002G011082P03LogPositive.hi = N3.frac (631561126539) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G011082P03LogValue.lo = N3.frac (78945140817) (68719476736) := rfl
  have hBridge12 : q11EdgeS002G011082P03LogValue.hi = N3.frac (631561126539) (549755813888) := rfl
  have hInt13 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (78945140817 : Int) * 68719476736 = (78945140817 : Int) * 68719476736 := rfl
  have hBridge16 : q11EdgeS002G011082P03LogPositive.lo = q11EdgeS002G011082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (631561126539 : Int) * 549755813888 = (631561126539 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G011082P03LogPositive.hi = q11EdgeS002G011082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G011082P03AtanMagnitude : Rat := ((11572717641947612453 : Rat) / 1048018857812500000)
def q11EdgeS002G011082P03AtanReduced : Rat := ((1048018857812500000 : Rat) / 11572717641947612453)
def q11EdgeS002G011082P03AtanRatio : Rat := ((1048018857812500000 : Rat) / 11572717641947612453)
def q11EdgeS002G011082P03AtanDown : Rat := ((24892790007 : Rat) / 274877906944)
def q11EdgeS002G011082P03AtanUp : Rat := ((99571160029 : Rat) / 1099511627776)
def q11EdgeS002G011082P03AtanIndex : Nat := 0
theorem q11EdgeS002G011082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G011082P03AtanArgument = q11EdgeS002G011082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS002G011082P03AtanArgument = N3.frac (11572717641947612453) (1048018857812500000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1048018857812500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1048018857812499999 rfl
  have hInt5 : (0 : Int) * 1048018857812500000 ≤ (11572717641947612453 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11572717641947612453 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G011082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G011082P03AtanMagnitude = N3.frac (11572717641947612453) (1048018857812500000) := rfl
  have hInt8 : (1048018857812500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1048018857812500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (11572717641947612453 : Int) * 1048018857812500000 = (11572717641947612453 : Int) * 1048018857812500000 := rfl
  have hBridge11 : q11EdgeS002G011082P03AtanArgument = q11EdgeS002G011082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G011082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS002G011082P03AtanMagnitude = q11EdgeS002G011082P03AtanReduced := by
  have hBridge1 : q11EdgeS002G011082P03AtanMagnitude = N3.frac (11572717641947612453) (1048018857812500000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1048018857812500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1048018857812499999 rfl
  have hInt5 : (1 : Int) * 1048018857812500000 < (11572717641947612453 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10524698784135112452 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G011082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1048018857812500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11572717641947612453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (11572717641947612453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1048018857812500000 * (11572717641947612453 : Int) = (1048018857812500000 : Int) * 1 * (11572717641947612453 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G011082P03AtanMagnitude) = N3.frac (1048018857812500000) (11572717641947612453) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G011082P03AtanReduced = N3.frac (1048018857812500000) (11572717641947612453) := rfl
  have hInt14 : (11572717641947612453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11572717641947612453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1048018857812500000 : Int) * 11572717641947612453 = (1048018857812500000 : Int) * 11572717641947612453 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G011082P03AtanMagnitude) = q11EdgeS002G011082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G011082P03AtanIndex_exact : atIdx q11EdgeS002G011082P03AtanReduced = q11EdgeS002G011082P03AtanIndex := by
  have hBridge1 : q11EdgeS002G011082P03AtanReduced = N3.frac (1048018857812500000) (11572717641947612453) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (11572717641947612453 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11572717641947612452 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1048018857812500000 : Int) * 8 < (1 : Int) * 11572717641947612453 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3188566779447612452 rfl
  have hBridge13 : q11EdgeS002G011082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G011082P03AtanIndex]
theorem q11EdgeS002G011082P03AtanRatio_exact : (q11EdgeS002G011082P03AtanReduced - (q11EdgeS002G011082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS002G011082P03AtanReduced * ((q11EdgeS002G011082P03AtanIndex : Rat) / 4)) = q11EdgeS002G011082P03AtanRatio := by
  have hBridge1 : q11EdgeS002G011082P03AtanReduced = N3.frac (1048018857812500000) (11572717641947612453) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G011082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G011082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G011082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G011082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (11572717641947612453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11572717641947612453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1048018857812500000 : Int) * 1 - (0 : Int) * 11572717641947612453) * (11572717641947612453 : Int) = (1048018857812500000 : Int) * 11572717641947612453 * 1 := rfl
  have hBridge16 : (q11EdgeS002G011082P03AtanReduced - ((q11EdgeS002G011082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (1048018857812500000) (11572717641947612453) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (11572717641947612453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1048018857812500000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 11572717641947612453 * 1 := rfl
  have hBridge22 : (q11EdgeS002G011082P03AtanReduced * ((q11EdgeS002G011082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G011082P03AtanReduced * ((q11EdgeS002G011082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (11572717641947612453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11572717641947612453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1048018857812500000 : Int) * 1 * (11572717641947612453 : Int) = (1048018857812500000 : Int) * 11572717641947612453 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G011082P03AtanReduced - ((q11EdgeS002G011082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G011082P03AtanReduced * ((q11EdgeS002G011082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1048018857812500000) (11572717641947612453) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G011082P03AtanRatio = N3.frac (1048018857812500000) (11572717641947612453) := rfl
  have hInt35 : (11572717641947612453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (11572717641947612453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1048018857812500000 : Int) * 11572717641947612453 = (1048018857812500000 : Int) * 11572717641947612453 := rfl
  have hBridge38 : ((q11EdgeS002G011082P03AtanReduced - ((q11EdgeS002G011082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G011082P03AtanReduced * ((q11EdgeS002G011082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G011082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G011082P03AtanDown_exact : rdn q11EdgeS002G011082P03AtanRatio = q11EdgeS002G011082P03AtanDown := by
  have hBridge1 : q11EdgeS002G011082P03AtanRatio = N3.frac (1048018857812500000) (11572717641947612453) := rfl
  have hInt2 : 0 < (11572717641947612453 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (99571160028 : Int) * 11572717641947612453 ≤ (1048018857812500000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8141644449811371316 rfl
  have hInt4 : (1048018857812500000 : Int) * 1099511627776 < ((99571160028 : Int)+1) * 11572717641947612453 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3431073192136241136 rfl
  have hBridge5 : (rdn q11EdgeS002G011082P03AtanRatio) = N3.frac (99571160028) 1099511627776 := root129_rdn_cert (99571160028 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G011082P03AtanDown = N3.frac (24892790007) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (99571160028 : Int) * 274877906944 = (24892790007 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G011082P03AtanRatio) = q11EdgeS002G011082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G011082P03AtanUp_exact : rup q11EdgeS002G011082P03AtanRatio = q11EdgeS002G011082P03AtanUp := by
  have hBridge1 : q11EdgeS002G011082P03AtanRatio = N3.frac (1048018857812500000) (11572717641947612453) := rfl
  have hInt2 : 0 < (11572717641947612453 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((99571160029 : Int)-1) * 11572717641947612453 < (1048018857812500000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8141644449811371315 rfl
  have hInt4 : (1048018857812500000 : Int) * 1099511627776 ≤ (99571160029 : Int) * 11572717641947612453 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3431073192136241137 rfl
  have hBridge5 : (rup q11EdgeS002G011082P03AtanRatio) = N3.frac (99571160029) 1099511627776 := root129_rup_cert (99571160029 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G011082P03AtanUp = N3.frac (99571160029) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (99571160029 : Int) * 1099511627776 = (99571160029 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G011082P03AtanRatio) = q11EdgeS002G011082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G011082P03AtanH0 : Rat := ((945531630400217590635124975326342801517184390330954540999577135038015682239915748655073004291894756298623268942749997 : Rat) / (385 * 2 ^ 380))
def q11EdgeS002G011082P03AtanH1 : Rat := ((12486756532856643404544351410936477039252015452682574937005551459394482724122185304698671374761 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS002G011082P03AtanH2 : Rat := ((33021320025426176627834758374819053625941738907445117998102898368968717 : Rat) / (385 * 2 ^ 228))
def q11EdgeS002G011082P03AtanH3 : Rat := ((62401019371120058995768946929994102743174170471 : Rat) / (77 * 2 ^ 152))
def q11EdgeS002G011082P03AtanH4 : Rat := ((825559642036064166070055 : Rat) / (99 * 2 ^ 76))
def q11EdgeS002G011082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G011082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G011082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G011082P03AtanP1 : Rat := ((619650994332599060049 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G011082P03AtanP2 : Rat := ((383967354777378712436279212157478307882401 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G011082P03AtanP3 : Rat := ((237925753179060549164037644879326650783263353324387600229297649 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G011082P03AtanP4 : Rat := ((147430929534737411144487707943710442609055717533778641859878011349528280928845524801 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G011082P03AtanP5 : Rat := ((91355722081579382930072501688794140800593852584386854831647443141305712449326832951868136393532717775249 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G011082P03AtanP6 : Rat := ((56608664025823241016957034623447517565578832890740859187538778170065920904055998516697427055765505964036822142082211836927201 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G011082P03AtanH6_exact : hsum (-q11EdgeS002G011082P03AtanDown ^ 2) 6 0 = q11EdgeS002G011082P03AtanH6 := by
  have hBridge1 : q11EdgeS002G011082P03AtanDown = N3.frac (24892790007) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24892790007 : Int) * (24892790007 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (619650994332599060049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G011082P03AtanDown * q11EdgeS002G011082P03AtanDown) = N3.frac (619650994332599060049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P03AtanDown ^ 2) = (q11EdgeS002G011082P03AtanDown * q11EdgeS002G011082P03AtanDown) := pow_two q11EdgeS002G011082P03AtanDown
  have hBridge8 : (q11EdgeS002G011082P03AtanDown ^ 2) = N3.frac (619650994332599060049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082P03AtanDown ^ 2)) = N3.frac (-619650994332599060049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (619650994332599060049) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G011082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G011082P03AtanH5_exact : hsum (-q11EdgeS002G011082P03AtanDown ^ 2) 5 1 = q11EdgeS002G011082P03AtanH5 := by
  have hBridge1 : q11EdgeS002G011082P03AtanDown = N3.frac (24892790007) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24892790007 : Int) * (24892790007 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (619650994332599060049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G011082P03AtanDown * q11EdgeS002G011082P03AtanDown) = N3.frac (619650994332599060049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P03AtanDown ^ 2) = (q11EdgeS002G011082P03AtanDown * q11EdgeS002G011082P03AtanDown) := pow_two q11EdgeS002G011082P03AtanDown
  have hBridge8 : (q11EdgeS002G011082P03AtanDown ^ 2) = N3.frac (619650994332599060049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082P03AtanDown ^ 2)) = N3.frac (-619650994332599060049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (619650994332599060049) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G011082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-619650994332599060049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G011082P03AtanDown ^ 2)) * q11EdgeS002G011082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G011082P03AtanDown ^ 2)) * q11EdgeS002G011082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G011082P03AtanDown ^ 2)) * q11EdgeS002G011082P03AtanH6)) = q11EdgeS002G011082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G011082P03AtanDown ^ 2) 5 0 q11EdgeS002G011082P03AtanH6 q11EdgeS002G011082P03AtanH5 q11EdgeS002G011082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b0e22b60359a37ea : q11EdgeS002G011082P03AtanH4 = N3.frac (825559642036064166070055) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G011082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P03AtanH4_exact : hsum (-q11EdgeS002G011082P03AtanDown ^ 2) 4 2 = q11EdgeS002G011082P03AtanH4 := by
  have hBridge1 : q11EdgeS002G011082P03AtanDown = N3.frac (24892790007) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24892790007 : Int) * (24892790007 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (619650994332599060049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G011082P03AtanDown * q11EdgeS002G011082P03AtanDown) = N3.frac (619650994332599060049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P03AtanDown ^ 2) = (q11EdgeS002G011082P03AtanDown * q11EdgeS002G011082P03AtanDown) := pow_two q11EdgeS002G011082P03AtanDown
  have hBridge8 : (q11EdgeS002G011082P03AtanDown ^ 2) = N3.frac (619650994332599060049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082P03AtanDown ^ 2)) = N3.frac (-619650994332599060049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (619650994332599060049) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082P03AtanH4 = N3.frac (825559642036064166070055) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b0e22b60359a37ea
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G011082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-619650994332599060049 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-619650994332599060049 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G011082P03AtanDown ^ 2)) * q11EdgeS002G011082P03AtanH5) = N3.frac (-619650994332599060049) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-619650994332599060049 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (825559642036064166070055 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G011082P03AtanDown ^ 2)) * q11EdgeS002G011082P03AtanH5)) = N3.frac (825559642036064166070055) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (825559642036064166070055 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (825559642036064166070055 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G011082P03AtanDown ^ 2)) * q11EdgeS002G011082P03AtanH5)) = q11EdgeS002G011082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G011082P03AtanDown ^ 2) 4 1 q11EdgeS002G011082P03AtanH5 q11EdgeS002G011082P03AtanH4 q11EdgeS002G011082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_79a77c643cbe3a2a : q11EdgeS002G011082P03AtanH3 = N3.frac (62401019371120058995768946929994102743174170471) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G011082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P03AtanH3_exact : hsum (-q11EdgeS002G011082P03AtanDown ^ 2) 3 3 = q11EdgeS002G011082P03AtanH3 := by
  have hBridge1 : q11EdgeS002G011082P03AtanDown = N3.frac (24892790007) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24892790007 : Int) * (24892790007 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (619650994332599060049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G011082P03AtanDown * q11EdgeS002G011082P03AtanDown) = N3.frac (619650994332599060049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P03AtanDown ^ 2) = (q11EdgeS002G011082P03AtanDown * q11EdgeS002G011082P03AtanDown) := pow_two q11EdgeS002G011082P03AtanDown
  have hBridge8 : (q11EdgeS002G011082P03AtanDown ^ 2) = N3.frac (619650994332599060049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082P03AtanDown ^ 2)) = N3.frac (-619650994332599060049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (619650994332599060049) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082P03AtanH3 = N3.frac (62401019371120058995768946929994102743174170471) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_79a77c643cbe3a2a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G011082P03AtanH4 = N3.frac (825559642036064166070055) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b0e22b60359a37ea
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-619650994332599060049 : Int) * (825559642036064166070055 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-56839872563167967256519389397669036809525855 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G011082P03AtanDown ^ 2)) * q11EdgeS002G011082P03AtanH4) = N3.frac (-56839872563167967256519389397669036809525855) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-56839872563167967256519389397669036809525855 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62401019371120058995768946929994102743174170471 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G011082P03AtanDown ^ 2)) * q11EdgeS002G011082P03AtanH4)) = N3.frac (62401019371120058995768946929994102743174170471) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62401019371120058995768946929994102743174170471 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62401019371120058995768946929994102743174170471 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G011082P03AtanDown ^ 2)) * q11EdgeS002G011082P03AtanH4)) = q11EdgeS002G011082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G011082P03AtanDown ^ 2) 3 2 q11EdgeS002G011082P03AtanH4 q11EdgeS002G011082P03AtanH3 q11EdgeS002G011082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_93677993816a33b1 : q11EdgeS002G011082P03AtanH2 = N3.frac (33021320025426176627834758374819053625941738907445117998102898368968717) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G011082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P03AtanH2_exact : hsum (-q11EdgeS002G011082P03AtanDown ^ 2) 2 4 = q11EdgeS002G011082P03AtanH2 := by
  have hBridge1 : q11EdgeS002G011082P03AtanDown = N3.frac (24892790007) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24892790007 : Int) * (24892790007 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (619650994332599060049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G011082P03AtanDown * q11EdgeS002G011082P03AtanDown) = N3.frac (619650994332599060049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P03AtanDown ^ 2) = (q11EdgeS002G011082P03AtanDown * q11EdgeS002G011082P03AtanDown) := pow_two q11EdgeS002G011082P03AtanDown
  have hBridge8 : (q11EdgeS002G011082P03AtanDown ^ 2) = N3.frac (619650994332599060049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082P03AtanDown ^ 2)) = N3.frac (-619650994332599060049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (619650994332599060049) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082P03AtanH2 = N3.frac (33021320025426176627834758374819053625941738907445117998102898368968717) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_93677993816a33b1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G011082P03AtanH3 = N3.frac (62401019371120058995768946929994102743174170471) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_79a77c643cbe3a2a
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-619650994332599060049 : Int) * (62401019371120058995768946929994102743174170471 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-38666853700682319839000842477826272795844604224973459723349891613079 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G011082P03AtanDown ^ 2)) * q11EdgeS002G011082P03AtanH3) = N3.frac (-38666853700682319839000842477826272795844604224973459723349891613079) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-38666853700682319839000842477826272795844604224973459723349891613079 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33021320025426176627834758374819053625941738907445117998102898368968717 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G011082P03AtanDown ^ 2)) * q11EdgeS002G011082P03AtanH3)) = N3.frac (33021320025426176627834758374819053625941738907445117998102898368968717) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33021320025426176627834758374819053625941738907445117998102898368968717 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33021320025426176627834758374819053625941738907445117998102898368968717 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G011082P03AtanDown ^ 2)) * q11EdgeS002G011082P03AtanH3)) = q11EdgeS002G011082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G011082P03AtanDown ^ 2) 2 3 q11EdgeS002G011082P03AtanH3 q11EdgeS002G011082P03AtanH2 q11EdgeS002G011082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_dc47066d8d58cabc : q11EdgeS002G011082P03AtanH1 = N3.frac (12486756532856643404544351410936477039252015452682574937005551459394482724122185304698671374761) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G011082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P03AtanH1_exact : hsum (-q11EdgeS002G011082P03AtanDown ^ 2) 1 5 = q11EdgeS002G011082P03AtanH1 := by
  have hBridge1 : q11EdgeS002G011082P03AtanDown = N3.frac (24892790007) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24892790007 : Int) * (24892790007 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (619650994332599060049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G011082P03AtanDown * q11EdgeS002G011082P03AtanDown) = N3.frac (619650994332599060049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P03AtanDown ^ 2) = (q11EdgeS002G011082P03AtanDown * q11EdgeS002G011082P03AtanDown) := pow_two q11EdgeS002G011082P03AtanDown
  have hBridge8 : (q11EdgeS002G011082P03AtanDown ^ 2) = N3.frac (619650994332599060049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082P03AtanDown ^ 2)) = N3.frac (-619650994332599060049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (619650994332599060049) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082P03AtanH1 = N3.frac (12486756532856643404544351410936477039252015452682574937005551459394482724122185304698671374761) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_dc47066d8d58cabc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G011082P03AtanH2 = N3.frac (33021320025426176627834758374819053625941738907445117998102898368968717) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_93677993816a33b1
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-619650994332599060049 : Int) * (33021320025426176627834758374819053625941738907445117998102898368968717 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-20461693787930295623091343221764144275009950766530788971024569542835360806656268463685487133 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G011082P03AtanDown ^ 2)) * q11EdgeS002G011082P03AtanH2) = N3.frac (-20461693787930295623091343221764144275009950766530788971024569542835360806656268463685487133) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-20461693787930295623091343221764144275009950766530788971024569542835360806656268463685487133 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12486756532856643404544351410936477039252015452682574937005551459394482724122185304698671374761 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G011082P03AtanDown ^ 2)) * q11EdgeS002G011082P03AtanH2)) = N3.frac (12486756532856643404544351410936477039252015452682574937005551459394482724122185304698671374761) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12486756532856643404544351410936477039252015452682574937005551459394482724122185304698671374761 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12486756532856643404544351410936477039252015452682574937005551459394482724122185304698671374761 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G011082P03AtanDown ^ 2)) * q11EdgeS002G011082P03AtanH2)) = q11EdgeS002G011082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G011082P03AtanDown ^ 2) 1 4 q11EdgeS002G011082P03AtanH2 q11EdgeS002G011082P03AtanH1 q11EdgeS002G011082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_75a2dc333aa13f89 : q11EdgeS002G011082P03AtanH0 = N3.frac (945531630400217590635124975326342801517184390330954540999577135038015682239915748655073004291894756298623268942749997) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G011082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P03AtanH0_exact : hsum (-q11EdgeS002G011082P03AtanDown ^ 2) 0 6 = q11EdgeS002G011082P03AtanH0 := by
  have hBridge1 : q11EdgeS002G011082P03AtanDown = N3.frac (24892790007) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24892790007 : Int) * (24892790007 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (619650994332599060049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G011082P03AtanDown * q11EdgeS002G011082P03AtanDown) = N3.frac (619650994332599060049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P03AtanDown ^ 2) = (q11EdgeS002G011082P03AtanDown * q11EdgeS002G011082P03AtanDown) := pow_two q11EdgeS002G011082P03AtanDown
  have hBridge8 : (q11EdgeS002G011082P03AtanDown ^ 2) = N3.frac (619650994332599060049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082P03AtanDown ^ 2)) = N3.frac (-619650994332599060049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (619650994332599060049) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082P03AtanH0 = N3.frac (945531630400217590635124975326342801517184390330954540999577135038015682239915748655073004291894756298623268942749997) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_75a2dc333aa13f89
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G011082P03AtanH1 = N3.frac (12486756532856643404544351410936477039252015452682574937005551459394482724122185304698671374761) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_dc47066d8d58cabc
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-619650994332599060049 : Int) * (12486756532856643404544351410936477039252015452682574937005551459394482724122185304698671374761 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-2579143700524565410339427083362905667546835864620269447928675001646997886735881682082777466273526308286217074007763 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G011082P03AtanDown ^ 2)) * q11EdgeS002G011082P03AtanH1) = N3.frac (-2579143700524565410339427083362905667546835864620269447928675001646997886735881682082777466273526308286217074007763) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-2579143700524565410339427083362905667546835864620269447928675001646997886735881682082777466273526308286217074007763 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (945531630400217590635124975326342801517184390330954540999577135038015682239915748655073004291894756298623268942749997 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G011082P03AtanDown ^ 2)) * q11EdgeS002G011082P03AtanH1)) = N3.frac (945531630400217590635124975326342801517184390330954540999577135038015682239915748655073004291894756298623268942749997) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (945531630400217590635124975326342801517184390330954540999577135038015682239915748655073004291894756298623268942749997 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (945531630400217590635124975326342801517184390330954540999577135038015682239915748655073004291894756298623268942749997 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G011082P03AtanDown ^ 2)) * q11EdgeS002G011082P03AtanH1)) = q11EdgeS002G011082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G011082P03AtanDown ^ 2) 0 5 q11EdgeS002G011082P03AtanH1 q11EdgeS002G011082P03AtanH0 q11EdgeS002G011082P03AtanH1_exact hBridge33
theorem q11EdgeS002G011082P03AtanP0_exact : (q11EdgeS002G011082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G011082P03AtanP0 := by
  have hBridge1 : q11EdgeS002G011082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G011082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1a973bfc84a4d01e : q11EdgeS002G011082P03AtanP1 = N3.frac (619650994332599060049) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G011082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P03AtanP1_exact : (q11EdgeS002G011082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G011082P03AtanP1 := by
  have hBridge1 : q11EdgeS002G011082P03AtanP1 = N3.frac (619650994332599060049) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_1a973bfc84a4d01e
  have hBridge2 : q11EdgeS002G011082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G011082P03AtanDown = N3.frac (24892790007) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24892790007 : Int) * (24892790007 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (619650994332599060049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G011082P03AtanDown * q11EdgeS002G011082P03AtanDown) = N3.frac (619650994332599060049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P03AtanDown ^ 2) = (q11EdgeS002G011082P03AtanDown * q11EdgeS002G011082P03AtanDown) := pow_two q11EdgeS002G011082P03AtanDown
  have hBridge10 : (q11EdgeS002G011082P03AtanDown ^ 2) = N3.frac (619650994332599060049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (619650994332599060049 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (619650994332599060049 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082P03AtanP0 * (q11EdgeS002G011082P03AtanDown ^ 2)) = N3.frac (619650994332599060049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (619650994332599060049 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (619650994332599060049 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G011082P03AtanP0 * (q11EdgeS002G011082P03AtanDown ^ 2)) = q11EdgeS002G011082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P03AtanDown ^ 2) 0 q11EdgeS002G011082P03AtanP0 q11EdgeS002G011082P03AtanP1 q11EdgeS002G011082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_fefabdd81f01b4a3 : q11EdgeS002G011082P03AtanP2 = N3.frac (383967354777378712436279212157478307882401) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G011082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P03AtanP2_exact : (q11EdgeS002G011082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G011082P03AtanP2 := by
  have hBridge1 : q11EdgeS002G011082P03AtanP2 = N3.frac (383967354777378712436279212157478307882401) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_fefabdd81f01b4a3
  have hBridge2 : q11EdgeS002G011082P03AtanP1 = N3.frac (619650994332599060049) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_1a973bfc84a4d01e
  have hBridge3 : q11EdgeS002G011082P03AtanDown = N3.frac (24892790007) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24892790007 : Int) * (24892790007 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (619650994332599060049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G011082P03AtanDown * q11EdgeS002G011082P03AtanDown) = N3.frac (619650994332599060049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P03AtanDown ^ 2) = (q11EdgeS002G011082P03AtanDown * q11EdgeS002G011082P03AtanDown) := pow_two q11EdgeS002G011082P03AtanDown
  have hBridge10 : (q11EdgeS002G011082P03AtanDown ^ 2) = N3.frac (619650994332599060049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (619650994332599060049 : Int) * (619650994332599060049 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (383967354777378712436279212157478307882401 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082P03AtanP1 * (q11EdgeS002G011082P03AtanDown ^ 2)) = N3.frac (383967354777378712436279212157478307882401) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (383967354777378712436279212157478307882401 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (383967354777378712436279212157478307882401 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G011082P03AtanP1 * (q11EdgeS002G011082P03AtanDown ^ 2)) = q11EdgeS002G011082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P03AtanDown ^ 2) 1 q11EdgeS002G011082P03AtanP1 q11EdgeS002G011082P03AtanP2 q11EdgeS002G011082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_54ba80715ad9a906 : q11EdgeS002G011082P03AtanP3 = N3.frac (237925753179060549164037644879326650783263353324387600229297649) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G011082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P03AtanP3_exact : (q11EdgeS002G011082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G011082P03AtanP3 := by
  have hBridge1 : q11EdgeS002G011082P03AtanP3 = N3.frac (237925753179060549164037644879326650783263353324387600229297649) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_54ba80715ad9a906
  have hBridge2 : q11EdgeS002G011082P03AtanP2 = N3.frac (383967354777378712436279212157478307882401) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_fefabdd81f01b4a3
  have hBridge3 : q11EdgeS002G011082P03AtanDown = N3.frac (24892790007) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24892790007 : Int) * (24892790007 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (619650994332599060049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G011082P03AtanDown * q11EdgeS002G011082P03AtanDown) = N3.frac (619650994332599060049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P03AtanDown ^ 2) = (q11EdgeS002G011082P03AtanDown * q11EdgeS002G011082P03AtanDown) := pow_two q11EdgeS002G011082P03AtanDown
  have hBridge10 : (q11EdgeS002G011082P03AtanDown ^ 2) = N3.frac (619650994332599060049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (383967354777378712436279212157478307882401 : Int) * (619650994332599060049 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (237925753179060549164037644879326650783263353324387600229297649 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082P03AtanP2 * (q11EdgeS002G011082P03AtanDown ^ 2)) = N3.frac (237925753179060549164037644879326650783263353324387600229297649) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (237925753179060549164037644879326650783263353324387600229297649 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (237925753179060549164037644879326650783263353324387600229297649 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G011082P03AtanP2 * (q11EdgeS002G011082P03AtanDown ^ 2)) = q11EdgeS002G011082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P03AtanDown ^ 2) 2 q11EdgeS002G011082P03AtanP2 q11EdgeS002G011082P03AtanP3 q11EdgeS002G011082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6fd68d0f803e89db : q11EdgeS002G011082P03AtanP4 = N3.frac (147430929534737411144487707943710442609055717533778641859878011349528280928845524801) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G011082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P03AtanP4_exact : (q11EdgeS002G011082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G011082P03AtanP4 := by
  have hBridge1 : q11EdgeS002G011082P03AtanP4 = N3.frac (147430929534737411144487707943710442609055717533778641859878011349528280928845524801) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_6fd68d0f803e89db
  have hBridge2 : q11EdgeS002G011082P03AtanP3 = N3.frac (237925753179060549164037644879326650783263353324387600229297649) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_54ba80715ad9a906
  have hBridge3 : q11EdgeS002G011082P03AtanDown = N3.frac (24892790007) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24892790007 : Int) * (24892790007 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (619650994332599060049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G011082P03AtanDown * q11EdgeS002G011082P03AtanDown) = N3.frac (619650994332599060049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P03AtanDown ^ 2) = (q11EdgeS002G011082P03AtanDown * q11EdgeS002G011082P03AtanDown) := pow_two q11EdgeS002G011082P03AtanDown
  have hBridge10 : (q11EdgeS002G011082P03AtanDown ^ 2) = N3.frac (619650994332599060049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (237925753179060549164037644879326650783263353324387600229297649 : Int) * (619650994332599060049 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (147430929534737411144487707943710442609055717533778641859878011349528280928845524801 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082P03AtanP3 * (q11EdgeS002G011082P03AtanDown ^ 2)) = N3.frac (147430929534737411144487707943710442609055717533778641859878011349528280928845524801) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (147430929534737411144487707943710442609055717533778641859878011349528280928845524801 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (147430929534737411144487707943710442609055717533778641859878011349528280928845524801 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G011082P03AtanP3 * (q11EdgeS002G011082P03AtanDown ^ 2)) = q11EdgeS002G011082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P03AtanDown ^ 2) 3 q11EdgeS002G011082P03AtanP3 q11EdgeS002G011082P03AtanP4 q11EdgeS002G011082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0d8b0e09fee7e752 : q11EdgeS002G011082P03AtanP5 = N3.frac (91355722081579382930072501688794140800593852584386854831647443141305712449326832951868136393532717775249) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G011082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P03AtanP5_exact : (q11EdgeS002G011082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G011082P03AtanP5 := by
  have hBridge1 : q11EdgeS002G011082P03AtanP5 = N3.frac (91355722081579382930072501688794140800593852584386854831647443141305712449326832951868136393532717775249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_0d8b0e09fee7e752
  have hBridge2 : q11EdgeS002G011082P03AtanP4 = N3.frac (147430929534737411144487707943710442609055717533778641859878011349528280928845524801) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_6fd68d0f803e89db
  have hBridge3 : q11EdgeS002G011082P03AtanDown = N3.frac (24892790007) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24892790007 : Int) * (24892790007 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (619650994332599060049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G011082P03AtanDown * q11EdgeS002G011082P03AtanDown) = N3.frac (619650994332599060049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P03AtanDown ^ 2) = (q11EdgeS002G011082P03AtanDown * q11EdgeS002G011082P03AtanDown) := pow_two q11EdgeS002G011082P03AtanDown
  have hBridge10 : (q11EdgeS002G011082P03AtanDown ^ 2) = N3.frac (619650994332599060049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (147430929534737411144487707943710442609055717533778641859878011349528280928845524801 : Int) * (619650994332599060049 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (91355722081579382930072501688794140800593852584386854831647443141305712449326832951868136393532717775249 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082P03AtanP4 * (q11EdgeS002G011082P03AtanDown ^ 2)) = N3.frac (91355722081579382930072501688794140800593852584386854831647443141305712449326832951868136393532717775249) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (91355722081579382930072501688794140800593852584386854831647443141305712449326832951868136393532717775249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (91355722081579382930072501688794140800593852584386854831647443141305712449326832951868136393532717775249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G011082P03AtanP4 * (q11EdgeS002G011082P03AtanDown ^ 2)) = q11EdgeS002G011082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P03AtanDown ^ 2) 4 q11EdgeS002G011082P03AtanP4 q11EdgeS002G011082P03AtanP5 q11EdgeS002G011082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b56d69e5708afab9 : q11EdgeS002G011082P03AtanP6 = N3.frac (56608664025823241016957034623447517565578832890740859187538778170065920904055998516697427055765505964036822142082211836927201) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G011082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P03AtanP6_exact : (q11EdgeS002G011082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G011082P03AtanP6 := by
  have hBridge1 : q11EdgeS002G011082P03AtanP6 = N3.frac (56608664025823241016957034623447517565578832890740859187538778170065920904055998516697427055765505964036822142082211836927201) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_b56d69e5708afab9
  have hBridge2 : q11EdgeS002G011082P03AtanP5 = N3.frac (91355722081579382930072501688794140800593852584386854831647443141305712449326832951868136393532717775249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_0d8b0e09fee7e752
  have hBridge3 : q11EdgeS002G011082P03AtanDown = N3.frac (24892790007) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24892790007 : Int) * (24892790007 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (619650994332599060049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G011082P03AtanDown * q11EdgeS002G011082P03AtanDown) = N3.frac (619650994332599060049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P03AtanDown ^ 2) = (q11EdgeS002G011082P03AtanDown * q11EdgeS002G011082P03AtanDown) := pow_two q11EdgeS002G011082P03AtanDown
  have hBridge10 : (q11EdgeS002G011082P03AtanDown ^ 2) = N3.frac (619650994332599060049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (91355722081579382930072501688794140800593852584386854831647443141305712449326832951868136393532717775249 : Int) * (619650994332599060049 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (56608664025823241016957034623447517565578832890740859187538778170065920904055998516697427055765505964036822142082211836927201 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082P03AtanP5 * (q11EdgeS002G011082P03AtanDown ^ 2)) = N3.frac (56608664025823241016957034623447517565578832890740859187538778170065920904055998516697427055765505964036822142082211836927201) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (56608664025823241016957034623447517565578832890740859187538778170065920904055998516697427055765505964036822142082211836927201 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (56608664025823241016957034623447517565578832890740859187538778170065920904055998516697427055765505964036822142082211836927201 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G011082P03AtanP5 * (q11EdgeS002G011082P03AtanDown ^ 2)) = q11EdgeS002G011082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P03AtanDown ^ 2) 5 q11EdgeS002G011082P03AtanP5 q11EdgeS002G011082P03AtanP6 q11EdgeS002G011082P03AtanP5_exact hBridge19
def q11EdgeS002G011082P03AtanSeries : QI := ⟨((23119192435380452319873652933593839999323513486850527301013012564748678051574825002103486284989467940990114548929680042918654943785671785880311059459177 : Rat) / (5005 * 2 ^ 494)), ((23119192435614358343681373890310829552119746737972007657927060370694500814942208120032826945714859994806586699934423087364424940422421362751821151982487 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS002G011082P03AtanShifted : QI := ⟨((23119192435380452319873652933593839999323513486850527301013012564748678051574825002103486284989467940990114548929680042918654943785671785880311059459177 : Rat) / (5005 * 2 ^ 494)), ((23119192435614358343681373890310829552119746737972007657927060370694500814942208120032826945714859994806586699934423087364424940422421362751821151982487 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS002G011082P03AtanPositive : QI := ⟨((7228622004114624490134226445285311895849749578974226751854414293938416211884561666149137786900570464063292553716775551298604521119396098756988470297529860649997962757 : Rat) / (95462799072265625 * 2 ^ 494)), ((7228622004119085893505802140916961473966893388839607698140949713993436172649307106046342290478950831872888630838498042794580438415520844273998654754400601886553403899 : Rat) / (95462799072265625 * 2 ^ 494))⟩
def q11EdgeS002G011082P03AtanValue : QI := ⟨((813904264681 : Rat) / 549755813888), ((406952132341 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_88a9686db88ae16b : q11EdgeS002G011082P03AtanSeries.lo = N3.frac (23119192435380452319873652933593839999323513486850527301013012564748678051574825002103486284989467940990114548929680042918654943785671785880311059459177) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G011082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_298c2aa3fa3b836b : q11EdgeS002G011082P03AtanSeries.hi = N3.frac (23119192435614358343681373890310829552119746737972007657927060370694500814942208120032826945714859994806586699934423087364424940422421362751821151982487) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G011082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P03AtanSeries_exact : atser q11EdgeS002G011082P03AtanRatio = q11EdgeS002G011082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G011082P03AtanRatio q11EdgeS002G011082P03AtanDown q11EdgeS002G011082P03AtanUp q11EdgeS002G011082P03AtanH0 q11EdgeS002G011082P03AtanP6 q11EdgeS002G011082P03AtanSeries
    q11EdgeS002G011082P03AtanDown_exact q11EdgeS002G011082P03AtanUp_exact q11EdgeS002G011082P03AtanH0_exact q11EdgeS002G011082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082P03AtanDown = N3.frac (24892790007) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G011082P03AtanUp = N3.frac (99571160029) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G011082P03AtanH0 = N3.frac (945531630400217590635124975326342801517184390330954540999577135038015682239915748655073004291894756298623268942749997) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_75a2dc333aa13f89
  have hBridge7 : q11EdgeS002G011082P03AtanP6 = N3.frac (56608664025823241016957034623447517565578832890740859187538778170065920904055998516697427055765505964036822142082211836927201) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_b56d69e5708afab9
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (24892790007 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24892790007 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G011082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (24892790007 : Int) * (945531630400217590635124975326342801517184390330954540999577135038015682239915748655073004291894756298623268942749997 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (23536920320528953850787655768999707653463352030406772620965545498300006339971062124642924971092745900686069616995760580420879979 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G011082P03AtanDown * q11EdgeS002G011082P03AtanH0) = N3.frac (23536920320528953850787655768999707653463352030406772620965545498300006339971062124642924971092745900686069616995760580420879979) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (24892790007 : Int) * (56608664025823241016957034623447517565578832890740859187538778170065920904055998516697427055765505964036822142082211836927201 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (1409147586171633163935260589022907373145397738553356982410159436156806702411737565644852534856371018596874707598460416986718542639280407 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G011082P03AtanDown * q11EdgeS002G011082P03AtanP6) = N3.frac (1409147586171633163935260589022907373145397738553356982410159436156806702411737565644852534856371018596874707598460416986718542639280407) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1409147586171633163935260589022907373145397738553356982410159436156806702411737565644852534856371018596874707598460416986718542639280407 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (1409147586171633163935260589022907373145397738553356982410159436156806702411737565644852534856371018596874707598460416986718542639280407 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G011082P03AtanDown * q11EdgeS002G011082P03AtanP6) / (13 : Rat)) = N3.frac (1409147586171633163935260589022907373145397738553356982410159436156806702411737565644852534856371018596874707598460416986718542639280407) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((23536920320528953850787655768999707653463352030406772620965545498300006339971062124642924971092745900686069616995760580420879979 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (1409147586171633163935260589022907373145397738553356982410159436156806702411737565644852534856371018596874707598460416986718542639280407 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (23119192435380452319873652933593839999323513486850527301013012564748678051574825002103486284989467940990114548929680042918654943785671785880311059459177 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G011082P03AtanDown * q11EdgeS002G011082P03AtanH0) - ((q11EdgeS002G011082P03AtanDown * q11EdgeS002G011082P03AtanP6) / (13 : Rat))) = N3.frac (23119192435380452319873652933593839999323513486850527301013012564748678051574825002103486284989467940990114548929680042918654943785671785880311059459177) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((23536920320528953850787655768999707653463352030406772620965545498300006339971062124642924971092745900686069616995760580420879979 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (1409147586171633163935260589022907373145397738553356982410159436156806702411737565644852534856371018596874707598460416986718542639280407 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (23119192435381537363515005091130070149977061125527849257271698649625133874340665743264343322915014477441953954613999636443505758306751559158143305372567 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G011082P03AtanDown * q11EdgeS002G011082P03AtanH0) + ((q11EdgeS002G011082P03AtanDown * q11EdgeS002G011082P03AtanP6) / (13 : Rat))) = N3.frac (23119192435381537363515005091130070149977061125527849257271698649625133874340665743264343322915014477441953954613999636443505758306751559158143305372567) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((99571160029 : Int) * 274877906944 - (24892790007 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS002G011082P03AtanUp - q11EdgeS002G011082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((23119192435381537363515005091130070149977061125527849257271698649625133874340665743264343322915014477441953954613999636443505758306751559158143305372567 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 494 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (23119192435614358343681373890310829552119746737972007657927060370694500814942208120032826945714859994806586699934423087364424940422421362751821151982487 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G011082P03AtanDown * q11EdgeS002G011082P03AtanH0) + ((q11EdgeS002G011082P03AtanDown * q11EdgeS002G011082P03AtanP6) / (13 : Rat))) + (q11EdgeS002G011082P03AtanUp - q11EdgeS002G011082P03AtanDown)) = N3.frac (23119192435614358343681373890310829552119746737972007657927060370694500814942208120032826945714859994806586699934423087364424940422421362751821151982487) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G011082P03AtanSeries.lo = N3.frac (23119192435380452319873652933593839999323513486850527301013012564748678051574825002103486284989467940990114548929680042918654943785671785880311059459177) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_88a9686db88ae16b
  have hBridge52 : q11EdgeS002G011082P03AtanSeries.hi = N3.frac (23119192435614358343681373890310829552119746737972007657927060370694500814942208120032826945714859994806586699934423087364424940422421362751821151982487) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_298c2aa3fa3b836b
  have hInt53 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (23119192435380452319873652933593839999323513486850527301013012564748678051574825002103486284989467940990114548929680042918654943785671785880311059459177 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (23119192435380452319873652933593839999323513486850527301013012564748678051574825002103486284989467940990114548929680042918654943785671785880311059459177 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G011082P03AtanDown * q11EdgeS002G011082P03AtanH0) - ((q11EdgeS002G011082P03AtanDown * q11EdgeS002G011082P03AtanP6) / (13 : Rat))) = q11EdgeS002G011082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (23119192435614358343681373890310829552119746737972007657927060370694500814942208120032826945714859994806586699934423087364424940422421362751821151982487 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (23119192435614358343681373890310829552119746737972007657927060370694500814942208120032826945714859994806586699934423087364424940422421362751821151982487 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G011082P03AtanDown * q11EdgeS002G011082P03AtanH0) + ((q11EdgeS002G011082P03AtanDown * q11EdgeS002G011082P03AtanP6) / (13 : Rat))) + (q11EdgeS002G011082P03AtanUp - q11EdgeS002G011082P03AtanDown)) = q11EdgeS002G011082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_3a33050b3bfa01f8 : q11EdgeS002G011082P03AtanShifted.lo = N3.frac (23119192435380452319873652933593839999323513486850527301013012564748678051574825002103486284989467940990114548929680042918654943785671785880311059459177) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G011082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bdeaf741e9af2272 : q11EdgeS002G011082P03AtanShifted.hi = N3.frac (23119192435614358343681373890310829552119746737972007657927060370694500814942208120032826945714859994806586699934423087364424940422421362751821151982487) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G011082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P03AtanShifted_exact : atanS q11EdgeS002G011082P03AtanReduced = q11EdgeS002G011082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G011082P03AtanReduced q11EdgeS002G011082P03AtanRatio q11EdgeS002G011082P03AtanIndex q11EdgeS002G011082P03AtanSeries q11EdgeS002G011082P03AtanShifted
    q11EdgeS002G011082P03AtanIndex_exact q11EdgeS002G011082P03AtanRatio_exact q11EdgeS002G011082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082P03AtanSeries.lo = N3.frac (23119192435380452319873652933593839999323513486850527301013012564748678051574825002103486284989467940990114548929680042918654943785671785880311059459177) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_88a9686db88ae16b
  have hBridge5 : q11EdgeS002G011082P03AtanSeries.hi = N3.frac (23119192435614358343681373890310829552119746737972007657927060370694500814942208120032826945714859994806586699934423087364424940422421362751821151982487) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_298c2aa3fa3b836b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (23119192435380452319873652933593839999323513486850527301013012564748678051574825002103486284989467940990114548929680042918654943785671785880311059459177 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (23119192435380452319873652933593839999323513486850527301013012564748678051574825002103486284989467940990114548929680042918654943785671785880311059459177 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G011082P03AtanSeries.lo) = N3.frac (23119192435380452319873652933593839999323513486850527301013012564748678051574825002103486284989467940990114548929680042918654943785671785880311059459177) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (23119192435614358343681373890310829552119746737972007657927060370694500814942208120032826945714859994806586699934423087364424940422421362751821151982487 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (23119192435614358343681373890310829552119746737972007657927060370694500814942208120032826945714859994806586699934423087364424940422421362751821151982487 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G011082P03AtanSeries.hi) = N3.frac (23119192435614358343681373890310829552119746737972007657927060370694500814942208120032826945714859994806586699934423087364424940422421362751821151982487) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G011082P03AtanShifted.lo = N3.frac (23119192435380452319873652933593839999323513486850527301013012564748678051574825002103486284989467940990114548929680042918654943785671785880311059459177) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3a33050b3bfa01f8
  have hBridge17 : q11EdgeS002G011082P03AtanShifted.hi = N3.frac (23119192435614358343681373890310829552119746737972007657927060370694500814942208120032826945714859994806586699934423087364424940422421362751821151982487) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bdeaf741e9af2272
  have hInt18 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (23119192435380452319873652933593839999323513486850527301013012564748678051574825002103486284989467940990114548929680042918654943785671785880311059459177 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (23119192435380452319873652933593839999323513486850527301013012564748678051574825002103486284989467940990114548929680042918654943785671785880311059459177 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G011082P03AtanSeries.lo) = q11EdgeS002G011082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (23119192435614358343681373890310829552119746737972007657927060370694500814942208120032826945714859994806586699934423087364424940422421362751821151982487 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (23119192435614358343681373890310829552119746737972007657927060370694500814942208120032826945714859994806586699934423087364424940422421362751821151982487 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G011082P03AtanSeries.hi) = q11EdgeS002G011082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G011082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_e26ab7b55b4ce2d2 : q11EdgeS002G011082P03AtanPositive.lo = N3.frac (7228622004114624490134226445285311895849749578974226751854414293938416211884561666149137786900570464063292553716775551298604521119396098756988470297529860649997962757) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G011082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8a34aae9e62761ac : q11EdgeS002G011082P03AtanPositive.hi = N3.frac (7228622004119085893505802140916961473966893388839607698140949713993436172649307106046342290478950831872888630838498042794580438415520844273998654754400601886553403899) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G011082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P03AtanPositive_exact : atanP q11EdgeS002G011082P03AtanMagnitude = q11EdgeS002G011082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G011082P03AtanMagnitude q11EdgeS002G011082P03AtanReduced q11EdgeS002G011082P03AtanShifted q11EdgeS002G011082P03AtanPositive
    q11EdgeS002G011082P03AtanReduced_exact q11EdgeS002G011082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082P03AtanMagnitude = N3.frac (11572717641947612453) (1048018857812500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1048018857812500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1048018857812499999 rfl
  have hInt7 : (1 : Int) * 1048018857812500000 < (11572717641947612453 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10524698784135112452 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G011082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G011082P03AtanShifted.lo = N3.frac (23119192435380452319873652933593839999323513486850527301013012564748678051574825002103486284989467940990114548929680042918654943785671785880311059459177) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3a33050b3bfa01f8
  have hBridge24 : q11EdgeS002G011082P03AtanShifted.hi = N3.frac (23119192435614358343681373890310829552119746737972007657927060370694500814942208120032826945714859994806586699934423087364424940422421362751821151982487) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bdeaf741e9af2272
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (23119192435614358343681373890310829552119746737972007657927060370694500814942208120032826945714859994806586699934423087364424940422421362751821151982487 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7228622004114624490134226445285311895849749578974226751854414293938416211884561666149137786900570464063292553716775551298604521119396098756988470297529860649997962757 : Int) * 100000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G011082P03AtanShifted.hi) = N3.frac (7228622004114624490134226445285311895849749578974226751854414293938416211884561666149137786900570464063292553716775551298604521119396098756988470297529860649997962757) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (23119192435380452319873652933593839999323513486850527301013012564748678051574825002103486284989467940990114548929680042918654943785671785880311059459177 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7228622004119085893505802140916961473966893388839607698140949713993436172649307106046342290478950831872888630838498042794580438415520844273998654754400601886553403899 : Int) * 200000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G011082P03AtanShifted.lo) = N3.frac (7228622004119085893505802140916961473966893388839607698140949713993436172649307106046342290478950831872888630838498042794580438415520844273998654754400601886553403899) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G011082P03AtanPositive.lo = N3.frac (7228622004114624490134226445285311895849749578974226751854414293938416211884561666149137786900570464063292553716775551298604521119396098756988470297529860649997962757) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e26ab7b55b4ce2d2
  have hBridge46 : q11EdgeS002G011082P03AtanPositive.hi = N3.frac (7228622004119085893505802140916961473966893388839607698140949713993436172649307106046342290478950831872888630838498042794580438415520844273998654754400601886553403899) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8a34aae9e62761ac
  have hInt47 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (7228622004114624490134226445285311895849749578974226751854414293938416211884561666149137786900570464063292553716775551298604521119396098756988470297529860649997962757 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7228622004114624490134226445285311895849749578974226751854414293938416211884561666149137786900570464063292553716775551298604521119396098756988470297529860649997962757 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G011082P03AtanShifted.hi) = q11EdgeS002G011082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (7228622004119085893505802140916961473966893388839607698140949713993436172649307106046342290478950831872888630838498042794580438415520844273998654754400601886553403899 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7228622004119085893505802140916961473966893388839607698140949713993436172649307106046342290478950831872888630838498042794580438415520844273998654754400601886553403899 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G011082P03AtanShifted.lo) = q11EdgeS002G011082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G011082P03AtanValue_exact : atanI q11EdgeS002G011082P03AtanArgument = q11EdgeS002G011082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G011082P03AtanArgument q11EdgeS002G011082P03AtanMagnitude q11EdgeS002G011082P03AtanPositive q11EdgeS002G011082P03AtanValue
    q11EdgeS002G011082P03AtanMagnitude_exact q11EdgeS002G011082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082P03AtanArgument = N3.frac (11572717641947612453) (1048018857812500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1048018857812500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1048018857812499999 rfl
  have hInt7 : (0 : Int) * 1048018857812500000 ≤ (11572717641947612453 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11572717641947612453 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G011082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G011082P03AtanPositive.lo = N3.frac (7228622004114624490134226445285311895849749578974226751854414293938416211884561666149137786900570464063292553716775551298604521119396098756988470297529860649997962757) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e26ab7b55b4ce2d2
  have hBridge10 : q11EdgeS002G011082P03AtanPositive.hi = N3.frac (7228622004119085893505802140916961473966893388839607698140949713993436172649307106046342290478950831872888630838498042794580438415520844273998654754400601886553403899) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8a34aae9e62761ac
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1627808529362 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) ≤ (7228622004114624490134226445285311895849749578974226751854414293938416211884561666149137786900570464063292553716775551298604521119396098756988470297529860649997962757 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1859322006899704910790353953186449091022801674945514755337107448284928049968855378648433688877309018822800791777301305983785324878330720453259334445709442032894738432 rfl
  have hInt13 : (7228622004114624490134226445285311895849749578974226751854414293938416211884561666149137786900570464063292553716775551298604521119396098756988470297529860649997962757 : Int) * 1099511627776 < ((1627808529362 : Int)+1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3023287835078901688604925464036925084062115107566416685303542733879129935278934286570982575445433892319366017679773740138626274582556113283610143954290557967105261567 rfl
  have hBridge14 : (rdn q11EdgeS002G011082P03AtanPositive.lo) = N3.frac (1627808529362) 1099511627776 := root129_rdn_cert (1627808529362 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1627808529364 : Int)-1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) < (7228622004119085893505802140916961473966893388839607698140949713993436172649307106046342290478950831872888630838498042794580438415520844273998654754400601886553403899 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1882077048167625985349634675567534512905136574277365530871369806737782480369563554852032436565140496849763496011024439818245285579070495660353020278469607343075098623 rfl
  have hInt17 : (7228622004119085893505802140916961473966893388839607698140949713993436172649307106046342290478950831872888630838498042794580438415520844273998654754400601886553403899 : Int) * 1099511627776 ≤ (1627808529364 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3000532793810980614045644741655839662179780208234565909769280375426275504878226110367383827757602414292403313446050606304166313881816338076516458121530392656924901376 rfl
  have hBridge18 : (rup q11EdgeS002G011082P03AtanPositive.hi) = N3.frac (1627808529364) 1099511627776 := root129_rup_cert (1627808529364 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G011082P03AtanValue.lo = N3.frac (813904264681) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G011082P03AtanValue.hi = N3.frac (406952132341) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1627808529362 : Int) * 549755813888 = (813904264681 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G011082P03AtanPositive.lo) = q11EdgeS002G011082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1627808529364 : Int) * 274877906944 = (406952132341 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G011082P03AtanPositive.hi) = q11EdgeS002G011082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G011082P03 : EV := ⟨⟨((-566975244567 : Rat) / 1099511627776), ((-35435952785 : Rat) / 68719476736)⟩, ⟨((78945140817 : Rat) / 137438953472), ((631561126539 : Rat) / 1099511627776)⟩, ⟨((813904264681 : Rat) / 549755813888), ((406952132341 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS002G011082P03AtU_exact : edge q11EdgeS002G011082P03U q11EdgeS002G011082Y = q11EdgeS002G011082P03 := by
  refine q11Edge082_exact q11EdgeS002G011082P03U q11EdgeS002G011082Y q11EdgeS002G011082P03LogArgument q11EdgeS002G011082P03AtanArgument q11EdgeS002G011082P03LogValue q11EdgeS002G011082P03AtanValue q11EdgeS002G011082P03
    q11EdgeS002G011082P03LogArgument_exact q11EdgeS002G011082P03AtanArgument_exact q11EdgeS002G011082P03LogValue_exact q11EdgeS002G011082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082P03U = N3.frac (34718152925842837359) (19627761641069611250) := rfl
  have hBridge5 : q11EdgeS002G011082Y = N3.frac (2515245258750000) (15702209312855689) := rfl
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
  have hInt17 : 0 < (19627761641069611250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19627761641069611249 rfl
  have hInt18 : (0 : Int) * 19627761641069611250 ≤ (34718152925842837359 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34718152925842837359 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G011082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15702209312855689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15702209312855688 rfl
  have hInt22 : (0 : Int) * 15702209312855689 ≤ (2515245258750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2515245258750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G011082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G011082P03LogValue.lo = N3.frac (78945140817) (68719476736) := rfl
  have hBridge25 : q11EdgeS002G011082P03LogValue.hi = N3.frac (631561126539) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (78945140817 : Int) * (137438953472 : Int) = (78945140817 : Int) * 2 * 68719476736 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P03LogValue.lo) = N3.frac (78945140817) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (631561126539 : Int) * (1099511627776 : Int) = (631561126539 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P03LogValue.hi) = N3.frac (631561126539) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G011082P03AtanValue.lo = N3.frac (813904264681) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G011082P03AtanValue.hi = N3.frac (406952132341) (274877906944) := rfl
  have hInt38 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((78945140817 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-58493812655 : Int) * 137438953472 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P03LogValue.lo) - (1 : Rat)) = N3.frac (-58493812655) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (19627761641069611250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (539523803789294532980375552000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (34718152925842837359 : Int) * (-58493812655 : Int) * (539523803789294532980375552000 : Int) = (-406159426594378207290196195629 : Int) * 19627761641069611250 * 137438953472 := rfl
  have hBridge47 : (q11EdgeS002G011082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P03LogValue.lo) - (1 : Rat))) = N3.frac (-406159426594378207290196195629) (539523803789294532980375552000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15702209312855689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (539523803789294532980375552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2515245258750000 : Int) * (813904264681 : Int) * (539523803789294532980375552 : Int) = (127948052675955645700546875 : Int) * 15702209312855689 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G011082Y * q11EdgeS002G011082P03AtanValue.lo) = N3.frac (127948052675955645700546875) (539523803789294532980375552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (539523803789294532980375552000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (539523803789294532980375552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (539523803789294532980375552000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-406159426594378207290196195629 : Int) * 539523803789294532980375552 + (127948052675955645700546875 : Int) * 539523803789294532980375552000) * (539523803789294532980375552000 : Int) = (-278211373918422561589649320629 : Int) * 539523803789294532980375552000 * 539523803789294532980375552 := rfl
  have hBridge57 : ((q11EdgeS002G011082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G011082Y * q11EdgeS002G011082P03AtanValue.lo)) = N3.frac (-278211373918422561589649320629) (539523803789294532980375552000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((631561126539 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-467950501237 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P03LogValue.hi) - (1 : Rat)) = N3.frac (-467950501237) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (19627761641069611250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (21580952151571781319215022080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (34718152925842837359 : Int) * (-467950501237 : Int) * (21580952151571781319215022080000 : Int) = (-16246377063670973832830319313083 : Int) * 19627761641069611250 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G011082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P03LogValue.hi) - (1 : Rat))) = N3.frac (-16246377063670973832830319313083) (21580952151571781319215022080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15702209312855689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (269761901894647266490187776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2515245258750000 : Int) * (406952132341 : Int) * (269761901894647266490187776 : Int) = (63974026338056424264609375 : Int) * 15702209312855689 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS002G011082Y * q11EdgeS002G011082P03AtanValue.hi) = N3.frac (63974026338056424264609375) (269761901894647266490187776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (21580952151571781319215022080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (269761901894647266490187776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1660073242428598563016540160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-16246377063670973832830319313083 : Int) * 269761901894647266490187776 + (63974026338056424264609375 : Int) * 21580952151571781319215022080000) * (1660073242428598563016540160000 : Int) = (-856034996663573837820120716391 : Int) * 21580952151571781319215022080000 * 269761901894647266490187776 := rfl
  have hBridge77 : ((q11EdgeS002G011082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G011082Y * q11EdgeS002G011082P03AtanValue.hi)) = N3.frac (-856034996663573837820120716391) (1660073242428598563016540160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (539523803789294532980375552000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-566975244567 : Int) * 539523803789294532980375552000 ≤ (-278211373918422561589649320629 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 311207045305537328903299792896 rfl
  have hInt80 : (-278211373918422561589649320629 : Int) * 1099511627776 < ((-566975244567 : Int)+1) * 539523803789294532980375552000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 228316758483757204077075759103 rfl
  have hBridge81 : (rdn ((q11EdgeS002G011082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G011082Y * q11EdgeS002G011082P03AtanValue.lo))) = N3.frac (-566975244567) 1099511627776 := root129_rdn_cert (-566975244567 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1660073242428598563016540160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-566975244560 : Int)-1) * 1660073242428598563016540160000 < (-856034996663573837820120716391 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 338112379627666740190415683583 rfl
  have hInt84 : (-856034996663573837820120716391 : Int) * 1099511627776 ≤ (-566975244560 : Int) * 1660073242428598563016540160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1321960862800931822826124476416 rfl
  have hBridge85 : (rup ((q11EdgeS002G011082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G011082Y * q11EdgeS002G011082P03AtanValue.hi))) = N3.frac (-566975244560) 1099511627776 := root129_rup_cert (-566975244560 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G011082P03.g.lo = N3.frac (-566975244567) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-566975244567 : Int) * 1099511627776 = (-566975244567 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G011082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G011082Y * q11EdgeS002G011082P03AtanValue.lo))) = q11EdgeS002G011082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G011082P03.g.hi = N3.frac (-35435952785) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-566975244560 : Int) * 68719476736 = (-35435952785 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G011082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G011082Y * q11EdgeS002G011082P03AtanValue.hi))) = q11EdgeS002G011082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G011082P03.l.lo = N3.frac (78945140817) (137438953472) := rfl
  have hInt97 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (78945140817 : Int) * 137438953472 = (78945140817 : Int) * 137438953472 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P03LogValue.lo) = q11EdgeS002G011082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G011082P03.l.hi = N3.frac (631561126539) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (631561126539 : Int) * 1099511627776 = (631561126539 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P03LogValue.hi) = q11EdgeS002G011082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G011082P03.a.lo = N3.frac (813904264681) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (813904264681 : Int) * 549755813888 = (813904264681 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G011082P03AtanValue.lo = q11EdgeS002G011082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G011082P03.a.hi = N3.frac (406952132341) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (406952132341 : Int) * 274877906944 = (406952132341 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS002G011082P03AtanValue.hi = q11EdgeS002G011082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G011082P03_exact : edge (q11EdgeS002G011082X - pinnedEdge 3) q11EdgeS002G011082Y = q11EdgeS002G011082P03 := by
  rw [q11EdgeS002G011082P03U_exact]
  exact q11EdgeS002G011082P03AtU_exact

end Li2Lean.P0.Q11Data
end
