/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G030.Coordinates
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
def q11EdgeS001G030082P01U : Rat := ((202986138513462376343 : Rat) / 100292957895159222500)
def q11EdgeS001G030082P01LogArgument : Rat := ((41357002478406981699204878587800566053649 : Rat) / 10058677403360180622001898626804506250000)
def q11EdgeS001G030082P01AtanArgument : Rat := ((202986138513462376343 : Rat) / 12394758965000000000)
theorem q11EdgeS001G030082P01U_exact : q11EdgeS001G030082X - pinnedEdge 1 = q11EdgeS001G030082P01U := by
  have hBridge1 : q11EdgeS001G030082X = N3.frac (481191995448294169561) (200585915790318445000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (100292957895159222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481191995448294169561 : Int) * 32 - (12 : Int) * 200585915790318445000) * (100292957895159222500 : Int) = (202986138513462376343 : Int) * 200585915790318445000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G030082X - pinnedEdge 1) = N3.frac (202986138513462376343) (100292957895159222500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G030082P01U = N3.frac (202986138513462376343) (100292957895159222500) := rfl
  have hInt9 : (100292957895159222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (100292957895159222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (202986138513462376343 : Int) * 100292957895159222500 = (202986138513462376343 : Int) * 100292957895159222500 := rfl
  have hBridge12 : (q11EdgeS001G030082X - pinnedEdge 1) = q11EdgeS001G030082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G030082P01LogArgument_exact : q11EdgeS001G030082P01U ^ 2 + q11EdgeS001G030082Y ^ 2 = q11EdgeS001G030082P01LogArgument := by
  have hBridge1 : q11EdgeS001G030082P01U = N3.frac (202986138513462376343) (100292957895159222500) := rfl
  have hInt2 : (100292957895159222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (100292957895159222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (10058677403360180622001898626804506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (202986138513462376343 : Int) * (202986138513462376343 : Int) * (10058677403360180622001898626804506250000 : Int) = (41203372428606533827979878587800566053649 : Int) * 100292957895159222500 * 100292957895159222500 := rfl
  have hBridge6 : (q11EdgeS001G030082P01U * q11EdgeS001G030082P01U) = N3.frac (41203372428606533827979878587800566053649) (10058677403360180622001898626804506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P01U ^ 2) = (q11EdgeS001G030082P01U * q11EdgeS001G030082P01U) := pow_two q11EdgeS001G030082P01U
  have hBridge8 : (q11EdgeS001G030082P01U ^ 2) = N3.frac (41203372428606533827979878587800566053649) (10058677403360180622001898626804506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082Y = N3.frac (4957903586000000) (40117183158063689) := rfl
  have hInt10 : (40117183158063689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40117183158063689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1609388384537628899520303780288721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4957903586000000 : Int) * (4957903586000000 : Int) * (1609388384537628899520303780288721 : Int) = (24580807968071659396000000000000 : Int) * 40117183158063689 * 40117183158063689 := rfl
  have hBridge14 : (q11EdgeS001G030082Y * q11EdgeS001G030082Y) = N3.frac (24580807968071659396000000000000) (1609388384537628899520303780288721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G030082Y ^ 2) = (q11EdgeS001G030082Y * q11EdgeS001G030082Y) := pow_two q11EdgeS001G030082Y
  have hBridge16 : (q11EdgeS001G030082Y ^ 2) = N3.frac (24580807968071659396000000000000) (1609388384537628899520303780288721) := hBridge15.trans hBridge14
  have hInt17 : (10058677403360180622001898626804506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1609388384537628899520303780288721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (10058677403360180622001898626804506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((41203372428606533827979878587800566053649 : Int) * 1609388384537628899520303780288721 + (24580807968071659396000000000000 : Int) * 10058677403360180622001898626804506250000) * (10058677403360180622001898626804506250000 : Int) = (41357002478406981699204878587800566053649 : Int) * 10058677403360180622001898626804506250000 * 1609388384537628899520303780288721 := rfl
  have hBridge21 : ((q11EdgeS001G030082P01U ^ 2) + (q11EdgeS001G030082Y ^ 2)) = N3.frac (41357002478406981699204878587800566053649) (10058677403360180622001898626804506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G030082P01LogArgument = N3.frac (41357002478406981699204878587800566053649) (10058677403360180622001898626804506250000) := rfl
  have hInt23 : (10058677403360180622001898626804506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (10058677403360180622001898626804506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (41357002478406981699204878587800566053649 : Int) * 10058677403360180622001898626804506250000 = (41357002478406981699204878587800566053649 : Int) * 10058677403360180622001898626804506250000 := rfl
  have hBridge26 : ((q11EdgeS001G030082P01U ^ 2) + (q11EdgeS001G030082Y ^ 2)) = q11EdgeS001G030082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G030082P01AtanArgument_exact : q11EdgeS001G030082P01U / q11EdgeS001G030082Y = q11EdgeS001G030082P01AtanArgument := by
  have hBridge1 : q11EdgeS001G030082P01U = N3.frac (202986138513462376343) (100292957895159222500) := rfl
  have hBridge2 : q11EdgeS001G030082Y = N3.frac (4957903586000000) (40117183158063689) := rfl
  have hInt3 : (100292957895159222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40117183158063689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12394758965000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4957903586000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (202986138513462376343 : Int) * 40117183158063689 * (12394758965000000000 : Int) = (202986138513462376343 : Int) * 100292957895159222500 * (4957903586000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G030082P01U / q11EdgeS001G030082Y) = N3.frac (202986138513462376343) (12394758965000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G030082P01AtanArgument = N3.frac (202986138513462376343) (12394758965000000000) := rfl
  have hInt10 : (12394758965000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (12394758965000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (202986138513462376343 : Int) * 12394758965000000000 = (202986138513462376343 : Int) * 12394758965000000000 := rfl
  have hBridge13 : (q11EdgeS001G030082P01U / q11EdgeS001G030082Y) = q11EdgeS001G030082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G030082P01LogK : Int := 2
def q11EdgeS001G030082P01LogDown : Rat := ((1130181019121 : Rat) / 1099511627776)
def q11EdgeS001G030082P01LogUp : Rat := ((565090509561 : Rat) / 549755813888)
def q11EdgeS001G030082P01LogY : Rat := ((30669391345 : Rat) / 2229692646897)
theorem q11EdgeS001G030082P01LogK_exact : logRed q11EdgeS001G030082P01LogArgument = q11EdgeS001G030082P01LogK := by
  have hBridge1 : q11EdgeS001G030082P01LogArgument = N3.frac (41357002478406981699204878587800566053649) (10058677403360180622001898626804506250000) := rfl
  have hInt2 : (10058677403360180622001898626804506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-3810246192171604417217403300176065251151 : Int) * 41357002478406981699204878587800566053649 + (15666111447250594242797889712881754250580 : Int) * 10058677403360180622001898626804506250000 = 1 := rfl
  have hBridge4 : q11EdgeS001G030082P01LogArgument.num = (41357002478406981699204878587800566053649 : Int) ∧ q11EdgeS001G030082P01LogArgument.den = (10058677403360180622001898626804506250000 : Nat) := N3.canonical hInt2 (-3810246192171604417217403300176065251151) (15666111447250594242797889712881754250580) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 41357002478406981699204878587800566053649 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (41357002478406981699204878587800566053649 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 41357002478406981699204878587800566053649 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 10058677403360180622001898626804506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (10058677403360180622001898626804506250000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 10058677403360180622001898626804506250000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (10058677403360180622001898626804506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (40234709613440722488007594507218025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (41357002478406981699204878587800566053649 : Int) * 1 * (40234709613440722488007594507218025000000 : Int) = (41357002478406981699204878587800566053649 : Int) * 10058677403360180622001898626804506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G030082P01LogArgument / pow2z (2 : Int)) = N3.frac (41357002478406981699204878587800566053649) (40234709613440722488007594507218025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (40234709613440722488007594507218025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40234709613440722488007594507218024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (41357002478406981699204878587800566053649 : Int) * 3 ≤ (4 : Int) * 40234709613440722488007594507218025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36867831018541944854415742265470401839053 rfl
  have hBridge42 : (q11EdgeS001G030082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (40234709613440722488007594507218025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40234709613440722488007594507218024999999 rfl
  have hInt45 : (2 : Int) * 40234709613440722488007594507218025000000 ≤ (41357002478406981699204878587800566053649 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43601588208339500121599446748965648160947 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G030082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (134 : Int) - 132 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G030082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G030082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 41357002478406981699204878587800566053649 : Int) - (Nat.log2 10058677403360180622001898626804506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G030082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G030082P01LogDown_exact : rdn (q11EdgeS001G030082P01LogArgument / pow2z q11EdgeS001G030082P01LogK) = q11EdgeS001G030082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G030082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G030082P01LogK]
  have hBridge8 : pow2z q11EdgeS001G030082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082P01LogArgument = N3.frac (41357002478406981699204878587800566053649) (10058677403360180622001898626804506250000) := rfl
  have hInt10 : (10058677403360180622001898626804506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (40234709613440722488007594507218025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41357002478406981699204878587800566053649 : Int) * 1 * (40234709613440722488007594507218025000000 : Int) = (41357002478406981699204878587800566053649 : Int) * 10058677403360180622001898626804506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082P01LogArgument / pow2z q11EdgeS001G030082P01LogK) = N3.frac (41357002478406981699204878587800566053649) (40234709613440722488007594507218025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (40234709613440722488007594507218025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1130181019121 : Int) * 40234709613440722488007594507218025000000 ≤ (41357002478406981699204878587800566053649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13395038676832600037659232260964509554624 rfl
  have hInt18 : (41357002478406981699204878587800566053649 : Int) * 1099511627776 < ((1130181019121 : Int)+1) * 40234709613440722488007594507218025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26839670936608122450348362246253515445375 rfl
  have hBridge19 : (rdn (q11EdgeS001G030082P01LogArgument / pow2z q11EdgeS001G030082P01LogK)) = N3.frac (1130181019121) 1099511627776 := root129_rdn_cert (1130181019121 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G030082P01LogDown = N3.frac (1130181019121) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1130181019121 : Int) * 1099511627776 = (1130181019121 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G030082P01LogArgument / pow2z q11EdgeS001G030082P01LogK)) = q11EdgeS001G030082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G030082P01LogUp_exact : rup (q11EdgeS001G030082P01LogArgument / pow2z q11EdgeS001G030082P01LogK) = q11EdgeS001G030082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G030082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G030082P01LogK]
  have hBridge8 : pow2z q11EdgeS001G030082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082P01LogArgument = N3.frac (41357002478406981699204878587800566053649) (10058677403360180622001898626804506250000) := rfl
  have hInt10 : (10058677403360180622001898626804506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (40234709613440722488007594507218025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41357002478406981699204878587800566053649 : Int) * 1 * (40234709613440722488007594507218025000000 : Int) = (41357002478406981699204878587800566053649 : Int) * 10058677403360180622001898626804506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082P01LogArgument / pow2z q11EdgeS001G030082P01LogK) = N3.frac (41357002478406981699204878587800566053649) (40234709613440722488007594507218025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (40234709613440722488007594507218025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1130181019122 : Int)-1) * 40234709613440722488007594507218025000000 < (41357002478406981699204878587800566053649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13395038676832600037659232260964509554623 rfl
  have hInt18 : (41357002478406981699204878587800566053649 : Int) * 1099511627776 ≤ (1130181019122 : Int) * 40234709613440722488007594507218025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26839670936608122450348362246253515445376 rfl
  have hBridge19 : (rup (q11EdgeS001G030082P01LogArgument / pow2z q11EdgeS001G030082P01LogK)) = N3.frac (1130181019122) 1099511627776 := root129_rup_cert (1130181019122 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G030082P01LogUp = N3.frac (565090509561) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1130181019122 : Int) * 549755813888 = (565090509561 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G030082P01LogArgument / pow2z q11EdgeS001G030082P01LogK)) = q11EdgeS001G030082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G030082P01LogY_exact : logCoordinate q11EdgeS001G030082P01LogDown = q11EdgeS001G030082P01LogY := by
  have hBridge1 : q11EdgeS001G030082P01LogDown = N3.frac (1130181019121) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1130181019121 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (30669391345 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G030082P01LogDown - (1 : Rat)) = N3.frac (30669391345) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1130181019121 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2229692646897 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G030082P01LogDown + (1 : Rat)) = N3.frac (2229692646897) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2229692646897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2229692646897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30669391345 : Int) * 1099511627776 * (2229692646897 : Int) = (30669391345 : Int) * 1099511627776 * (2229692646897 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G030082P01LogDown - (1 : Rat)) / (q11EdgeS001G030082P01LogDown + (1 : Rat))) = N3.frac (30669391345) (2229692646897) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G030082P01LogDown = ((q11EdgeS001G030082P01LogDown - (1 : Rat)) / (q11EdgeS001G030082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G030082P01LogDown = N3.frac (30669391345) (2229692646897) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G030082P01LogY = N3.frac (30669391345) (2229692646897) := rfl
  have hInt23 : (2229692646897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2229692646897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (30669391345 : Int) * 2229692646897 = (30669391345 : Int) * 2229692646897 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G030082P01LogDown = q11EdgeS001G030082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G030082P01LogH0 : Rat := ((233866563039267744175956529084743192807177217368738206195156494510787907648629755444007611122145819487616006274531646077374748 : Rat) / 233851813138355592579461358763008578662496343124726069398531928563982771955578346563584050107203849193215395533621244999017773)
def q11EdgeS001G030082P01LogH1 : Rat := ((15681181747683643202440493474162860083013576309150963211084410823195751409486771972332833921319404239 : Rat) / 47038204754404648431351512195845393814169545490805071451872933127270360917051344284533802274041640397)
def q11EdgeS001G030082P01LogH2 : Rat := ((9462794991251236693685091454850857738164045604664570189359861717792261824608 : Rat) / 47307580745765746929114702692042010740789074548683003193100659511262483653665)
def q11EdgeS001G030082P01LogH3 : Rat := ((271917153696605645784384295055042537953467819567991 : Rat) / 1903139975432484558585088715207497097152331550765837)
def q11EdgeS001G030082P01LogH4 : Rat := ((6077254199997922667688436 : Rat) / 54686822295892049161014699)
def q11EdgeS001G030082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G030082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G030082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G030082P01LogP1 : Rat := ((940611565472760909025 : Rat) / 4971529299626549923728609)
def q11EdgeS001G030082P01LogP2 : Rat := ((884750117101117982241158625352144326450625 : Rat) / 24716103577045254007598554742954507755225085074881)
def q11EdgeS001G030082P01LogP3 : Rat := ((832206192698691118146198157133833109499292438983918826779390625 : Rat) / 122876833105885056958739487511797430495556037788787021280780933795486970529)
def q11EdgeS001G030082P01LogP4 : Rat := ((782782769710441982247562878324260989189316556854858753538273337432614350010562890625 : Rat) / 610885776031229200407162496049940179404799292088377551323025105548965726195472003695244185377164161)
def q11EdgeS001G030082P01LogP5 : Rat := ((736294526442442523540998123978368445457234221784147163256770690630997003938456646874958308648806650390625 : Rat) / 3037036534264358345187809854065046476136316144476961940240674396934841194228290215111481170223426612898901240696379805182049)
def q11EdgeS001G030082P01LogP6 : Rat := ((692567147166051014121508613827914404575979337634681937874273446396198920573550064725703163540065774312119994098262246337890625 : Rat) / 15098716114131529933440685082140942362040441086769042982171302424523658698202508217039002175437804051164817864092781384835045399751767395406114539841)
theorem q11EdgeS001G030082P01LogH6_exact : hsum (q11EdgeS001G030082P01LogY ^ 2) 6 0 = q11EdgeS001G030082P01LogH6 := by
  have hBridge1 : q11EdgeS001G030082P01LogY = N3.frac (30669391345) (2229692646897) := rfl
  have hInt2 : (2229692646897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2229692646897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4971529299626549923728609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30669391345 : Int) * (30669391345 : Int) * (4971529299626549923728609 : Int) = (940611565472760909025 : Int) * 2229692646897 * 2229692646897 := rfl
  have hBridge6 : (q11EdgeS001G030082P01LogY * q11EdgeS001G030082P01LogY) = N3.frac (940611565472760909025) (4971529299626549923728609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P01LogY ^ 2) = (q11EdgeS001G030082P01LogY * q11EdgeS001G030082P01LogY) := pow_two q11EdgeS001G030082P01LogY
  have hBridge8 : (q11EdgeS001G030082P01LogY ^ 2) = N3.frac (940611565472760909025) (4971529299626549923728609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G030082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G030082P01LogH5_exact : hsum (q11EdgeS001G030082P01LogY ^ 2) 5 1 = q11EdgeS001G030082P01LogH5 := by
  have hBridge1 : q11EdgeS001G030082P01LogY = N3.frac (30669391345) (2229692646897) := rfl
  have hInt2 : (2229692646897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2229692646897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4971529299626549923728609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30669391345 : Int) * (30669391345 : Int) * (4971529299626549923728609 : Int) = (940611565472760909025 : Int) * 2229692646897 * 2229692646897 := rfl
  have hBridge6 : (q11EdgeS001G030082P01LogY * q11EdgeS001G030082P01LogY) = N3.frac (940611565472760909025) (4971529299626549923728609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P01LogY ^ 2) = (q11EdgeS001G030082P01LogY * q11EdgeS001G030082P01LogY) := pow_two q11EdgeS001G030082P01LogY
  have hBridge8 : (q11EdgeS001G030082P01LogY ^ 2) = N3.frac (940611565472760909025) (4971529299626549923728609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G030082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4971529299626549923728609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (940611565472760909025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4971529299626549923728609 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G030082P01LogY ^ 2) * q11EdgeS001G030082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G030082P01LogY ^ 2) * q11EdgeS001G030082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G030082P01LogY ^ 2) * q11EdgeS001G030082P01LogH6)) = q11EdgeS001G030082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G030082P01LogY ^ 2) 5 0 q11EdgeS001G030082P01LogH6 q11EdgeS001G030082P01LogH5 q11EdgeS001G030082P01LogH6_exact hBridge32
theorem q11EdgeS001G030082P01LogH4_exact : hsum (q11EdgeS001G030082P01LogY ^ 2) 4 2 = q11EdgeS001G030082P01LogH4 := by
  have hBridge1 : q11EdgeS001G030082P01LogY = N3.frac (30669391345) (2229692646897) := rfl
  have hInt2 : (2229692646897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2229692646897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4971529299626549923728609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30669391345 : Int) * (30669391345 : Int) * (4971529299626549923728609 : Int) = (940611565472760909025 : Int) * 2229692646897 * 2229692646897 := rfl
  have hBridge6 : (q11EdgeS001G030082P01LogY * q11EdgeS001G030082P01LogY) = N3.frac (940611565472760909025) (4971529299626549923728609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P01LogY ^ 2) = (q11EdgeS001G030082P01LogY * q11EdgeS001G030082P01LogY) := pow_two q11EdgeS001G030082P01LogY
  have hBridge8 : (q11EdgeS001G030082P01LogY ^ 2) = N3.frac (940611565472760909025) (4971529299626549923728609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082P01LogH4 = N3.frac (6077254199997922667688436) (54686822295892049161014699) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G030082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4971529299626549923728609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54686822295892049161014699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (940611565472760909025 : Int) * (1 : Int) * (54686822295892049161014699 : Int) = (940611565472760909025 : Int) * 4971529299626549923728609 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G030082P01LogY ^ 2) * q11EdgeS001G030082P01LogH5) = N3.frac (940611565472760909025) (54686822295892049161014699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54686822295892049161014699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (54686822295892049161014699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54686822295892049161014699 + (940611565472760909025 : Int) * 9) * (54686822295892049161014699 : Int) = (6077254199997922667688436 : Int) * 9 * 54686822295892049161014699 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G030082P01LogY ^ 2) * q11EdgeS001G030082P01LogH5)) = N3.frac (6077254199997922667688436) (54686822295892049161014699) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (54686822295892049161014699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (54686822295892049161014699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6077254199997922667688436 : Int) * 54686822295892049161014699 = (6077254199997922667688436 : Int) * 54686822295892049161014699 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G030082P01LogY ^ 2) * q11EdgeS001G030082P01LogH5)) = q11EdgeS001G030082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G030082P01LogY ^ 2) 4 1 q11EdgeS001G030082P01LogH5 q11EdgeS001G030082P01LogH4 q11EdgeS001G030082P01LogH5_exact hBridge32
theorem q11EdgeS001G030082P01LogH3_exact : hsum (q11EdgeS001G030082P01LogY ^ 2) 3 3 = q11EdgeS001G030082P01LogH3 := by
  have hBridge1 : q11EdgeS001G030082P01LogY = N3.frac (30669391345) (2229692646897) := rfl
  have hInt2 : (2229692646897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2229692646897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4971529299626549923728609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30669391345 : Int) * (30669391345 : Int) * (4971529299626549923728609 : Int) = (940611565472760909025 : Int) * 2229692646897 * 2229692646897 := rfl
  have hBridge6 : (q11EdgeS001G030082P01LogY * q11EdgeS001G030082P01LogY) = N3.frac (940611565472760909025) (4971529299626549923728609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P01LogY ^ 2) = (q11EdgeS001G030082P01LogY * q11EdgeS001G030082P01LogY) := pow_two q11EdgeS001G030082P01LogY
  have hBridge8 : (q11EdgeS001G030082P01LogY ^ 2) = N3.frac (940611565472760909025) (4971529299626549923728609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082P01LogH3 = N3.frac (271917153696605645784384295055042537953467819567991) (1903139975432484558585088715207497097152331550765837) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G030082P01LogH4 = N3.frac (6077254199997922667688436) (54686822295892049161014699) := rfl
  have hInt19 : (4971529299626549923728609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (54686822295892049161014699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (271877139347497794083584102172499585307475935823691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (940611565472760909025 : Int) * (6077254199997922667688436 : Int) * (271877139347497794083584102172499585307475935823691 : Int) = (5716335586835957257170411791850377998840534900 : Int) * 4971529299626549923728609 * 54686822295892049161014699 := rfl
  have hBridge23 : ((q11EdgeS001G030082P01LogY ^ 2) * q11EdgeS001G030082P01LogH4) = N3.frac (5716335586835957257170411791850377998840534900) (271877139347497794083584102172499585307475935823691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (271877139347497794083584102172499585307475935823691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1903139975432484558585088715207497097152331550765837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 271877139347497794083584102172499585307475935823691 + (5716335586835957257170411791850377998840534900 : Int) * 7) * (1903139975432484558585088715207497097152331550765837 : Int) = (271917153696605645784384295055042537953467819567991 : Int) * 7 * 271877139347497794083584102172499585307475935823691 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G030082P01LogY ^ 2) * q11EdgeS001G030082P01LogH4)) = N3.frac (271917153696605645784384295055042537953467819567991) (1903139975432484558585088715207497097152331550765837) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1903139975432484558585088715207497097152331550765837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1903139975432484558585088715207497097152331550765837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (271917153696605645784384295055042537953467819567991 : Int) * 1903139975432484558585088715207497097152331550765837 = (271917153696605645784384295055042537953467819567991 : Int) * 1903139975432484558585088715207497097152331550765837 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G030082P01LogY ^ 2) * q11EdgeS001G030082P01LogH4)) = q11EdgeS001G030082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G030082P01LogY ^ 2) 3 2 q11EdgeS001G030082P01LogH4 q11EdgeS001G030082P01LogH3 q11EdgeS001G030082P01LogH4_exact hBridge32
theorem q11EdgeS001G030082P01LogH2_exact : hsum (q11EdgeS001G030082P01LogY ^ 2) 2 4 = q11EdgeS001G030082P01LogH2 := by
  have hBridge1 : q11EdgeS001G030082P01LogY = N3.frac (30669391345) (2229692646897) := rfl
  have hInt2 : (2229692646897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2229692646897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4971529299626549923728609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30669391345 : Int) * (30669391345 : Int) * (4971529299626549923728609 : Int) = (940611565472760909025 : Int) * 2229692646897 * 2229692646897 := rfl
  have hBridge6 : (q11EdgeS001G030082P01LogY * q11EdgeS001G030082P01LogY) = N3.frac (940611565472760909025) (4971529299626549923728609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P01LogY ^ 2) = (q11EdgeS001G030082P01LogY * q11EdgeS001G030082P01LogY) := pow_two q11EdgeS001G030082P01LogY
  have hBridge8 : (q11EdgeS001G030082P01LogY ^ 2) = N3.frac (940611565472760909025) (4971529299626549923728609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082P01LogH2 = N3.frac (9462794991251236693685091454850857738164045604664570189359861717792261824608) (47307580745765746929114702692042010740789074548683003193100659511262483653665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G030082P01LogH3 = N3.frac (271917153696605645784384295055042537953467819567991) (1903139975432484558585088715207497097152331550765837) := rfl
  have hInt19 : (4971529299626549923728609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1903139975432484558585088715207497097152331550765837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9461516149153149385822940538408402148157814909736600638620131902252496730733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (940611565472760909025 : Int) * (271917153696605645784384295055042537953467819567991 : Int) * (9461516149153149385822940538408402148157814909736600638620131902252496730733 : Int) = (255768419617461572430183288491118001246138985593910147945963107953018775 : Int) * 4971529299626549923728609 * 1903139975432484558585088715207497097152331550765837 := rfl
  have hBridge23 : ((q11EdgeS001G030082P01LogY ^ 2) * q11EdgeS001G030082P01LogH3) = N3.frac (255768419617461572430183288491118001246138985593910147945963107953018775) (9461516149153149385822940538408402148157814909736600638620131902252496730733) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9461516149153149385822940538408402148157814909736600638620131902252496730733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (47307580745765746929114702692042010740789074548683003193100659511262483653665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9461516149153149385822940538408402148157814909736600638620131902252496730733 + (255768419617461572430183288491118001246138985593910147945963107953018775 : Int) * 5) * (47307580745765746929114702692042010740789074548683003193100659511262483653665 : Int) = (9462794991251236693685091454850857738164045604664570189359861717792261824608 : Int) * 5 * 9461516149153149385822940538408402148157814909736600638620131902252496730733 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G030082P01LogY ^ 2) * q11EdgeS001G030082P01LogH3)) = N3.frac (9462794991251236693685091454850857738164045604664570189359861717792261824608) (47307580745765746929114702692042010740789074548683003193100659511262483653665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (47307580745765746929114702692042010740789074548683003193100659511262483653665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (47307580745765746929114702692042010740789074548683003193100659511262483653665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9462794991251236693685091454850857738164045604664570189359861717792261824608 : Int) * 47307580745765746929114702692042010740789074548683003193100659511262483653665 = (9462794991251236693685091454850857738164045604664570189359861717792261824608 : Int) * 47307580745765746929114702692042010740789074548683003193100659511262483653665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G030082P01LogY ^ 2) * q11EdgeS001G030082P01LogH3)) = q11EdgeS001G030082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G030082P01LogY ^ 2) 2 3 q11EdgeS001G030082P01LogH3 q11EdgeS001G030082P01LogH2 q11EdgeS001G030082P01LogH3_exact hBridge32
theorem q11EdgeS001G030082P01LogH1_exact : hsum (q11EdgeS001G030082P01LogY ^ 2) 1 5 = q11EdgeS001G030082P01LogH1 := by
  have hBridge1 : q11EdgeS001G030082P01LogY = N3.frac (30669391345) (2229692646897) := rfl
  have hInt2 : (2229692646897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2229692646897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4971529299626549923728609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30669391345 : Int) * (30669391345 : Int) * (4971529299626549923728609 : Int) = (940611565472760909025 : Int) * 2229692646897 * 2229692646897 := rfl
  have hBridge6 : (q11EdgeS001G030082P01LogY * q11EdgeS001G030082P01LogY) = N3.frac (940611565472760909025) (4971529299626549923728609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P01LogY ^ 2) = (q11EdgeS001G030082P01LogY * q11EdgeS001G030082P01LogY) := pow_two q11EdgeS001G030082P01LogY
  have hBridge8 : (q11EdgeS001G030082P01LogY ^ 2) = N3.frac (940611565472760909025) (4971529299626549923728609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082P01LogH1 = N3.frac (15681181747683643202440493474162860083013576309150963211084410823195751409486771972332833921319404239) (47038204754404648431351512195845393814169545490805071451872933127270360917051344284533802274041640397) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G030082P01LogH2 = N3.frac (9462794991251236693685091454850857738164045604664570189359861717792261824608) (47307580745765746929114702692042010740789074548683003193100659511262483653665) := rfl
  have hInt19 : (4971529299626549923728609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (47307580745765746929114702692042010740789074548683003193100659511262483653665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (47038204754404648431351512195845393814169545490805071451872933127270360917051344284533802274041640397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (940611565472760909025 : Int) * (9462794991251236693685091454850857738164045604664570189359861717792261824608 : Int) * (47038204754404648431351512195845393814169545490805071451872933127270360917051344284533802274041640397 : Int) = (1780162882093725323322742214395478290394478882606060460099780772297770469657210821566496638857440 : Int) * 4971529299626549923728609 * 47307580745765746929114702692042010740789074548683003193100659511262483653665 := rfl
  have hBridge23 : ((q11EdgeS001G030082P01LogY ^ 2) * q11EdgeS001G030082P01LogH2) = N3.frac (1780162882093725323322742214395478290394478882606060460099780772297770469657210821566496638857440) (47038204754404648431351512195845393814169545490805071451872933127270360917051344284533802274041640397) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47038204754404648431351512195845393814169545490805071451872933127270360917051344284533802274041640397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (47038204754404648431351512195845393814169545490805071451872933127270360917051344284533802274041640397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 47038204754404648431351512195845393814169545490805071451872933127270360917051344284533802274041640397 + (1780162882093725323322742214395478290394478882606060460099780772297770469657210821566496638857440 : Int) * 3) * (47038204754404648431351512195845393814169545490805071451872933127270360917051344284533802274041640397 : Int) = (15681181747683643202440493474162860083013576309150963211084410823195751409486771972332833921319404239 : Int) * 3 * 47038204754404648431351512195845393814169545490805071451872933127270360917051344284533802274041640397 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G030082P01LogY ^ 2) * q11EdgeS001G030082P01LogH2)) = N3.frac (15681181747683643202440493474162860083013576309150963211084410823195751409486771972332833921319404239) (47038204754404648431351512195845393814169545490805071451872933127270360917051344284533802274041640397) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (47038204754404648431351512195845393814169545490805071451872933127270360917051344284533802274041640397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (47038204754404648431351512195845393814169545490805071451872933127270360917051344284533802274041640397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15681181747683643202440493474162860083013576309150963211084410823195751409486771972332833921319404239 : Int) * 47038204754404648431351512195845393814169545490805071451872933127270360917051344284533802274041640397 = (15681181747683643202440493474162860083013576309150963211084410823195751409486771972332833921319404239 : Int) * 47038204754404648431351512195845393814169545490805071451872933127270360917051344284533802274041640397 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G030082P01LogY ^ 2) * q11EdgeS001G030082P01LogH2)) = q11EdgeS001G030082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G030082P01LogY ^ 2) 1 4 q11EdgeS001G030082P01LogH2 q11EdgeS001G030082P01LogH1 q11EdgeS001G030082P01LogH2_exact hBridge32
theorem q11EdgeS001G030082P01LogH0_exact : hsum (q11EdgeS001G030082P01LogY ^ 2) 0 6 = q11EdgeS001G030082P01LogH0 := by
  have hBridge1 : q11EdgeS001G030082P01LogY = N3.frac (30669391345) (2229692646897) := rfl
  have hInt2 : (2229692646897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2229692646897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4971529299626549923728609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30669391345 : Int) * (30669391345 : Int) * (4971529299626549923728609 : Int) = (940611565472760909025 : Int) * 2229692646897 * 2229692646897 := rfl
  have hBridge6 : (q11EdgeS001G030082P01LogY * q11EdgeS001G030082P01LogY) = N3.frac (940611565472760909025) (4971529299626549923728609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P01LogY ^ 2) = (q11EdgeS001G030082P01LogY * q11EdgeS001G030082P01LogY) := pow_two q11EdgeS001G030082P01LogY
  have hBridge8 : (q11EdgeS001G030082P01LogY ^ 2) = N3.frac (940611565472760909025) (4971529299626549923728609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082P01LogH0 = N3.frac (233866563039267744175956529084743192807177217368738206195156494510787907648629755444007611122145819487616006274531646077374748) (233851813138355592579461358763008578662496343124726069398531928563982771955578346563584050107203849193215395533621244999017773) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G030082P01LogH1 = N3.frac (15681181747683643202440493474162860083013576309150963211084410823195751409486771972332833921319404239) (47038204754404648431351512195845393814169545490805071451872933127270360917051344284533802274041640397) := rfl
  have hInt19 : (4971529299626549923728609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (47038204754404648431351512195845393814169545490805071451872933127270360917051344284533802274041640397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (233851813138355592579461358763008578662496343124726069398531928563982771955578346563584050107203849193215395533621244999017773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (940611565472760909025 : Int) * (15681181747683643202440493474162860083013576309150963211084410823195751409486771972332833921319404239 : Int) * (233851813138355592579461358763008578662496343124726069398531928563982771955578346563584050107203849193215395533621244999017773 : Int) = (14749900912151596495170321734614144680874244012136796624565946805135693051408880423561014941970294400610740910401078356975 : Int) * 4971529299626549923728609 * 47038204754404648431351512195845393814169545490805071451872933127270360917051344284533802274041640397 := rfl
  have hBridge23 : ((q11EdgeS001G030082P01LogY ^ 2) * q11EdgeS001G030082P01LogH1) = N3.frac (14749900912151596495170321734614144680874244012136796624565946805135693051408880423561014941970294400610740910401078356975) (233851813138355592579461358763008578662496343124726069398531928563982771955578346563584050107203849193215395533621244999017773) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (233851813138355592579461358763008578662496343124726069398531928563982771955578346563584050107203849193215395533621244999017773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (233851813138355592579461358763008578662496343124726069398531928563982771955578346563584050107203849193215395533621244999017773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 233851813138355592579461358763008578662496343124726069398531928563982771955578346563584050107203849193215395533621244999017773 + (14749900912151596495170321734614144680874244012136796624565946805135693051408880423561014941970294400610740910401078356975 : Int) * 1) * (233851813138355592579461358763008578662496343124726069398531928563982771955578346563584050107203849193215395533621244999017773 : Int) = (233866563039267744175956529084743192807177217368738206195156494510787907648629755444007611122145819487616006274531646077374748 : Int) * 1 * 233851813138355592579461358763008578662496343124726069398531928563982771955578346563584050107203849193215395533621244999017773 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G030082P01LogY ^ 2) * q11EdgeS001G030082P01LogH1)) = N3.frac (233866563039267744175956529084743192807177217368738206195156494510787907648629755444007611122145819487616006274531646077374748) (233851813138355592579461358763008578662496343124726069398531928563982771955578346563584050107203849193215395533621244999017773) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (233851813138355592579461358763008578662496343124726069398531928563982771955578346563584050107203849193215395533621244999017773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (233851813138355592579461358763008578662496343124726069398531928563982771955578346563584050107203849193215395533621244999017773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (233866563039267744175956529084743192807177217368738206195156494510787907648629755444007611122145819487616006274531646077374748 : Int) * 233851813138355592579461358763008578662496343124726069398531928563982771955578346563584050107203849193215395533621244999017773 = (233866563039267744175956529084743192807177217368738206195156494510787907648629755444007611122145819487616006274531646077374748 : Int) * 233851813138355592579461358763008578662496343124726069398531928563982771955578346563584050107203849193215395533621244999017773 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G030082P01LogY ^ 2) * q11EdgeS001G030082P01LogH1)) = q11EdgeS001G030082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G030082P01LogY ^ 2) 0 5 q11EdgeS001G030082P01LogH1 q11EdgeS001G030082P01LogH0 q11EdgeS001G030082P01LogH1_exact hBridge32
theorem q11EdgeS001G030082P01LogP0_exact : (q11EdgeS001G030082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G030082P01LogP0 := by
  have hBridge1 : q11EdgeS001G030082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G030082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G030082P01LogP1_exact : (q11EdgeS001G030082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G030082P01LogP1 := by
  have hBridge1 : q11EdgeS001G030082P01LogP1 = N3.frac (940611565472760909025) (4971529299626549923728609) := rfl
  have hBridge2 : q11EdgeS001G030082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G030082P01LogY = N3.frac (30669391345) (2229692646897) := rfl
  have hInt4 : (2229692646897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2229692646897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4971529299626549923728609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30669391345 : Int) * (30669391345 : Int) * (4971529299626549923728609 : Int) = (940611565472760909025 : Int) * 2229692646897 * 2229692646897 := rfl
  have hBridge8 : (q11EdgeS001G030082P01LogY * q11EdgeS001G030082P01LogY) = N3.frac (940611565472760909025) (4971529299626549923728609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P01LogY ^ 2) = (q11EdgeS001G030082P01LogY * q11EdgeS001G030082P01LogY) := pow_two q11EdgeS001G030082P01LogY
  have hBridge10 : (q11EdgeS001G030082P01LogY ^ 2) = N3.frac (940611565472760909025) (4971529299626549923728609) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4971529299626549923728609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4971529299626549923728609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (940611565472760909025 : Int) * (4971529299626549923728609 : Int) = (940611565472760909025 : Int) * 1 * 4971529299626549923728609 := rfl
  have hBridge15 : (q11EdgeS001G030082P01LogP0 * (q11EdgeS001G030082P01LogY ^ 2)) = N3.frac (940611565472760909025) (4971529299626549923728609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4971529299626549923728609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4971529299626549923728609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (940611565472760909025 : Int) * 4971529299626549923728609 = (940611565472760909025 : Int) * 4971529299626549923728609 := rfl
  have hBridge19 : (q11EdgeS001G030082P01LogP0 * (q11EdgeS001G030082P01LogY ^ 2)) = q11EdgeS001G030082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P01LogY ^ 2) 0 q11EdgeS001G030082P01LogP0 q11EdgeS001G030082P01LogP1 q11EdgeS001G030082P01LogP0_exact hBridge19
theorem q11EdgeS001G030082P01LogP2_exact : (q11EdgeS001G030082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G030082P01LogP2 := by
  have hBridge1 : q11EdgeS001G030082P01LogP2 = N3.frac (884750117101117982241158625352144326450625) (24716103577045254007598554742954507755225085074881) := rfl
  have hBridge2 : q11EdgeS001G030082P01LogP1 = N3.frac (940611565472760909025) (4971529299626549923728609) := rfl
  have hBridge3 : q11EdgeS001G030082P01LogY = N3.frac (30669391345) (2229692646897) := rfl
  have hInt4 : (2229692646897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2229692646897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4971529299626549923728609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30669391345 : Int) * (30669391345 : Int) * (4971529299626549923728609 : Int) = (940611565472760909025 : Int) * 2229692646897 * 2229692646897 := rfl
  have hBridge8 : (q11EdgeS001G030082P01LogY * q11EdgeS001G030082P01LogY) = N3.frac (940611565472760909025) (4971529299626549923728609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P01LogY ^ 2) = (q11EdgeS001G030082P01LogY * q11EdgeS001G030082P01LogY) := pow_two q11EdgeS001G030082P01LogY
  have hBridge10 : (q11EdgeS001G030082P01LogY ^ 2) = N3.frac (940611565472760909025) (4971529299626549923728609) := hBridge9.trans hBridge8
  have hInt11 : (4971529299626549923728609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4971529299626549923728609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24716103577045254007598554742954507755225085074881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (940611565472760909025 : Int) * (940611565472760909025 : Int) * (24716103577045254007598554742954507755225085074881 : Int) = (884750117101117982241158625352144326450625 : Int) * 4971529299626549923728609 * 4971529299626549923728609 := rfl
  have hBridge15 : (q11EdgeS001G030082P01LogP1 * (q11EdgeS001G030082P01LogY ^ 2)) = N3.frac (884750117101117982241158625352144326450625) (24716103577045254007598554742954507755225085074881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24716103577045254007598554742954507755225085074881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24716103577045254007598554742954507755225085074881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (884750117101117982241158625352144326450625 : Int) * 24716103577045254007598554742954507755225085074881 = (884750117101117982241158625352144326450625 : Int) * 24716103577045254007598554742954507755225085074881 := rfl
  have hBridge19 : (q11EdgeS001G030082P01LogP1 * (q11EdgeS001G030082P01LogY ^ 2)) = q11EdgeS001G030082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P01LogY ^ 2) 1 q11EdgeS001G030082P01LogP1 q11EdgeS001G030082P01LogP2 q11EdgeS001G030082P01LogP1_exact hBridge19
theorem q11EdgeS001G030082P01LogP3_exact : (q11EdgeS001G030082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G030082P01LogP3 := by
  have hBridge1 : q11EdgeS001G030082P01LogP3 = N3.frac (832206192698691118146198157133833109499292438983918826779390625) (122876833105885056958739487511797430495556037788787021280780933795486970529) := rfl
  have hBridge2 : q11EdgeS001G030082P01LogP2 = N3.frac (884750117101117982241158625352144326450625) (24716103577045254007598554742954507755225085074881) := rfl
  have hBridge3 : q11EdgeS001G030082P01LogY = N3.frac (30669391345) (2229692646897) := rfl
  have hInt4 : (2229692646897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2229692646897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4971529299626549923728609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30669391345 : Int) * (30669391345 : Int) * (4971529299626549923728609 : Int) = (940611565472760909025 : Int) * 2229692646897 * 2229692646897 := rfl
  have hBridge8 : (q11EdgeS001G030082P01LogY * q11EdgeS001G030082P01LogY) = N3.frac (940611565472760909025) (4971529299626549923728609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P01LogY ^ 2) = (q11EdgeS001G030082P01LogY * q11EdgeS001G030082P01LogY) := pow_two q11EdgeS001G030082P01LogY
  have hBridge10 : (q11EdgeS001G030082P01LogY ^ 2) = N3.frac (940611565472760909025) (4971529299626549923728609) := hBridge9.trans hBridge8
  have hInt11 : (24716103577045254007598554742954507755225085074881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4971529299626549923728609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (122876833105885056958739487511797430495556037788787021280780933795486970529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (884750117101117982241158625352144326450625 : Int) * (940611565472760909025 : Int) * (122876833105885056958739487511797430495556037788787021280780933795486970529 : Int) = (832206192698691118146198157133833109499292438983918826779390625 : Int) * 24716103577045254007598554742954507755225085074881 * 4971529299626549923728609 := rfl
  have hBridge15 : (q11EdgeS001G030082P01LogP2 * (q11EdgeS001G030082P01LogY ^ 2)) = N3.frac (832206192698691118146198157133833109499292438983918826779390625) (122876833105885056958739487511797430495556037788787021280780933795486970529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (122876833105885056958739487511797430495556037788787021280780933795486970529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (122876833105885056958739487511797430495556037788787021280780933795486970529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (832206192698691118146198157133833109499292438983918826779390625 : Int) * 122876833105885056958739487511797430495556037788787021280780933795486970529 = (832206192698691118146198157133833109499292438983918826779390625 : Int) * 122876833105885056958739487511797430495556037788787021280780933795486970529 := rfl
  have hBridge19 : (q11EdgeS001G030082P01LogP2 * (q11EdgeS001G030082P01LogY ^ 2)) = q11EdgeS001G030082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P01LogY ^ 2) 2 q11EdgeS001G030082P01LogP2 q11EdgeS001G030082P01LogP3 q11EdgeS001G030082P01LogP2_exact hBridge19
theorem q11EdgeS001G030082P01LogP4_exact : (q11EdgeS001G030082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G030082P01LogP4 := by
  have hBridge1 : q11EdgeS001G030082P01LogP4 = N3.frac (782782769710441982247562878324260989189316556854858753538273337432614350010562890625) (610885776031229200407162496049940179404799292088377551323025105548965726195472003695244185377164161) := rfl
  have hBridge2 : q11EdgeS001G030082P01LogP3 = N3.frac (832206192698691118146198157133833109499292438983918826779390625) (122876833105885056958739487511797430495556037788787021280780933795486970529) := rfl
  have hBridge3 : q11EdgeS001G030082P01LogY = N3.frac (30669391345) (2229692646897) := rfl
  have hInt4 : (2229692646897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2229692646897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4971529299626549923728609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30669391345 : Int) * (30669391345 : Int) * (4971529299626549923728609 : Int) = (940611565472760909025 : Int) * 2229692646897 * 2229692646897 := rfl
  have hBridge8 : (q11EdgeS001G030082P01LogY * q11EdgeS001G030082P01LogY) = N3.frac (940611565472760909025) (4971529299626549923728609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P01LogY ^ 2) = (q11EdgeS001G030082P01LogY * q11EdgeS001G030082P01LogY) := pow_two q11EdgeS001G030082P01LogY
  have hBridge10 : (q11EdgeS001G030082P01LogY ^ 2) = N3.frac (940611565472760909025) (4971529299626549923728609) := hBridge9.trans hBridge8
  have hInt11 : (122876833105885056958739487511797430495556037788787021280780933795486970529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4971529299626549923728609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (610885776031229200407162496049940179404799292088377551323025105548965726195472003695244185377164161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (832206192698691118146198157133833109499292438983918826779390625 : Int) * (940611565472760909025 : Int) * (610885776031229200407162496049940179404799292088377551323025105548965726195472003695244185377164161 : Int) = (782782769710441982247562878324260989189316556854858753538273337432614350010562890625 : Int) * 122876833105885056958739487511797430495556037788787021280780933795486970529 * 4971529299626549923728609 := rfl
  have hBridge15 : (q11EdgeS001G030082P01LogP3 * (q11EdgeS001G030082P01LogY ^ 2)) = N3.frac (782782769710441982247562878324260989189316556854858753538273337432614350010562890625) (610885776031229200407162496049940179404799292088377551323025105548965726195472003695244185377164161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (610885776031229200407162496049940179404799292088377551323025105548965726195472003695244185377164161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (610885776031229200407162496049940179404799292088377551323025105548965726195472003695244185377164161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (782782769710441982247562878324260989189316556854858753538273337432614350010562890625 : Int) * 610885776031229200407162496049940179404799292088377551323025105548965726195472003695244185377164161 = (782782769710441982247562878324260989189316556854858753538273337432614350010562890625 : Int) * 610885776031229200407162496049940179404799292088377551323025105548965726195472003695244185377164161 := rfl
  have hBridge19 : (q11EdgeS001G030082P01LogP3 * (q11EdgeS001G030082P01LogY ^ 2)) = q11EdgeS001G030082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P01LogY ^ 2) 3 q11EdgeS001G030082P01LogP3 q11EdgeS001G030082P01LogP4 q11EdgeS001G030082P01LogP3_exact hBridge19
theorem q11EdgeS001G030082P01LogP5_exact : (q11EdgeS001G030082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G030082P01LogP5 := by
  have hBridge1 : q11EdgeS001G030082P01LogP5 = N3.frac (736294526442442523540998123978368445457234221784147163256770690630997003938456646874958308648806650390625) (3037036534264358345187809854065046476136316144476961940240674396934841194228290215111481170223426612898901240696379805182049) := rfl
  have hBridge2 : q11EdgeS001G030082P01LogP4 = N3.frac (782782769710441982247562878324260989189316556854858753538273337432614350010562890625) (610885776031229200407162496049940179404799292088377551323025105548965726195472003695244185377164161) := rfl
  have hBridge3 : q11EdgeS001G030082P01LogY = N3.frac (30669391345) (2229692646897) := rfl
  have hInt4 : (2229692646897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2229692646897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4971529299626549923728609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30669391345 : Int) * (30669391345 : Int) * (4971529299626549923728609 : Int) = (940611565472760909025 : Int) * 2229692646897 * 2229692646897 := rfl
  have hBridge8 : (q11EdgeS001G030082P01LogY * q11EdgeS001G030082P01LogY) = N3.frac (940611565472760909025) (4971529299626549923728609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P01LogY ^ 2) = (q11EdgeS001G030082P01LogY * q11EdgeS001G030082P01LogY) := pow_two q11EdgeS001G030082P01LogY
  have hBridge10 : (q11EdgeS001G030082P01LogY ^ 2) = N3.frac (940611565472760909025) (4971529299626549923728609) := hBridge9.trans hBridge8
  have hInt11 : (610885776031229200407162496049940179404799292088377551323025105548965726195472003695244185377164161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4971529299626549923728609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3037036534264358345187809854065046476136316144476961940240674396934841194228290215111481170223426612898901240696379805182049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (782782769710441982247562878324260989189316556854858753538273337432614350010562890625 : Int) * (940611565472760909025 : Int) * (3037036534264358345187809854065046476136316144476961940240674396934841194228290215111481170223426612898901240696379805182049 : Int) = (736294526442442523540998123978368445457234221784147163256770690630997003938456646874958308648806650390625 : Int) * 610885776031229200407162496049940179404799292088377551323025105548965726195472003695244185377164161 * 4971529299626549923728609 := rfl
  have hBridge15 : (q11EdgeS001G030082P01LogP4 * (q11EdgeS001G030082P01LogY ^ 2)) = N3.frac (736294526442442523540998123978368445457234221784147163256770690630997003938456646874958308648806650390625) (3037036534264358345187809854065046476136316144476961940240674396934841194228290215111481170223426612898901240696379805182049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3037036534264358345187809854065046476136316144476961940240674396934841194228290215111481170223426612898901240696379805182049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3037036534264358345187809854065046476136316144476961940240674396934841194228290215111481170223426612898901240696379805182049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (736294526442442523540998123978368445457234221784147163256770690630997003938456646874958308648806650390625 : Int) * 3037036534264358345187809854065046476136316144476961940240674396934841194228290215111481170223426612898901240696379805182049 = (736294526442442523540998123978368445457234221784147163256770690630997003938456646874958308648806650390625 : Int) * 3037036534264358345187809854065046476136316144476961940240674396934841194228290215111481170223426612898901240696379805182049 := rfl
  have hBridge19 : (q11EdgeS001G030082P01LogP4 * (q11EdgeS001G030082P01LogY ^ 2)) = q11EdgeS001G030082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P01LogY ^ 2) 4 q11EdgeS001G030082P01LogP4 q11EdgeS001G030082P01LogP5 q11EdgeS001G030082P01LogP4_exact hBridge19
theorem q11EdgeS001G030082P01LogP6_exact : (q11EdgeS001G030082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G030082P01LogP6 := by
  have hBridge1 : q11EdgeS001G030082P01LogP6 = N3.frac (692567147166051014121508613827914404575979337634681937874273446396198920573550064725703163540065774312119994098262246337890625) (15098716114131529933440685082140942362040441086769042982171302424523658698202508217039002175437804051164817864092781384835045399751767395406114539841) := rfl
  have hBridge2 : q11EdgeS001G030082P01LogP5 = N3.frac (736294526442442523540998123978368445457234221784147163256770690630997003938456646874958308648806650390625) (3037036534264358345187809854065046476136316144476961940240674396934841194228290215111481170223426612898901240696379805182049) := rfl
  have hBridge3 : q11EdgeS001G030082P01LogY = N3.frac (30669391345) (2229692646897) := rfl
  have hInt4 : (2229692646897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2229692646897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4971529299626549923728609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30669391345 : Int) * (30669391345 : Int) * (4971529299626549923728609 : Int) = (940611565472760909025 : Int) * 2229692646897 * 2229692646897 := rfl
  have hBridge8 : (q11EdgeS001G030082P01LogY * q11EdgeS001G030082P01LogY) = N3.frac (940611565472760909025) (4971529299626549923728609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P01LogY ^ 2) = (q11EdgeS001G030082P01LogY * q11EdgeS001G030082P01LogY) := pow_two q11EdgeS001G030082P01LogY
  have hBridge10 : (q11EdgeS001G030082P01LogY ^ 2) = N3.frac (940611565472760909025) (4971529299626549923728609) := hBridge9.trans hBridge8
  have hInt11 : (3037036534264358345187809854065046476136316144476961940240674396934841194228290215111481170223426612898901240696379805182049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4971529299626549923728609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15098716114131529933440685082140942362040441086769042982171302424523658698202508217039002175437804051164817864092781384835045399751767395406114539841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (736294526442442523540998123978368445457234221784147163256770690630997003938456646874958308648806650390625 : Int) * (940611565472760909025 : Int) * (15098716114131529933440685082140942362040441086769042982171302424523658698202508217039002175437804051164817864092781384835045399751767395406114539841 : Int) = (692567147166051014121508613827914404575979337634681937874273446396198920573550064725703163540065774312119994098262246337890625 : Int) * 3037036534264358345187809854065046476136316144476961940240674396934841194228290215111481170223426612898901240696379805182049 * 4971529299626549923728609 := rfl
  have hBridge15 : (q11EdgeS001G030082P01LogP5 * (q11EdgeS001G030082P01LogY ^ 2)) = N3.frac (692567147166051014121508613827914404575979337634681937874273446396198920573550064725703163540065774312119994098262246337890625) (15098716114131529933440685082140942362040441086769042982171302424523658698202508217039002175437804051164817864092781384835045399751767395406114539841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15098716114131529933440685082140942362040441086769042982171302424523658698202508217039002175437804051164817864092781384835045399751767395406114539841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15098716114131529933440685082140942362040441086769042982171302424523658698202508217039002175437804051164817864092781384835045399751767395406114539841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (692567147166051014121508613827914404575979337634681937874273446396198920573550064725703163540065774312119994098262246337890625 : Int) * 15098716114131529933440685082140942362040441086769042982171302424523658698202508217039002175437804051164817864092781384835045399751767395406114539841 = (692567147166051014121508613827914404575979337634681937874273446396198920573550064725703163540065774312119994098262246337890625 : Int) * 15098716114131529933440685082140942362040441086769042982171302424523658698202508217039002175437804051164817864092781384835045399751767395406114539841 := rfl
  have hBridge19 : (q11EdgeS001G030082P01LogP5 * (q11EdgeS001G030082P01LogY ^ 2)) = q11EdgeS001G030082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P01LogY ^ 2) 5 q11EdgeS001G030082P01LogP5 q11EdgeS001G030082P01LogP6 q11EdgeS001G030082P01LogP5_exact hBridge19
def q11EdgeS001G030082P01LogPositive : QI := ⟨((1554496211689 : Rat) / 1099511627776), ((1554496211691 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G030082P01LogPositive_exact : logPos q11EdgeS001G030082P01LogArgument q11EdgeS001G030082P01LogK = q11EdgeS001G030082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G030082P01LogArgument q11EdgeS001G030082P01LogK q11EdgeS001G030082P01LogDown q11EdgeS001G030082P01LogUp q11EdgeS001G030082P01LogY q11EdgeS001G030082P01LogH0 q11EdgeS001G030082P01LogP6 q11EdgeS001G030082P01LogPositive
    q11EdgeS001G030082P01LogDown_exact q11EdgeS001G030082P01LogUp_exact q11EdgeS001G030082P01LogY_exact q11EdgeS001G030082P01LogH0_exact q11EdgeS001G030082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082P01LogDown = N3.frac (1130181019121) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G030082P01LogUp = N3.frac (565090509561) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G030082P01LogY = N3.frac (30669391345) (2229692646897) := rfl
  have hBridge7 : q11EdgeS001G030082P01LogH0 = N3.frac (233866563039267744175956529084743192807177217368738206195156494510787907648629755444007611122145819487616006274531646077374748) (233851813138355592579461358763008578662496343124726069398531928563982771955578346563584050107203849193215395533621244999017773) := rfl
  have hBridge8 : q11EdgeS001G030082P01LogP6 = N3.frac (692567147166051014121508613827914404575979337634681937874273446396198920573550064725703163540065774312119994098262246337890625) (15098716114131529933440685082140942362040441086769042982171302424523658698202508217039002175437804051164817864092781384835045399751767395406114539841) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1130181019121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1130181019120 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G030082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2229692646897 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2229692646896 rfl
  have hInt15 : (0 : Int) * 2229692646897 ≤ (30669391345 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30669391345 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G030082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2229692646897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (233851813138355592579461358763008578662496343124726069398531928563982771955578346563584050107203849193215395533621244999017773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (521417668218122721692502128818824723489099307327353597485271568565792867021940624453816504794462827115167253241610745517332462445516300381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (30669391345 : Int) * (233866563039267744175956529084743192807177217368738206195156494510787907648629755444007611122145819487616006274531646077374748 : Int) * (521417668218122721692502128818824723489099307327353597485271568565792867021940624453816504794462827115167253241610745517332462445516300381 : Int) = (7172545144361415048367755330207863649028107204249963214652557973669698663969544722723913660663664734021422677519586560134040296632756060 : Int) * 2229692646897 * 233851813138355592579461358763008578662496343124726069398531928563982771955578346563584050107203849193215395533621244999017773 := rfl
  have hBridge21 : (q11EdgeS001G030082P01LogY * q11EdgeS001G030082P01LogH0) = N3.frac (7172545144361415048367755330207863649028107204249963214652557973669698663969544722723913660663664734021422677519586560134040296632756060) (521417668218122721692502128818824723489099307327353597485271568565792867021940624453816504794462827115167253241610745517332462445516300381) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (521417668218122721692502128818824723489099307327353597485271568565792867021940624453816504794462827115167253241610745517332462445516300381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (521417668218122721692502128818824723489099307327353597485271568565792867021940624453816504794462827115167253241610745517332462445516300381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (7172545144361415048367755330207863649028107204249963214652557973669698663969544722723913660663664734021422677519586560134040296632756060 : Int) * (521417668218122721692502128818824723489099307327353597485271568565792867021940624453816504794462827115167253241610745517332462445516300381 : Int) = (14345090288722830096735510660415727298056214408499926429305115947339397327939089445447827321327329468042845355039173120268080593265512120 : Int) * 1 * 521417668218122721692502128818824723489099307327353597485271568565792867021940624453816504794462827115167253241610745517332462445516300381 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G030082P01LogY * q11EdgeS001G030082P01LogH0)) = N3.frac (14345090288722830096735510660415727298056214408499926429305115947339397327939089445447827321327329468042845355039173120268080593265512120) (521417668218122721692502128818824723489099307327353597485271568565792867021940624453816504794462827115167253241610745517332462445516300381) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2229692646897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (15098716114131529933440685082140942362040441086769042982171302424523658698202508217039002175437804051164817864092781384835045399751767395406114539841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (33665496297264317323697547355147859638831866344515458692637093683210030127193787842574084916435658474638912359391943739543621553099681710616923126596436451523377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (30669391345 : Int) * (692567147166051014121508613827914404575979337634681937874273446396198920573550064725703163540065774312119994098262246337890625 : Int) * (33665496297264317323697547355147859638831866344515458692637093683210030127193787842574084916435658474638912359391943739543621553099681710616923126596436451523377 : Int) = (21240612869125826250326669059276785359103369092551946997269069735066904615536778791022670402914812819418856275598695217375560679931640625 : Int) * 2229692646897 * 15098716114131529933440685082140942362040441086769042982171302424523658698202508217039002175437804051164817864092781384835045399751767395406114539841 := rfl
  have hBridge31 : (q11EdgeS001G030082P01LogY * q11EdgeS001G030082P01LogP6) = N3.frac (21240612869125826250326669059276785359103369092551946997269069735066904615536778791022670402914812819418856275598695217375560679931640625) (33665496297264317323697547355147859638831866344515458692637093683210030127193787842574084916435658474638912359391943739543621553099681710616923126596436451523377) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2229692646897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2229692646897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4971529299626549923728609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (30669391345 : Int) * (30669391345 : Int) * (4971529299626549923728609 : Int) = (940611565472760909025 : Int) * 2229692646897 * 2229692646897 := rfl
  have hBridge36 : (q11EdgeS001G030082P01LogY * q11EdgeS001G030082P01LogY) = N3.frac (940611565472760909025) (4971529299626549923728609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G030082P01LogY ^ 2) = (q11EdgeS001G030082P01LogY * q11EdgeS001G030082P01LogY) := pow_two q11EdgeS001G030082P01LogY
  have hBridge38 : (q11EdgeS001G030082P01LogY ^ 2) = N3.frac (940611565472760909025) (4971529299626549923728609) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4971529299626549923728609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4971529299626549923728609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4971529299626549923728609 - (940611565472760909025 : Int) * 1) * (4971529299626549923728609 : Int) = (4970588688061077162819584 : Int) * 1 * 4971529299626549923728609 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G030082P01LogY ^ 2)) = N3.frac (4970588688061077162819584) (4971529299626549923728609) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (33665496297264317323697547355147859638831866344515458692637093683210030127193787842574084916435658474638912359391943739543621553099681710616923126596436451523377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4971529299626549923728609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (33659126797404995179990771518446035473668633757687998317405280970423622124922106072295672770889763512066388977284906327914150240162900374858828756895545847447552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4970588688061077162819584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (21240612869125826250326669059276785359103369092551946997269069735066904615536778791022670402914812819418856275598695217375560679931640625 : Int) * 4971529299626549923728609 * (33659126797404995179990771518446035473668633757687998317405280970423622124922106072295672770889763512066388977284906327914150240162900374858828756895545847447552 : Int) = (21240612869125826250326669059276785359103369092551946997269069735066904615536778791022670402914812819418856275598695217375560679931640625 : Int) * 33665496297264317323697547355147859638831866344515458692637093683210030127193787842574084916435658474638912359391943739543621553099681710616923126596436451523377 * (4970588688061077162819584 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G030082P01LogY * q11EdgeS001G030082P01LogP6) / ((1 : Rat) - (q11EdgeS001G030082P01LogY ^ 2))) = N3.frac (21240612869125826250326669059276785359103369092551946997269069735066904615536778791022670402914812819418856275598695217375560679931640625) (33659126797404995179990771518446035473668633757687998317405280970423622124922106072295672770889763512066388977284906327914150240162900374858828756895545847447552) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (33659126797404995179990771518446035473668633757687998317405280970423622124922106072295672770889763512066388977284906327914150240162900374858828756895545847447552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (16829563398702497589995385759223017736834316878843999158702640485211811062461053036147836385444881756033194488642453163957075120081450187429414378447772923723776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (21240612869125826250326669059276785359103369092551946997269069735066904615536778791022670402914812819418856275598695217375560679931640625 : Int) * (16829563398702497589995385759223017736834316878843999158702640485211811062461053036147836385444881756033194488642453163957075120081450187429414378447772923723776 : Int) = (21240612869125826250326669059276785359103369092551946997269069735066904615536778791022670402914812819418856275598695217375560679931640625 : Int) * 1 * 33659126797404995179990771518446035473668633757687998317405280970423622124922106072295672770889763512066388977284906327914150240162900374858828756895545847447552 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G030082P01LogY * q11EdgeS001G030082P01LogP6) / ((1 : Rat) - (q11EdgeS001G030082P01LogY ^ 2)))) = N3.frac (21240612869125826250326669059276785359103369092551946997269069735066904615536778791022670402914812819418856275598695217375560679931640625) (16829563398702497589995385759223017736834316878843999158702640485211811062461053036147836385444881756033194488642453163957075120081450187429414378447772923723776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS001G030082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G030082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G030082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G030082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((565090509561 : Int) * 1099511627776 - (1130181019121 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G030082P01LogUp - q11EdgeS001G030082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1130181019121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1130181019121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1130181019121 : Int) = (1 : Int) * 1099511627776 * (1130181019121 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G030082P01LogUp - q11EdgeS001G030082P01LogDown) / q11EdgeS001G030082P01LogDown) = N3.frac (1) (1130181019121) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (521417668218122721692502128818824723489099307327353597485271568565792867021940624453816504794462827115167253241610745517332462445516300381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (16829563398702497589995385759223017736834316878843999158702640485211811062461053036147836385444881756033194488642453163957075120081450187429414378447772923723776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (801407780890595123333113607582048463658776994230666626604887642152943383926716811245135065973565797906342594697259674474146434289592866068067351354655853510656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((14345090288722830096735510660415727298056214408499926429305115947339397327939089445447827321327329468042845355039173120268080593265512120 : Int) * 16829563398702497589995385759223017736834316878843999158702640485211811062461053036147836385444881756033194488642453163957075120081450187429414378447772923723776 - (21240612869125826250326669059276785359103369092551946997269069735066904615536778791022670402914812819418856275598695217375560679931640625 : Int) * 521417668218122721692502128818824723489099307327353597485271568565792867021940624453816504794462827115167253241610745517332462445516300381) * (801407780890595123333113607582048463658776994230666626604887642152943383926716811245135065973565797906342594697259674474146434289592866068067351354655853510656 : Int) = (22048096326017473921274632501018361331332804128817124881810676475825637870109437508345417064338252978070394123104135284703493160472642557069001571234513126995 : Int) * 521417668218122721692502128818824723489099307327353597485271568565792867021940624453816504794462827115167253241610745517332462445516300381 * 16829563398702497589995385759223017736834316878843999158702640485211811062461053036147836385444881756033194488642453163957075120081450187429414378447772923723776 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G030082P01LogY * q11EdgeS001G030082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G030082P01LogY * q11EdgeS001G030082P01LogP6) / ((1 : Rat) - (q11EdgeS001G030082P01LogY ^ 2))))) = N3.frac (22048096326017473921274632501018361331332804128817124881810676475825637870109437508345417064338252978070394123104135284703493160472642557069001571234513126995) (801407780890595123333113607582048463658776994230666626604887642152943383926716811245135065973565797906342594697259674474146434289592866068067351354655853510656) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G030082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (801407780890595123333113607582048463658776994230666626604887642152943383926716811245135065973565797906342594697259674474146434289592866068067351354655853510656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (382141008801744043032223514357589942769421097865422547628825970722648326838835149405066998469145678475543305729513013112138001580044205698045421292617728000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((22048096326017473921274632501018361331332804128817124881810676475825637870109437508345417064338252978070394123104135284703493160472642557069001571234513126995 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 801407780890595123333113607582048463658776994230666626604887642152943383926716811245135065973565797906342594697259674474146434289592866068067351354655853510656) * (382141008801744043032223514357589942769421097865422547628825970722648326838835149405066998469145678475543305729513013112138001580044205698045421292617728000000000000000000000 : Int) = (540273277250411189137184944272674815400718118727087753424156217305683201974263437535723531300023034481803397885623988825214407234712163598047646904569582493190986964849948527 : Int) * 801407780890595123333113607582048463658776994230666626604887642152943383926716811245135065973565797906342594697259674474146434289592866068067351354655853510656 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G030082P01LogY * q11EdgeS001G030082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G030082P01LogY * q11EdgeS001G030082P01LogP6) / ((1 : Rat) - (q11EdgeS001G030082P01LogY ^ 2))))) + ((q11EdgeS001G030082P01LogK : Rat) * L2.lo)) = N3.frac (540273277250411189137184944272674815400718118727087753424156217305683201974263437535723531300023034481803397885623988825214407234712163598047646904569582493190986964849948527) (382141008801744043032223514357589942769421097865422547628825970722648326838835149405066998469145678475543305729513013112138001580044205698045421292617728000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (521417668218122721692502128818824723489099307327353597485271568565792867021940624453816504794462827115167253241610745517332462445516300381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (16829563398702497589995385759223017736834316878843999158702640485211811062461053036147836385444881756033194488642453163957075120081450187429414378447772923723776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (16829563398702497589995385759223017736834316878843999158702640485211811062461053036147836385444881756033194488642453163957075120081450187429414378447772923723776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((14345090288722830096735510660415727298056214408499926429305115947339397327939089445447827321327329468042845355039173120268080593265512120 : Int) * 16829563398702497589995385759223017736834316878843999158702640485211811062461053036147836385444881756033194488642453163957075120081450187429414378447772923723776 + (21240612869125826250326669059276785359103369092551946997269069735066904615536778791022670402914812819418856275598695217375560679931640625 : Int) * 521417668218122721692502128818824723489099307327353597485271568565792867021940624453816504794462827115167253241610745517332462445516300381) * (16829563398702497589995385759223017736834316878843999158702640485211811062461053036147836385444881756033194488642453163957075120081450187429414378447772923723776 : Int) = (463010022846366952346809763747123839610489540043278176088742412730523499166292725814723892160334386097060321925992670604412194082476691088883784117284638948145 : Int) * 521417668218122721692502128818824723489099307327353597485271568565792867021940624453816504794462827115167253241610745517332462445516300381 * 16829563398702497589995385759223017736834316878843999158702640485211811062461053036147836385444881756033194488642453163957075120081450187429414378447772923723776 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G030082P01LogY * q11EdgeS001G030082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G030082P01LogY * q11EdgeS001G030082P01LogP6) / ((1 : Rat) - (q11EdgeS001G030082P01LogY ^ 2))))) = N3.frac (463010022846366952346809763747123839610489540043278176088742412730523499166292725814723892160334386097060321925992670604412194082476691088883784117284638948145) (16829563398702497589995385759223017736834316878843999158702640485211811062461053036147836385444881756033194488642453163957075120081450187429414378447772923723776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (16829563398702497589995385759223017736834316878843999158702640485211811062461053036147836385444881756033194488642453163957075120081450187429414378447772923723776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1130181019121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (16829563398702497589995385759223017736834316878843999158702640485211811062461053036147836385444881756033194488642453163957075120081450187429414378447772923723776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((463010022846366952346809763747123839610489540043278176088742412730523499166292725814723892160334386097060321925992670604412194082476691088883784117284638948145 : Int) * 1130181019121 + (1 : Int) * 16829563398702497589995385759223017736834316878843999158702640485211811062461053036147836385444881756033194488642453163957075120081450187429414378447772923723776) * (16829563398702497589995385759223017736834316878843999158702640485211811062461053036147836385444881756033194488642453163957075120081450187429414378447772923723776 : Int) = (463010022861257985830801306997800578347942298794310193792420663069779614556920977995797758277208092489844081181912681431169966638838642024074330017145799441201 : Int) * 16829563398702497589995385759223017736834316878843999158702640485211811062461053036147836385444881756033194488642453163957075120081450187429414378447772923723776 * 1130181019121 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G030082P01LogY * q11EdgeS001G030082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G030082P01LogY * q11EdgeS001G030082P01LogP6) / ((1 : Rat) - (q11EdgeS001G030082P01LogY ^ 2))))) + ((q11EdgeS001G030082P01LogUp - q11EdgeS001G030082P01LogDown) / q11EdgeS001G030082P01LogDown)) = N3.frac (463010022861257985830801306997800578347942298794310193792420663069779614556920977995797758277208092489844081181912681431169966638838642024074330017145799441201) (16829563398702497589995385759223017736834316878843999158702640485211811062461053036147836385444881756033194488642453163957075120081450187429414378447772923723776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G030082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (16829563398702497589995385759223017736834316878843999158702640485211811062461053036147836385444881756033194488642453163957075120081450187429414378447772923723776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (8024961184836624903676693801509388798157843055173873500205345385175614863615538137506406967852059247986409420319773275354898033180928319658953847144972288000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((463010022861257985830801306997800578347942298794310193792420663069779614556920977995797758277208092489844081181912681431169966638838642024074330017145799441201 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 16829563398702497589995385759223017736834316878843999158702640485211811062461053036147836385444881756033194488642453163957075120081450187429414378447772923723776) * (8024961184836624903676693801509388798157843055173873500205345385175614863615538137506406967852059247986409420319773275354898033180928319658953847144972288000000000000000000000 : Int) = (11345738822265735569986168115878924946490348372567814287374764604077882825719532451126212501250291313659622014285512023750667541040950204967006989520470626120154660872642769893 : Int) * 16829563398702497589995385759223017736834316878843999158702640485211811062461053036147836385444881756033194488642453163957075120081450187429414378447772923723776 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G030082P01LogY * q11EdgeS001G030082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G030082P01LogY * q11EdgeS001G030082P01LogP6) / ((1 : Rat) - (q11EdgeS001G030082P01LogY ^ 2))))) + ((q11EdgeS001G030082P01LogUp - q11EdgeS001G030082P01LogDown) / q11EdgeS001G030082P01LogDown)) + ((q11EdgeS001G030082P01LogK : Rat) * L2.hi)) = N3.frac (11345738822265735569986168115878924946490348372567814287374764604077882825719532451126212501250291313659622014285512023750667541040950204967006989520470626120154660872642769893) (8024961184836624903676693801509388798157843055173873500205345385175614863615538137506406967852059247986409420319773275354898033180928319658953847144972288000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (382141008801744043032223514357589942769421097865422547628825970722648326838835149405066998469145678475543305729513013112138001580044205698045421292617728000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1554496211689 : Int) * 382141008801744043032223514357589942769421097865422547628825970722648326838835149405066998469145678475543305729513013112138001580044205698045421292617728000000000000000000000 ≤ (540273277250411189137184944272674815400718118727087753424156217305683201974263437535723531300023034481803397885623988825214407234712163598047646904569582493190986964849948527 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 149835983735977424428868159612478577566010239135779066067668594138624467791706788074292526884933268638321217039219251291507829749505992423513661702911922174164600511583485952 rfl
  have hInt114 : (540273277250411189137184944272674815400718118727087753424156217305683201974263437535723531300023034481803397885623988825214407234712163598047646904569582493190986964849948527 : Int) * 1099511627776 < ((1554496211689 : Int)+1) * 382141008801744043032223514357589942769421097865422547628825970722648326838835149405066998469145678475543305729513013112138001580044205698045421292617728000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 232305025065766618603355354745111365203410858729643481561157376584023859047128361330774471584212409837222088690293761820630171830538213274531759589705805825835399488416514047 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G030082P01LogY * q11EdgeS001G030082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G030082P01LogY * q11EdgeS001G030082P01LogP6) / ((1 : Rat) - (q11EdgeS001G030082P01LogY ^ 2))))) + ((q11EdgeS001G030082P01LogK : Rat) * L2.lo))) = N3.frac (1554496211689) 1099511627776 := root129_rdn_cert (1554496211689 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (8024961184836624903676693801509388798157843055173873500205345385175614863615538137506406967852059247986409420319773275354898033180928319658953847144972288000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1554496211691 : Int)-1) * 8024961184836624903676693801509388798157843055173873500205345385175614863615538137506406967852059247986409420319773275354898033180928319658953847144972288000000000000000000000 < (11345738822265735569986168115878924946490348372567814287374764604077882825719532451126212501250291313659622014285512023750667541040950204967006989520470626120154660872642769893 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2928784654543207904378070144847557465987981725407037230983922329867592401009137041942520115780680039530785908824207950557452069753587247011287872933507816952708552009835347967 rfl
  have hInt118 : (11345738822265735569986168115878924946490348372567814287374764604077882825719532451126212501250291313659622014285512023750667541040950204967006989520470626120154660872642769893 : Int) * 1099511627776 ≤ (1554496211691 : Int) * 8024961184836624903676693801509388798157843055173873500205345385175614863615538137506406967852059247986409420319773275354898033180928319658953847144972288000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5096176530293416999298623656661831332169861329766836269221423055308022462606401095563886852071379208455623511495565324797445963427341072647665974211464471047291447990164652032 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G030082P01LogY * q11EdgeS001G030082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G030082P01LogY * q11EdgeS001G030082P01LogP6) / ((1 : Rat) - (q11EdgeS001G030082P01LogY ^ 2))))) + ((q11EdgeS001G030082P01LogUp - q11EdgeS001G030082P01LogDown) / q11EdgeS001G030082P01LogDown)) + ((q11EdgeS001G030082P01LogK : Rat) * L2.hi))) = N3.frac (1554496211691) 1099511627776 := root129_rup_cert (1554496211691 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G030082P01LogPositive.lo = N3.frac (1554496211689) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G030082P01LogPositive.hi = N3.frac (1554496211691) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1554496211689 : Int) * 1099511627776 = (1554496211689 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G030082P01LogY * q11EdgeS001G030082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G030082P01LogY * q11EdgeS001G030082P01LogP6) / ((1 : Rat) - (q11EdgeS001G030082P01LogY ^ 2))))) + ((q11EdgeS001G030082P01LogK : Rat) * L2.lo))) = q11EdgeS001G030082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1554496211691 : Int) * 1099511627776 = (1554496211691 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G030082P01LogY * q11EdgeS001G030082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G030082P01LogY * q11EdgeS001G030082P01LogP6) / ((1 : Rat) - (q11EdgeS001G030082P01LogY ^ 2))))) + ((q11EdgeS001G030082P01LogUp - q11EdgeS001G030082P01LogDown) / q11EdgeS001G030082P01LogDown)) + ((q11EdgeS001G030082P01LogK : Rat) * L2.hi))) = q11EdgeS001G030082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G030082P01LogValue : QI := ⟨((1554496211689 : Rat) / 1099511627776), ((1554496211691 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G030082P01LogValue_exact : logI q11EdgeS001G030082P01LogArgument = q11EdgeS001G030082P01LogValue := by
  refine q11LogI082_exact q11EdgeS001G030082P01LogArgument q11EdgeS001G030082P01LogK q11EdgeS001G030082P01LogPositive q11EdgeS001G030082P01LogValue q11EdgeS001G030082P01LogK_exact q11EdgeS001G030082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082P01LogArgument = N3.frac (41357002478406981699204878587800566053649) (10058677403360180622001898626804506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (10058677403360180622001898626804506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10058677403360180622001898626804506249999 rfl
  have hInt7 : (0 : Int) * 10058677403360180622001898626804506250000 < (41357002478406981699204878587800566053649 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41357002478406981699204878587800566053648 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G030082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G030082P01LogPositive.lo = N3.frac (1554496211689) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G030082P01LogPositive.hi = N3.frac (1554496211691) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G030082P01LogValue.lo = N3.frac (1554496211689) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G030082P01LogValue.hi = N3.frac (1554496211691) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1554496211689 : Int) * 1099511627776 = (1554496211689 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G030082P01LogPositive.lo = q11EdgeS001G030082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1554496211691 : Int) * 1099511627776 = (1554496211691 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G030082P01LogPositive.hi = q11EdgeS001G030082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G030082P01AtanMagnitude : Rat := ((202986138513462376343 : Rat) / 12394758965000000000)
def q11EdgeS001G030082P01AtanReduced : Rat := ((12394758965000000000 : Rat) / 202986138513462376343)
def q11EdgeS001G030082P01AtanRatio : Rat := ((12394758965000000000 : Rat) / 202986138513462376343)
def q11EdgeS001G030082P01AtanDown : Rat := ((67138483963 : Rat) / 1099511627776)
def q11EdgeS001G030082P01AtanUp : Rat := ((16784620991 : Rat) / 274877906944)
def q11EdgeS001G030082P01AtanIndex : Nat := 0
theorem q11EdgeS001G030082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G030082P01AtanArgument = q11EdgeS001G030082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS001G030082P01AtanArgument = N3.frac (202986138513462376343) (12394758965000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12394758965000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12394758964999999999 rfl
  have hInt5 : (0 : Int) * 12394758965000000000 ≤ (202986138513462376343 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 202986138513462376343 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G030082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G030082P01AtanMagnitude = N3.frac (202986138513462376343) (12394758965000000000) := rfl
  have hInt8 : (12394758965000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12394758965000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (202986138513462376343 : Int) * 12394758965000000000 = (202986138513462376343 : Int) * 12394758965000000000 := rfl
  have hBridge11 : q11EdgeS001G030082P01AtanArgument = q11EdgeS001G030082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G030082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS001G030082P01AtanMagnitude = q11EdgeS001G030082P01AtanReduced := by
  have hBridge1 : q11EdgeS001G030082P01AtanMagnitude = N3.frac (202986138513462376343) (12394758965000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12394758965000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12394758964999999999 rfl
  have hInt5 : (1 : Int) * 12394758965000000000 < (202986138513462376343 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 190591379548462376342 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G030082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (12394758965000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (202986138513462376343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (202986138513462376343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 12394758965000000000 * (202986138513462376343 : Int) = (12394758965000000000 : Int) * 1 * (202986138513462376343 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G030082P01AtanMagnitude) = N3.frac (12394758965000000000) (202986138513462376343) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G030082P01AtanReduced = N3.frac (12394758965000000000) (202986138513462376343) := rfl
  have hInt14 : (202986138513462376343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (202986138513462376343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (12394758965000000000 : Int) * 202986138513462376343 = (12394758965000000000 : Int) * 202986138513462376343 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G030082P01AtanMagnitude) = q11EdgeS001G030082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G030082P01AtanIndex_exact : atIdx q11EdgeS001G030082P01AtanReduced = q11EdgeS001G030082P01AtanIndex := by
  have hBridge1 : q11EdgeS001G030082P01AtanReduced = N3.frac (12394758965000000000) (202986138513462376343) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (202986138513462376343 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 202986138513462376342 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (12394758965000000000 : Int) * 8 < (1 : Int) * 202986138513462376343 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 103828066793462376342 rfl
  have hBridge13 : q11EdgeS001G030082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G030082P01AtanIndex]
theorem q11EdgeS001G030082P01AtanRatio_exact : (q11EdgeS001G030082P01AtanReduced - (q11EdgeS001G030082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS001G030082P01AtanReduced * ((q11EdgeS001G030082P01AtanIndex : Rat) / 4)) = q11EdgeS001G030082P01AtanRatio := by
  have hBridge1 : q11EdgeS001G030082P01AtanReduced = N3.frac (12394758965000000000) (202986138513462376343) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G030082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G030082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G030082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G030082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (202986138513462376343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (202986138513462376343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((12394758965000000000 : Int) * 1 - (0 : Int) * 202986138513462376343) * (202986138513462376343 : Int) = (12394758965000000000 : Int) * 202986138513462376343 * 1 := rfl
  have hBridge16 : (q11EdgeS001G030082P01AtanReduced - ((q11EdgeS001G030082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (12394758965000000000) (202986138513462376343) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (202986138513462376343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12394758965000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 202986138513462376343 * 1 := rfl
  have hBridge22 : (q11EdgeS001G030082P01AtanReduced * ((q11EdgeS001G030082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G030082P01AtanReduced * ((q11EdgeS001G030082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (202986138513462376343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (202986138513462376343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (12394758965000000000 : Int) * 1 * (202986138513462376343 : Int) = (12394758965000000000 : Int) * 202986138513462376343 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G030082P01AtanReduced - ((q11EdgeS001G030082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G030082P01AtanReduced * ((q11EdgeS001G030082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (12394758965000000000) (202986138513462376343) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G030082P01AtanRatio = N3.frac (12394758965000000000) (202986138513462376343) := rfl
  have hInt35 : (202986138513462376343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (202986138513462376343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (12394758965000000000 : Int) * 202986138513462376343 = (12394758965000000000 : Int) * 202986138513462376343 := rfl
  have hBridge38 : ((q11EdgeS001G030082P01AtanReduced - ((q11EdgeS001G030082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G030082P01AtanReduced * ((q11EdgeS001G030082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G030082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G030082P01AtanDown_exact : rdn q11EdgeS001G030082P01AtanRatio = q11EdgeS001G030082P01AtanDown := by
  have hBridge1 : q11EdgeS001G030082P01AtanRatio = N3.frac (12394758965000000000) (202986138513462376343) := rfl
  have hInt2 : 0 < (202986138513462376343 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (67138483963 : Int) * 202986138513462376343 ≤ (12394758965000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 200928598131623912691 rfl
  have hInt4 : (12394758965000000000 : Int) * 1099511627776 < ((67138483963 : Int)+1) * 202986138513462376343 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2057540381838463651 rfl
  have hBridge5 : (rdn q11EdgeS001G030082P01AtanRatio) = N3.frac (67138483963) 1099511627776 := root129_rdn_cert (67138483963 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G030082P01AtanDown = N3.frac (67138483963) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (67138483963 : Int) * 1099511627776 = (67138483963 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G030082P01AtanRatio) = q11EdgeS001G030082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G030082P01AtanUp_exact : rup q11EdgeS001G030082P01AtanRatio = q11EdgeS001G030082P01AtanUp := by
  have hBridge1 : q11EdgeS001G030082P01AtanRatio = N3.frac (12394758965000000000) (202986138513462376343) := rfl
  have hInt2 : 0 < (202986138513462376343 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((67138483964 : Int)-1) * 202986138513462376343 < (12394758965000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200928598131623912690 rfl
  have hInt4 : (12394758965000000000 : Int) * 1099511627776 ≤ (67138483964 : Int) * 202986138513462376343 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2057540381838463652 rfl
  have hBridge5 : (rup q11EdgeS001G030082P01AtanRatio) = N3.frac (67138483964) 1099511627776 := root129_rup_cert (67138483964 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G030082P01AtanUp = N3.frac (16784620991) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (67138483964 : Int) * 274877906944 = (16784620991 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G030082P01AtanRatio) = q11EdgeS001G030082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G030082P01AtanH0 : Rat := ((8936400156493753761628463140066808552489032858086563476559697148258156184761823893899484836897998087247989597154342965043613 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G030082P01AtanH1 : Rat := ((2461560494236472357159058942475787413519397182114697895869951985354680548905952832662921951306859483 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G030082P01AtanH2 : Rat := ((1221173468167352797780348012888930915496810343851665762163417100189353004013 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G030082P01AtanH3 : Rat := ((144270344116506946418253019012297540672219239024079 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G030082P01AtanH4 : Rat := ((13257615831501270848099615 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G030082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G030082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G030082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G030082P01AtanP1 : Rat := ((4507576028850008185369 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G030082P01AtanP2 : Rat := ((20318241655863209824668683383858300265666161 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G030082P01AtanP3 : Rat := ((91586019036350701972599753025755916641098615049036132125558598409 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G030082P01AtanP4 : Rat := ((412830943986054950658922109809236681259342750602650777099418901918247928551109100477921 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G030082P01AtanP5 : Rat := ((1860866867079061743442637958746008130831352459844376977226276333220272340621544669062491454747367519859737849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G030082P01AtanP6 : Rat := ((8387998882926793164373090453925145317484624712873823718904638445877908231122640235012981165109664624537447096402389610432537331281 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G030082P01AtanH6_exact : hsum (-q11EdgeS001G030082P01AtanDown ^ 2) 6 0 = q11EdgeS001G030082P01AtanH6 := by
  have hBridge1 : q11EdgeS001G030082P01AtanDown = N3.frac (67138483963) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67138483963 : Int) * (67138483963 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4507576028850008185369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G030082P01AtanDown * q11EdgeS001G030082P01AtanDown) = N3.frac (4507576028850008185369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P01AtanDown ^ 2) = (q11EdgeS001G030082P01AtanDown * q11EdgeS001G030082P01AtanDown) := pow_two q11EdgeS001G030082P01AtanDown
  have hBridge8 : (q11EdgeS001G030082P01AtanDown ^ 2) = N3.frac (4507576028850008185369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082P01AtanDown ^ 2)) = N3.frac (-4507576028850008185369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4507576028850008185369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G030082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G030082P01AtanH5_exact : hsum (-q11EdgeS001G030082P01AtanDown ^ 2) 5 1 = q11EdgeS001G030082P01AtanH5 := by
  have hBridge1 : q11EdgeS001G030082P01AtanDown = N3.frac (67138483963) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67138483963 : Int) * (67138483963 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4507576028850008185369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G030082P01AtanDown * q11EdgeS001G030082P01AtanDown) = N3.frac (4507576028850008185369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P01AtanDown ^ 2) = (q11EdgeS001G030082P01AtanDown * q11EdgeS001G030082P01AtanDown) := pow_two q11EdgeS001G030082P01AtanDown
  have hBridge8 : (q11EdgeS001G030082P01AtanDown ^ 2) = N3.frac (4507576028850008185369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082P01AtanDown ^ 2)) = N3.frac (-4507576028850008185369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4507576028850008185369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G030082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4507576028850008185369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G030082P01AtanDown ^ 2)) * q11EdgeS001G030082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G030082P01AtanDown ^ 2)) * q11EdgeS001G030082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G030082P01AtanDown ^ 2)) * q11EdgeS001G030082P01AtanH6)) = q11EdgeS001G030082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G030082P01AtanDown ^ 2) 5 0 q11EdgeS001G030082P01AtanH6 q11EdgeS001G030082P01AtanH5 q11EdgeS001G030082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9c5636d3ca511069 : q11EdgeS001G030082P01AtanH4 = N3.frac (13257615831501270848099615) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G030082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P01AtanH4_exact : hsum (-q11EdgeS001G030082P01AtanDown ^ 2) 4 2 = q11EdgeS001G030082P01AtanH4 := by
  have hBridge1 : q11EdgeS001G030082P01AtanDown = N3.frac (67138483963) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67138483963 : Int) * (67138483963 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4507576028850008185369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G030082P01AtanDown * q11EdgeS001G030082P01AtanDown) = N3.frac (4507576028850008185369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P01AtanDown ^ 2) = (q11EdgeS001G030082P01AtanDown * q11EdgeS001G030082P01AtanDown) := pow_two q11EdgeS001G030082P01AtanDown
  have hBridge8 : (q11EdgeS001G030082P01AtanDown ^ 2) = N3.frac (4507576028850008185369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082P01AtanDown ^ 2)) = N3.frac (-4507576028850008185369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4507576028850008185369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082P01AtanH4 = N3.frac (13257615831501270848099615) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9c5636d3ca511069
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G030082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4507576028850008185369 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4507576028850008185369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G030082P01AtanDown ^ 2)) * q11EdgeS001G030082P01AtanH5) = N3.frac (-4507576028850008185369) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4507576028850008185369 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13257615831501270848099615 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G030082P01AtanDown ^ 2)) * q11EdgeS001G030082P01AtanH5)) = N3.frac (13257615831501270848099615) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13257615831501270848099615 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13257615831501270848099615 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G030082P01AtanDown ^ 2)) * q11EdgeS001G030082P01AtanH5)) = q11EdgeS001G030082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G030082P01AtanDown ^ 2) 4 1 q11EdgeS001G030082P01AtanH5 q11EdgeS001G030082P01AtanH4 q11EdgeS001G030082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_58ad60489f93bdf5 : q11EdgeS001G030082P01AtanH3 = N3.frac (144270344116506946418253019012297540672219239024079) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G030082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P01AtanH3_exact : hsum (-q11EdgeS001G030082P01AtanDown ^ 2) 3 3 = q11EdgeS001G030082P01AtanH3 := by
  have hBridge1 : q11EdgeS001G030082P01AtanDown = N3.frac (67138483963) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67138483963 : Int) * (67138483963 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4507576028850008185369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G030082P01AtanDown * q11EdgeS001G030082P01AtanDown) = N3.frac (4507576028850008185369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P01AtanDown ^ 2) = (q11EdgeS001G030082P01AtanDown * q11EdgeS001G030082P01AtanDown) := pow_two q11EdgeS001G030082P01AtanDown
  have hBridge8 : (q11EdgeS001G030082P01AtanDown ^ 2) = N3.frac (4507576028850008185369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082P01AtanDown ^ 2)) = N3.frac (-4507576028850008185369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4507576028850008185369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082P01AtanH3 = N3.frac (144270344116506946418253019012297540672219239024079) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_58ad60489f93bdf5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G030082P01AtanH4 = N3.frac (13257615831501270848099615) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9c5636d3ca511069
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4507576028850008185369 : Int) * (13257615831501270848099615 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-59759711321777497701682775230639753388297532935 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G030082P01AtanDown ^ 2)) * q11EdgeS001G030082P01AtanH4) = N3.frac (-59759711321777497701682775230639753388297532935) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-59759711321777497701682775230639753388297532935 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144270344116506946418253019012297540672219239024079 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G030082P01AtanDown ^ 2)) * q11EdgeS001G030082P01AtanH4)) = N3.frac (144270344116506946418253019012297540672219239024079) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144270344116506946418253019012297540672219239024079 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144270344116506946418253019012297540672219239024079 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G030082P01AtanDown ^ 2)) * q11EdgeS001G030082P01AtanH4)) = q11EdgeS001G030082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G030082P01AtanDown ^ 2) 3 2 q11EdgeS001G030082P01AtanH4 q11EdgeS001G030082P01AtanH3 q11EdgeS001G030082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e55fcbc227c4f8d3 : q11EdgeS001G030082P01AtanH2 = N3.frac (1221173468167352797780348012888930915496810343851665762163417100189353004013) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G030082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P01AtanH2_exact : hsum (-q11EdgeS001G030082P01AtanDown ^ 2) 2 4 = q11EdgeS001G030082P01AtanH2 := by
  have hBridge1 : q11EdgeS001G030082P01AtanDown = N3.frac (67138483963) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67138483963 : Int) * (67138483963 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4507576028850008185369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G030082P01AtanDown * q11EdgeS001G030082P01AtanDown) = N3.frac (4507576028850008185369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P01AtanDown ^ 2) = (q11EdgeS001G030082P01AtanDown * q11EdgeS001G030082P01AtanDown) := pow_two q11EdgeS001G030082P01AtanDown
  have hBridge8 : (q11EdgeS001G030082P01AtanDown ^ 2) = N3.frac (4507576028850008185369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082P01AtanDown ^ 2)) = N3.frac (-4507576028850008185369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4507576028850008185369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082P01AtanH2 = N3.frac (1221173468167352797780348012888930915496810343851665762163417100189353004013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e55fcbc227c4f8d3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G030082P01AtanH3 = N3.frac (144270344116506946418253019012297540672219239024079) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_58ad60489f93bdf5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4507576028850008185369 : Int) * (144270344116506946418253019012297540672219239024079 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-650309544813508524175431025182323194327199336627635162971199461286500151 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G030082P01AtanDown ^ 2)) * q11EdgeS001G030082P01AtanH3) = N3.frac (-650309544813508524175431025182323194327199336627635162971199461286500151) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-650309544813508524175431025182323194327199336627635162971199461286500151 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1221173468167352797780348012888930915496810343851665762163417100189353004013 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G030082P01AtanDown ^ 2)) * q11EdgeS001G030082P01AtanH3)) = N3.frac (1221173468167352797780348012888930915496810343851665762163417100189353004013) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1221173468167352797780348012888930915496810343851665762163417100189353004013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1221173468167352797780348012888930915496810343851665762163417100189353004013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G030082P01AtanDown ^ 2)) * q11EdgeS001G030082P01AtanH3)) = q11EdgeS001G030082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G030082P01AtanDown ^ 2) 2 3 q11EdgeS001G030082P01AtanH3 q11EdgeS001G030082P01AtanH2 q11EdgeS001G030082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_84cf4eccba2f836c : q11EdgeS001G030082P01AtanH1 = N3.frac (2461560494236472357159058942475787413519397182114697895869951985354680548905952832662921951306859483) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G030082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P01AtanH1_exact : hsum (-q11EdgeS001G030082P01AtanDown ^ 2) 1 5 = q11EdgeS001G030082P01AtanH1 := by
  have hBridge1 : q11EdgeS001G030082P01AtanDown = N3.frac (67138483963) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67138483963 : Int) * (67138483963 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4507576028850008185369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G030082P01AtanDown * q11EdgeS001G030082P01AtanDown) = N3.frac (4507576028850008185369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P01AtanDown ^ 2) = (q11EdgeS001G030082P01AtanDown * q11EdgeS001G030082P01AtanDown) := pow_two q11EdgeS001G030082P01AtanDown
  have hBridge8 : (q11EdgeS001G030082P01AtanDown ^ 2) = N3.frac (4507576028850008185369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082P01AtanDown ^ 2)) = N3.frac (-4507576028850008185369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4507576028850008185369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082P01AtanH1 = N3.frac (2461560494236472357159058942475787413519397182114697895869951985354680548905952832662921951306859483) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_84cf4eccba2f836c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G030082P01AtanH2 = N3.frac (1221173468167352797780348012888930915496810343851665762163417100189353004013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e55fcbc227c4f8d3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4507576028850008185369 : Int) * (1221173468167352797780348012888930915496810343851665762163417100189353004013 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-5504532252178788007191128150045278846726541207236053418881071679983234370687002613599259104885797 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G030082P01AtanDown ^ 2)) * q11EdgeS001G030082P01AtanH2) = N3.frac (-5504532252178788007191128150045278846726541207236053418881071679983234370687002613599259104885797) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-5504532252178788007191128150045278846726541207236053418881071679983234370687002613599259104885797 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2461560494236472357159058942475787413519397182114697895869951985354680548905952832662921951306859483 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G030082P01AtanDown ^ 2)) * q11EdgeS001G030082P01AtanH2)) = N3.frac (2461560494236472357159058942475787413519397182114697895869951985354680548905952832662921951306859483) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2461560494236472357159058942475787413519397182114697895869951985354680548905952832662921951306859483 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2461560494236472357159058942475787413519397182114697895869951985354680548905952832662921951306859483 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G030082P01AtanDown ^ 2)) * q11EdgeS001G030082P01AtanH2)) = q11EdgeS001G030082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G030082P01AtanDown ^ 2) 1 4 q11EdgeS001G030082P01AtanH2 q11EdgeS001G030082P01AtanH1 q11EdgeS001G030082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7ac30caee32cad1b : q11EdgeS001G030082P01AtanH0 = N3.frac (8936400156493753761628463140066808552489032858086563476559697148258156184761823893899484836897998087247989597154342965043613) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G030082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P01AtanH0_exact : hsum (-q11EdgeS001G030082P01AtanDown ^ 2) 0 6 = q11EdgeS001G030082P01AtanH0 := by
  have hBridge1 : q11EdgeS001G030082P01AtanDown = N3.frac (67138483963) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67138483963 : Int) * (67138483963 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4507576028850008185369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G030082P01AtanDown * q11EdgeS001G030082P01AtanDown) = N3.frac (4507576028850008185369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P01AtanDown ^ 2) = (q11EdgeS001G030082P01AtanDown * q11EdgeS001G030082P01AtanDown) := pow_two q11EdgeS001G030082P01AtanDown
  have hBridge8 : (q11EdgeS001G030082P01AtanDown ^ 2) = N3.frac (4507576028850008185369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082P01AtanDown ^ 2)) = N3.frac (-4507576028850008185369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4507576028850008185369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082P01AtanH0 = N3.frac (8936400156493753761628463140066808552489032858086563476559697148258156184761823893899484836897998087247989597154342965043613) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7ac30caee32cad1b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G030082P01AtanH1 = N3.frac (2461560494236472357159058942475787413519397182114697895869951985354680548905952832662921951306859483) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_84cf4eccba2f836c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4507576028850008185369 : Int) * (2461560494236472357159058942475787413519397182114697895869951985354680548905952832662921951306859483 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-11095671077384501529296790923627592063397714066695995398537522155187825526530845492236312217679498677414893731227099504227 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G030082P01AtanDown ^ 2)) * q11EdgeS001G030082P01AtanH1) = N3.frac (-11095671077384501529296790923627592063397714066695995398537522155187825526530845492236312217679498677414893731227099504227) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-11095671077384501529296790923627592063397714066695995398537522155187825526530845492236312217679498677414893731227099504227 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8936400156493753761628463140066808552489032858086563476559697148258156184761823893899484836897998087247989597154342965043613 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G030082P01AtanDown ^ 2)) * q11EdgeS001G030082P01AtanH1)) = N3.frac (8936400156493753761628463140066808552489032858086563476559697148258156184761823893899484836897998087247989597154342965043613) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8936400156493753761628463140066808552489032858086563476559697148258156184761823893899484836897998087247989597154342965043613 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8936400156493753761628463140066808552489032858086563476559697148258156184761823893899484836897998087247989597154342965043613 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G030082P01AtanDown ^ 2)) * q11EdgeS001G030082P01AtanH1)) = q11EdgeS001G030082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G030082P01AtanDown ^ 2) 0 5 q11EdgeS001G030082P01AtanH1 q11EdgeS001G030082P01AtanH0 q11EdgeS001G030082P01AtanH1_exact hBridge33
theorem q11EdgeS001G030082P01AtanP0_exact : (q11EdgeS001G030082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G030082P01AtanP0 := by
  have hBridge1 : q11EdgeS001G030082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G030082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9086e83a34f0e705 : q11EdgeS001G030082P01AtanP1 = N3.frac (4507576028850008185369) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G030082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P01AtanP1_exact : (q11EdgeS001G030082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G030082P01AtanP1 := by
  have hBridge1 : q11EdgeS001G030082P01AtanP1 = N3.frac (4507576028850008185369) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9086e83a34f0e705
  have hBridge2 : q11EdgeS001G030082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G030082P01AtanDown = N3.frac (67138483963) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67138483963 : Int) * (67138483963 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4507576028850008185369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G030082P01AtanDown * q11EdgeS001G030082P01AtanDown) = N3.frac (4507576028850008185369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P01AtanDown ^ 2) = (q11EdgeS001G030082P01AtanDown * q11EdgeS001G030082P01AtanDown) := pow_two q11EdgeS001G030082P01AtanDown
  have hBridge10 : (q11EdgeS001G030082P01AtanDown ^ 2) = N3.frac (4507576028850008185369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4507576028850008185369 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4507576028850008185369 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082P01AtanP0 * (q11EdgeS001G030082P01AtanDown ^ 2)) = N3.frac (4507576028850008185369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4507576028850008185369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4507576028850008185369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G030082P01AtanP0 * (q11EdgeS001G030082P01AtanDown ^ 2)) = q11EdgeS001G030082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P01AtanDown ^ 2) 0 q11EdgeS001G030082P01AtanP0 q11EdgeS001G030082P01AtanP1 q11EdgeS001G030082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3c1cfc282e241472 : q11EdgeS001G030082P01AtanP2 = N3.frac (20318241655863209824668683383858300265666161) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G030082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P01AtanP2_exact : (q11EdgeS001G030082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G030082P01AtanP2 := by
  have hBridge1 : q11EdgeS001G030082P01AtanP2 = N3.frac (20318241655863209824668683383858300265666161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3c1cfc282e241472
  have hBridge2 : q11EdgeS001G030082P01AtanP1 = N3.frac (4507576028850008185369) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9086e83a34f0e705
  have hBridge3 : q11EdgeS001G030082P01AtanDown = N3.frac (67138483963) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67138483963 : Int) * (67138483963 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4507576028850008185369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G030082P01AtanDown * q11EdgeS001G030082P01AtanDown) = N3.frac (4507576028850008185369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P01AtanDown ^ 2) = (q11EdgeS001G030082P01AtanDown * q11EdgeS001G030082P01AtanDown) := pow_two q11EdgeS001G030082P01AtanDown
  have hBridge10 : (q11EdgeS001G030082P01AtanDown ^ 2) = N3.frac (4507576028850008185369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4507576028850008185369 : Int) * (4507576028850008185369 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (20318241655863209824668683383858300265666161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082P01AtanP1 * (q11EdgeS001G030082P01AtanDown ^ 2)) = N3.frac (20318241655863209824668683383858300265666161) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20318241655863209824668683383858300265666161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (20318241655863209824668683383858300265666161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G030082P01AtanP1 * (q11EdgeS001G030082P01AtanDown ^ 2)) = q11EdgeS001G030082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P01AtanDown ^ 2) 1 q11EdgeS001G030082P01AtanP1 q11EdgeS001G030082P01AtanP2 q11EdgeS001G030082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_da9726782f2ad51c : q11EdgeS001G030082P01AtanP3 = N3.frac (91586019036350701972599753025755916641098615049036132125558598409) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G030082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P01AtanP3_exact : (q11EdgeS001G030082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G030082P01AtanP3 := by
  have hBridge1 : q11EdgeS001G030082P01AtanP3 = N3.frac (91586019036350701972599753025755916641098615049036132125558598409) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_da9726782f2ad51c
  have hBridge2 : q11EdgeS001G030082P01AtanP2 = N3.frac (20318241655863209824668683383858300265666161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3c1cfc282e241472
  have hBridge3 : q11EdgeS001G030082P01AtanDown = N3.frac (67138483963) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67138483963 : Int) * (67138483963 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4507576028850008185369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G030082P01AtanDown * q11EdgeS001G030082P01AtanDown) = N3.frac (4507576028850008185369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P01AtanDown ^ 2) = (q11EdgeS001G030082P01AtanDown * q11EdgeS001G030082P01AtanDown) := pow_two q11EdgeS001G030082P01AtanDown
  have hBridge10 : (q11EdgeS001G030082P01AtanDown ^ 2) = N3.frac (4507576028850008185369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20318241655863209824668683383858300265666161 : Int) * (4507576028850008185369 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (91586019036350701972599753025755916641098615049036132125558598409 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082P01AtanP2 * (q11EdgeS001G030082P01AtanDown ^ 2)) = N3.frac (91586019036350701972599753025755916641098615049036132125558598409) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (91586019036350701972599753025755916641098615049036132125558598409 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (91586019036350701972599753025755916641098615049036132125558598409 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G030082P01AtanP2 * (q11EdgeS001G030082P01AtanDown ^ 2)) = q11EdgeS001G030082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P01AtanDown ^ 2) 2 q11EdgeS001G030082P01AtanP2 q11EdgeS001G030082P01AtanP3 q11EdgeS001G030082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5337da6b8aa8ec10 : q11EdgeS001G030082P01AtanP4 = N3.frac (412830943986054950658922109809236681259342750602650777099418901918247928551109100477921) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G030082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P01AtanP4_exact : (q11EdgeS001G030082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G030082P01AtanP4 := by
  have hBridge1 : q11EdgeS001G030082P01AtanP4 = N3.frac (412830943986054950658922109809236681259342750602650777099418901918247928551109100477921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5337da6b8aa8ec10
  have hBridge2 : q11EdgeS001G030082P01AtanP3 = N3.frac (91586019036350701972599753025755916641098615049036132125558598409) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_da9726782f2ad51c
  have hBridge3 : q11EdgeS001G030082P01AtanDown = N3.frac (67138483963) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67138483963 : Int) * (67138483963 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4507576028850008185369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G030082P01AtanDown * q11EdgeS001G030082P01AtanDown) = N3.frac (4507576028850008185369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P01AtanDown ^ 2) = (q11EdgeS001G030082P01AtanDown * q11EdgeS001G030082P01AtanDown) := pow_two q11EdgeS001G030082P01AtanDown
  have hBridge10 : (q11EdgeS001G030082P01AtanDown ^ 2) = N3.frac (4507576028850008185369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (91586019036350701972599753025755916641098615049036132125558598409 : Int) * (4507576028850008185369 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (412830943986054950658922109809236681259342750602650777099418901918247928551109100477921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082P01AtanP3 * (q11EdgeS001G030082P01AtanDown ^ 2)) = N3.frac (412830943986054950658922109809236681259342750602650777099418901918247928551109100477921) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (412830943986054950658922109809236681259342750602650777099418901918247928551109100477921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (412830943986054950658922109809236681259342750602650777099418901918247928551109100477921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G030082P01AtanP3 * (q11EdgeS001G030082P01AtanDown ^ 2)) = q11EdgeS001G030082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P01AtanDown ^ 2) 3 q11EdgeS001G030082P01AtanP3 q11EdgeS001G030082P01AtanP4 q11EdgeS001G030082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8fbeaf95ac577c32 : q11EdgeS001G030082P01AtanP5 = N3.frac (1860866867079061743442637958746008130831352459844376977226276333220272340621544669062491454747367519859737849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G030082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P01AtanP5_exact : (q11EdgeS001G030082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G030082P01AtanP5 := by
  have hBridge1 : q11EdgeS001G030082P01AtanP5 = N3.frac (1860866867079061743442637958746008130831352459844376977226276333220272340621544669062491454747367519859737849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8fbeaf95ac577c32
  have hBridge2 : q11EdgeS001G030082P01AtanP4 = N3.frac (412830943986054950658922109809236681259342750602650777099418901918247928551109100477921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5337da6b8aa8ec10
  have hBridge3 : q11EdgeS001G030082P01AtanDown = N3.frac (67138483963) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67138483963 : Int) * (67138483963 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4507576028850008185369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G030082P01AtanDown * q11EdgeS001G030082P01AtanDown) = N3.frac (4507576028850008185369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P01AtanDown ^ 2) = (q11EdgeS001G030082P01AtanDown * q11EdgeS001G030082P01AtanDown) := pow_two q11EdgeS001G030082P01AtanDown
  have hBridge10 : (q11EdgeS001G030082P01AtanDown ^ 2) = N3.frac (4507576028850008185369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (412830943986054950658922109809236681259342750602650777099418901918247928551109100477921 : Int) * (4507576028850008185369 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1860866867079061743442637958746008130831352459844376977226276333220272340621544669062491454747367519859737849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082P01AtanP4 * (q11EdgeS001G030082P01AtanDown ^ 2)) = N3.frac (1860866867079061743442637958746008130831352459844376977226276333220272340621544669062491454747367519859737849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1860866867079061743442637958746008130831352459844376977226276333220272340621544669062491454747367519859737849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1860866867079061743442637958746008130831352459844376977226276333220272340621544669062491454747367519859737849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G030082P01AtanP4 * (q11EdgeS001G030082P01AtanDown ^ 2)) = q11EdgeS001G030082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P01AtanDown ^ 2) 4 q11EdgeS001G030082P01AtanP4 q11EdgeS001G030082P01AtanP5 q11EdgeS001G030082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2124f6b5dc6cc6d0 : q11EdgeS001G030082P01AtanP6 = N3.frac (8387998882926793164373090453925145317484624712873823718904638445877908231122640235012981165109664624537447096402389610432537331281) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G030082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P01AtanP6_exact : (q11EdgeS001G030082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G030082P01AtanP6 := by
  have hBridge1 : q11EdgeS001G030082P01AtanP6 = N3.frac (8387998882926793164373090453925145317484624712873823718904638445877908231122640235012981165109664624537447096402389610432537331281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2124f6b5dc6cc6d0
  have hBridge2 : q11EdgeS001G030082P01AtanP5 = N3.frac (1860866867079061743442637958746008130831352459844376977226276333220272340621544669062491454747367519859737849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8fbeaf95ac577c32
  have hBridge3 : q11EdgeS001G030082P01AtanDown = N3.frac (67138483963) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67138483963 : Int) * (67138483963 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4507576028850008185369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G030082P01AtanDown * q11EdgeS001G030082P01AtanDown) = N3.frac (4507576028850008185369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P01AtanDown ^ 2) = (q11EdgeS001G030082P01AtanDown * q11EdgeS001G030082P01AtanDown) := pow_two q11EdgeS001G030082P01AtanDown
  have hBridge10 : (q11EdgeS001G030082P01AtanDown ^ 2) = N3.frac (4507576028850008185369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1860866867079061743442637958746008130831352459844376977226276333220272340621544669062491454747367519859737849 : Int) * (4507576028850008185369 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (8387998882926793164373090453925145317484624712873823718904638445877908231122640235012981165109664624537447096402389610432537331281 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082P01AtanP5 * (q11EdgeS001G030082P01AtanDown ^ 2)) = N3.frac (8387998882926793164373090453925145317484624712873823718904638445877908231122640235012981165109664624537447096402389610432537331281) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8387998882926793164373090453925145317484624712873823718904638445877908231122640235012981165109664624537447096402389610432537331281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (8387998882926793164373090453925145317484624712873823718904638445877908231122640235012981165109664624537447096402389610432537331281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G030082P01AtanP5 * (q11EdgeS001G030082P01AtanDown ^ 2)) = q11EdgeS001G030082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P01AtanDown ^ 2) 5 q11EdgeS001G030082P01AtanP5 q11EdgeS001G030082P01AtanP6 q11EdgeS001G030082P01AtanP5_exact hBridge19
def q11EdgeS001G030082P01AtanSeries : QI := ⟨((9429249843809864069972731159556100370608818535184256288047736454561477916571194521493013529854205315895535938049750346034235295290114969330751333707606089996477 : Rat) / (45045 * 2 ^ 520)), ((9429249843950487136103387417102636786940493491366893843059197185616093863402370789936343524519161313446509194107020318700149707793596917871109884104308584933187 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G030082P01AtanShifted : QI := ⟨((9429249843809864069972731159556100370608818535184256288047736454561477916571194521493013529854205315895535938049750346034235295290114969330751333707606089996477 : Rat) / (45045 * 2 ^ 520)), ((9429249843950487136103387417102636786940493491366893843059197185616093863402370789936343524519161313446509194107020318700149707793596917871109884104308584933187 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G030082P01AtanPositive : QI := ⟨((4452425927709034979864692079586472391830289381630858314143718628389636386628368499964158484986007871270721954362263255015236957368954534508989001540339905772567776335345218057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4452425927711717152008699157452988404076613429862349230370891766317492906847153028405413329201502495212536853875341143956778537442693683348292284283227795357834909910039530999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G030082P01AtanValue : QI := ⟨((1660053599759 : Rat) / 1099511627776), ((1660053599761 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_e72a1cca0d84f12e : q11EdgeS001G030082P01AtanSeries.lo = N3.frac (9429249843809864069972731159556100370608818535184256288047736454561477916571194521493013529854205315895535938049750346034235295290114969330751333707606089996477) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G030082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_260c1b1b19dc50ed : q11EdgeS001G030082P01AtanSeries.hi = N3.frac (9429249843950487136103387417102636786940493491366893843059197185616093863402370789936343524519161313446509194107020318700149707793596917871109884104308584933187) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G030082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P01AtanSeries_exact : atser q11EdgeS001G030082P01AtanRatio = q11EdgeS001G030082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G030082P01AtanRatio q11EdgeS001G030082P01AtanDown q11EdgeS001G030082P01AtanUp q11EdgeS001G030082P01AtanH0 q11EdgeS001G030082P01AtanP6 q11EdgeS001G030082P01AtanSeries
    q11EdgeS001G030082P01AtanDown_exact q11EdgeS001G030082P01AtanUp_exact q11EdgeS001G030082P01AtanH0_exact q11EdgeS001G030082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082P01AtanDown = N3.frac (67138483963) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G030082P01AtanUp = N3.frac (16784620991) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G030082P01AtanH0 = N3.frac (8936400156493753761628463140066808552489032858086563476559697148258156184761823893899484836897998087247989597154342965043613) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7ac30caee32cad1b
  have hBridge7 : q11EdgeS001G030082P01AtanP6 = N3.frac (8387998882926793164373090453925145317484624712873823718904638445877908231122640235012981165109664624537447096402389610432537331281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2124f6b5dc6cc6d0
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (67138483963 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 67138483963 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G030082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (67138483963 : Int) * (8936400156493753761628463140066808552489032858086563476559697148258156184761823893899484836897998087247989597154342965043613 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (599976358593706577234763497293712048749876176276024796836784753400467052394580978475200776256037915247503824372537685594382480996078319 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G030082P01AtanDown * q11EdgeS001G030082P01AtanH0) = N3.frac (599976358593706577234763497293712048749876176276024796836784753400467052394580978475200776256037915247503824372537685594382480996078319) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (67138483963 : Int) * (8387998882926793164373090453925145317484624712873823718904638445877908231122640235012981165109664624537447096402389610432537331281 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (563157528483042417369280756389601759300386019784352693394168088224887185231213078904637587050536273530815808174772749854902725109608236746603 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G030082P01AtanDown * q11EdgeS001G030082P01AtanP6) = N3.frac (563157528483042417369280756389601759300386019784352693394168088224887185231213078904637587050536273530815808174772749854902725109608236746603) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (563157528483042417369280756389601759300386019784352693394168088224887185231213078904637587050536273530815808174772749854902725109608236746603 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (563157528483042417369280756389601759300386019784352693394168088224887185231213078904637587050536273530815808174772749854902725109608236746603 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G030082P01AtanDown * q11EdgeS001G030082P01AtanP6) / (13 : Rat)) = N3.frac (563157528483042417369280756389601759300386019784352693394168088224887185231213078904637587050536273530815808174772749854902725109608236746603) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((599976358593706577234763497293712048749876176276024796836784753400467052394580978475200776256037915247503824372537685594382480996078319 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (563157528483042417369280756389601759300386019784352693394168088224887185231213078904637587050536273530815808174772749854902725109608236746603 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9429249843809864069972731159556100370608818535184256288047736454561477916571194521493013529854205315895535938049750346034235295290114969330751333707606089996477 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G030082P01AtanDown * q11EdgeS001G030082P01AtanH0) - ((q11EdgeS001G030082P01AtanDown * q11EdgeS001G030082P01AtanP6) / (13 : Rat))) = N3.frac (9429249843809864069972731159556100370608818535184256288047736454561477916571194521493013529854205315895535938049750346034235295290114969330751333707606089996477) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((599976358593706577234763497293712048749876176276024796836784753400467052394580978475200776256037915247503824372537685594382480996078319 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (563157528483042417369280756389601759300386019784352693394168088224887185231213078904637587050536273530815808174772749854902725109608236746603 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9429249843809867972654403547040052739724460315124448239722853560125643138156045919961207182160842125034014198266125914587785946465271463806636343292686743955267 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G030082P01AtanDown * q11EdgeS001G030082P01AtanH0) + ((q11EdgeS001G030082P01AtanDown * q11EdgeS001G030082P01AtanP6) / (13 : Rat))) = N3.frac (9429249843809867972654403547040052739724460315124448239722853560125643138156045919961207182160842125034014198266125914587785946465271463806636343292686743955267) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((16784620991 : Int) * 1099511627776 - (67138483963 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G030082P01AtanUp - q11EdgeS001G030082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((9429249843809867972654403547040052739724460315124448239722853560125643138156045919961207182160842125034014198266125914587785946465271463806636343292686743955267 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9429249843950487136103387417102636786940493491366893843059197185616093863402370789936343524519161313446509194107020318700149707793596917871109884104308584933187 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G030082P01AtanDown * q11EdgeS001G030082P01AtanH0) + ((q11EdgeS001G030082P01AtanDown * q11EdgeS001G030082P01AtanP6) / (13 : Rat))) + (q11EdgeS001G030082P01AtanUp - q11EdgeS001G030082P01AtanDown)) = N3.frac (9429249843950487136103387417102636786940493491366893843059197185616093863402370789936343524519161313446509194107020318700149707793596917871109884104308584933187) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G030082P01AtanSeries.lo = N3.frac (9429249843809864069972731159556100370608818535184256288047736454561477916571194521493013529854205315895535938049750346034235295290114969330751333707606089996477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e72a1cca0d84f12e
  have hBridge52 : q11EdgeS001G030082P01AtanSeries.hi = N3.frac (9429249843950487136103387417102636786940493491366893843059197185616093863402370789936343524519161313446509194107020318700149707793596917871109884104308584933187) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_260c1b1b19dc50ed
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (9429249843809864069972731159556100370608818535184256288047736454561477916571194521493013529854205315895535938049750346034235295290114969330751333707606089996477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (9429249843809864069972731159556100370608818535184256288047736454561477916571194521493013529854205315895535938049750346034235295290114969330751333707606089996477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G030082P01AtanDown * q11EdgeS001G030082P01AtanH0) - ((q11EdgeS001G030082P01AtanDown * q11EdgeS001G030082P01AtanP6) / (13 : Rat))) = q11EdgeS001G030082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (9429249843950487136103387417102636786940493491366893843059197185616093863402370789936343524519161313446509194107020318700149707793596917871109884104308584933187 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (9429249843950487136103387417102636786940493491366893843059197185616093863402370789936343524519161313446509194107020318700149707793596917871109884104308584933187 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G030082P01AtanDown * q11EdgeS001G030082P01AtanH0) + ((q11EdgeS001G030082P01AtanDown * q11EdgeS001G030082P01AtanP6) / (13 : Rat))) + (q11EdgeS001G030082P01AtanUp - q11EdgeS001G030082P01AtanDown)) = q11EdgeS001G030082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_7838624d9005c79d : q11EdgeS001G030082P01AtanShifted.lo = N3.frac (9429249843809864069972731159556100370608818535184256288047736454561477916571194521493013529854205315895535938049750346034235295290114969330751333707606089996477) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G030082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_eb16417e9b04809b : q11EdgeS001G030082P01AtanShifted.hi = N3.frac (9429249843950487136103387417102636786940493491366893843059197185616093863402370789936343524519161313446509194107020318700149707793596917871109884104308584933187) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G030082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P01AtanShifted_exact : atanS q11EdgeS001G030082P01AtanReduced = q11EdgeS001G030082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G030082P01AtanReduced q11EdgeS001G030082P01AtanRatio q11EdgeS001G030082P01AtanIndex q11EdgeS001G030082P01AtanSeries q11EdgeS001G030082P01AtanShifted
    q11EdgeS001G030082P01AtanIndex_exact q11EdgeS001G030082P01AtanRatio_exact q11EdgeS001G030082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082P01AtanSeries.lo = N3.frac (9429249843809864069972731159556100370608818535184256288047736454561477916571194521493013529854205315895535938049750346034235295290114969330751333707606089996477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e72a1cca0d84f12e
  have hBridge5 : q11EdgeS001G030082P01AtanSeries.hi = N3.frac (9429249843950487136103387417102636786940493491366893843059197185616093863402370789936343524519161313446509194107020318700149707793596917871109884104308584933187) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_260c1b1b19dc50ed
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (9429249843809864069972731159556100370608818535184256288047736454561477916571194521493013529854205315895535938049750346034235295290114969330751333707606089996477 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9429249843809864069972731159556100370608818535184256288047736454561477916571194521493013529854205315895535938049750346034235295290114969330751333707606089996477 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G030082P01AtanSeries.lo) = N3.frac (9429249843809864069972731159556100370608818535184256288047736454561477916571194521493013529854205315895535938049750346034235295290114969330751333707606089996477) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (9429249843950487136103387417102636786940493491366893843059197185616093863402370789936343524519161313446509194107020318700149707793596917871109884104308584933187 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9429249843950487136103387417102636786940493491366893843059197185616093863402370789936343524519161313446509194107020318700149707793596917871109884104308584933187 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G030082P01AtanSeries.hi) = N3.frac (9429249843950487136103387417102636786940493491366893843059197185616093863402370789936343524519161313446509194107020318700149707793596917871109884104308584933187) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G030082P01AtanShifted.lo = N3.frac (9429249843809864069972731159556100370608818535184256288047736454561477916571194521493013529854205315895535938049750346034235295290114969330751333707606089996477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7838624d9005c79d
  have hBridge17 : q11EdgeS001G030082P01AtanShifted.hi = N3.frac (9429249843950487136103387417102636786940493491366893843059197185616093863402370789936343524519161313446509194107020318700149707793596917871109884104308584933187) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eb16417e9b04809b
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (9429249843809864069972731159556100370608818535184256288047736454561477916571194521493013529854205315895535938049750346034235295290114969330751333707606089996477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (9429249843809864069972731159556100370608818535184256288047736454561477916571194521493013529854205315895535938049750346034235295290114969330751333707606089996477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G030082P01AtanSeries.lo) = q11EdgeS001G030082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (9429249843950487136103387417102636786940493491366893843059197185616093863402370789936343524519161313446509194107020318700149707793596917871109884104308584933187 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (9429249843950487136103387417102636786940493491366893843059197185616093863402370789936343524519161313446509194107020318700149707793596917871109884104308584933187 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G030082P01AtanSeries.hi) = q11EdgeS001G030082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G030082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_8c63bb1ee9dbd764 : q11EdgeS001G030082P01AtanPositive.lo = N3.frac (4452425927709034979864692079586472391830289381630858314143718628389636386628368499964158484986007871270721954362263255015236957368954534508989001540339905772567776335345218057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G030082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b0211a2bc133404e : q11EdgeS001G030082P01AtanPositive.hi = N3.frac (4452425927711717152008699157452988404076613429862349230370891766317492906847153028405413329201502495212536853875341143956778537442693683348292284283227795357834909910039530999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G030082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P01AtanPositive_exact : atanP q11EdgeS001G030082P01AtanMagnitude = q11EdgeS001G030082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G030082P01AtanMagnitude q11EdgeS001G030082P01AtanReduced q11EdgeS001G030082P01AtanShifted q11EdgeS001G030082P01AtanPositive
    q11EdgeS001G030082P01AtanReduced_exact q11EdgeS001G030082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082P01AtanMagnitude = N3.frac (202986138513462376343) (12394758965000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12394758965000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12394758964999999999 rfl
  have hInt7 : (1 : Int) * 12394758965000000000 < (202986138513462376343 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 190591379548462376342 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G030082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G030082P01AtanShifted.lo = N3.frac (9429249843809864069972731159556100370608818535184256288047736454561477916571194521493013529854205315895535938049750346034235295290114969330751333707606089996477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7838624d9005c79d
  have hBridge24 : q11EdgeS001G030082P01AtanShifted.hi = N3.frac (9429249843950487136103387417102636786940493491366893843059197185616093863402370789936343524519161313446509194107020318700149707793596917871109884104308584933187) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eb16417e9b04809b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (9429249843950487136103387417102636786940493491366893843059197185616093863402370789936343524519161313446509194107020318700149707793596917871109884104308584933187 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4452425927709034979864692079586472391830289381630858314143718628389636386628368499964158484986007871270721954362263255015236957368954534508989001540339905772567776335345218057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G030082P01AtanShifted.hi) = N3.frac (4452425927709034979864692079586472391830289381630858314143718628389636386628368499964158484986007871270721954362263255015236957368954534508989001540339905772567776335345218057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (9429249843809864069972731159556100370608818535184256288047736454561477916571194521493013529854205315895535938049750346034235295290114969330751333707606089996477 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4452425927711717152008699157452988404076613429862349230370891766317492906847153028405413329201502495212536853875341143956778537442693683348292284283227795357834909910039530999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G030082P01AtanShifted.lo) = N3.frac (4452425927711717152008699157452988404076613429862349230370891766317492906847153028405413329201502495212536853875341143956778537442693683348292284283227795357834909910039530999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G030082P01AtanPositive.lo = N3.frac (4452425927709034979864692079586472391830289381630858314143718628389636386628368499964158484986007871270721954362263255015236957368954534508989001540339905772567776335345218057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8c63bb1ee9dbd764
  have hBridge46 : q11EdgeS001G030082P01AtanPositive.hi = N3.frac (4452425927711717152008699157452988404076613429862349230370891766317492906847153028405413329201502495212536853875341143956778537442693683348292284283227795357834909910039530999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b0211a2bc133404e
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4452425927709034979864692079586472391830289381630858314143718628389636386628368499964158484986007871270721954362263255015236957368954534508989001540339905772567776335345218057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4452425927709034979864692079586472391830289381630858314143718628389636386628368499964158484986007871270721954362263255015236957368954534508989001540339905772567776335345218057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G030082P01AtanShifted.hi) = q11EdgeS001G030082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4452425927711717152008699157452988404076613429862349230370891766317492906847153028405413329201502495212536853875341143956778537442693683348292284283227795357834909910039530999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4452425927711717152008699157452988404076613429862349230370891766317492906847153028405413329201502495212536853875341143956778537442693683348292284283227795357834909910039530999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G030082P01AtanShifted.lo) = q11EdgeS001G030082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G030082P01AtanValue_exact : atanI q11EdgeS001G030082P01AtanArgument = q11EdgeS001G030082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G030082P01AtanArgument q11EdgeS001G030082P01AtanMagnitude q11EdgeS001G030082P01AtanPositive q11EdgeS001G030082P01AtanValue
    q11EdgeS001G030082P01AtanMagnitude_exact q11EdgeS001G030082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082P01AtanArgument = N3.frac (202986138513462376343) (12394758965000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12394758965000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12394758964999999999 rfl
  have hInt7 : (0 : Int) * 12394758965000000000 ≤ (202986138513462376343 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 202986138513462376343 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G030082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G030082P01AtanPositive.lo = N3.frac (4452425927709034979864692079586472391830289381630858314143718628389636386628368499964158484986007871270721954362263255015236957368954534508989001540339905772567776335345218057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8c63bb1ee9dbd764
  have hBridge10 : q11EdgeS001G030082P01AtanPositive.hi = N3.frac (4452425927711717152008699157452988404076613429862349230370891766317492906847153028405413329201502495212536853875341143956778537442693683348292284283227795357834909910039530999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b0211a2bc133404e
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1660053599759 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4452425927709034979864692079586472391830289381630858314143718628389636386628368499964158484986007871270721954362263255015236957368954534508989001540339905772567776335345218057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1815749941478459257864001686592810561738395136295266409055902496062532792740158379104268420968631384188127973108767874465281329295459783234971562358004660160112748749737951232 rfl
  have hInt13 : (4452425927709034979864692079586472391830289381630858314143718628389636386628368499964158484986007871270721954362263255015236957368954534508989001540339905772567776335345218057 : Int) * 1099511627776 < ((1660053599759 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1133247657175174952830880911279173514493577682984930659789594697455274144440812927390069605207775670989105840621750993506922497126728367366772108147264178239887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G030082P01AtanPositive.lo) = N3.frac (1660053599759) 1099511627776 := root129_rdn_cert (1660053599759 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1660053599761 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4452425927711717152008699157452988404076613429862349230370891766317492906847153028405413329201502495212536853875341143956778537442693683348292284283227795357834909910039530999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1815831802857491115447320959644931028886933681311858826249691502875558374207868828033722086034106004325033629366381420157055153992365087006261456827159406265878453218101428223 rfl
  have hInt17 : (4452425927711717152008699157452988404076613429862349230370891766317492906847153028405413329201502495212536853875341143956778537442693683348292284283227795357834909910039530999 : Int) * 1099511627776 ≤ (1660053599761 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1133165795796143095247561638227053047345039137968338242595805690642248562973102478460615940142301050852200184364137447815148672429823063595482213678109432134121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G030082P01AtanPositive.hi) = N3.frac (1660053599761) 1099511627776 := root129_rup_cert (1660053599761 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G030082P01AtanValue.lo = N3.frac (1660053599759) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G030082P01AtanValue.hi = N3.frac (1660053599761) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1660053599759 : Int) * 1099511627776 = (1660053599759 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G030082P01AtanPositive.lo) = q11EdgeS001G030082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1660053599761 : Int) * 1099511627776 = (1660053599761 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G030082P01AtanPositive.hi) = q11EdgeS001G030082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G030082P01 : EV := ⟨⟨((-447080877897 : Rat) / 1099511627776), ((-223540438947 : Rat) / 549755813888)⟩, ⟨((1554496211689 : Rat) / 2199023255552), ((1554496211691 : Rat) / 2199023255552)⟩, ⟨((1660053599759 : Rat) / 1099511627776), ((1660053599761 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G030082P01AtU_exact : edge q11EdgeS001G030082P01U q11EdgeS001G030082Y = q11EdgeS001G030082P01 := by
  refine q11Edge082_exact q11EdgeS001G030082P01U q11EdgeS001G030082Y q11EdgeS001G030082P01LogArgument q11EdgeS001G030082P01AtanArgument q11EdgeS001G030082P01LogValue q11EdgeS001G030082P01AtanValue q11EdgeS001G030082P01
    q11EdgeS001G030082P01LogArgument_exact q11EdgeS001G030082P01AtanArgument_exact q11EdgeS001G030082P01LogValue_exact q11EdgeS001G030082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082P01U = N3.frac (202986138513462376343) (100292957895159222500) := rfl
  have hBridge5 : q11EdgeS001G030082Y = N3.frac (4957903586000000) (40117183158063689) := rfl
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
  have hInt17 : 0 < (100292957895159222500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100292957895159222499 rfl
  have hInt18 : (0 : Int) * 100292957895159222500 ≤ (202986138513462376343 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 202986138513462376343 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G030082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40117183158063689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40117183158063688 rfl
  have hInt22 : (0 : Int) * 40117183158063689 ≤ (4957903586000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4957903586000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G030082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G030082P01LogValue.lo = N3.frac (1554496211689) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G030082P01LogValue.hi = N3.frac (1554496211691) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1554496211689 : Int) * (2199023255552 : Int) = (1554496211689 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P01LogValue.lo) = N3.frac (1554496211689) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1554496211691 : Int) * (2199023255552 : Int) = (1554496211691 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P01LogValue.hi) = N3.frac (1554496211691) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G030082P01AtanValue.lo = N3.frac (1660053599759) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G030082P01AtanValue.hi = N3.frac (1660053599761) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1554496211689 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-644527043863 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P01LogValue.lo) - (1 : Rat)) = N3.frac (-644527043863) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (100292957895159222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (220546546779552694963347128320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (202986138513462376343 : Int) * (-644527043863 : Int) * (220546546779552694963347128320000 : Int) = (-130830055801247358653224974533009 : Int) * 100292957895159222500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G030082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P01LogValue.lo) - (1 : Rat))) = N3.frac (-130830055801247358653224974533009) (220546546779552694963347128320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40117183158063689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (344603979343051085880229888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4957903586000000 : Int) * (1660053599759 : Int) * (344603979343051085880229888 : Int) = (64299888243729334654484375 : Int) * 40117183158063689 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G030082Y * q11EdgeS001G030082P01AtanValue.lo) = N3.frac (64299888243729334654484375) (344603979343051085880229888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (220546546779552694963347128320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (344603979343051085880229888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (220546546779552694963347128320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-130830055801247358653224974533009 : Int) * 344603979343051085880229888 + (64299888243729334654484375 : Int) * 220546546779552694963347128320000) * (220546546779552694963347128320000 : Int) = (-89678127325260584474354974533009 : Int) * 220546546779552694963347128320000 * 344603979343051085880229888 := rfl
  have hBridge57 : ((q11EdgeS001G030082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G030082Y * q11EdgeS001G030082P01AtanValue.lo)) = N3.frac (-89678127325260584474354974533009) (220546546779552694963347128320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1554496211691 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-644527043861 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P01LogValue.hi) - (1 : Rat)) = N3.frac (-644527043861) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (100292957895159222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (220546546779552694963347128320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (202986138513462376343 : Int) * (-644527043861 : Int) * (220546546779552694963347128320000 : Int) = (-130830055800841386376198049780323 : Int) * 100292957895159222500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G030082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P01LogValue.hi) - (1 : Rat))) = N3.frac (-130830055800841386376198049780323) (220546546779552694963347128320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40117183158063689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (344603979343051085880229888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (4957903586000000 : Int) * (1660053599761 : Int) * (344603979343051085880229888 : Int) = (64299888243806801898015625 : Int) * 40117183158063689 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G030082Y * q11EdgeS001G030082P01AtanValue.hi) = N3.frac (64299888243806801898015625) (344603979343051085880229888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (220546546779552694963347128320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (344603979343051085880229888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (220546546779552694963347128320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-130830055800841386376198049780323 : Int) * 344603979343051085880229888 + (64299888243806801898015625 : Int) * 220546546779552694963347128320000) * (220546546779552694963347128320000 : Int) = (-89678127324805033161468049780323 : Int) * 220546546779552694963347128320000 * 344603979343051085880229888 := rfl
  have hBridge77 : ((q11EdgeS001G030082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G030082Y * q11EdgeS001G030082P01AtanValue.hi)) = N3.frac (-89678127324805033161468049780323) (220546546779552694963347128320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (220546546779552694963347128320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-447080877897 : Int) * 220546546779552694963347128320000 ≤ (-89678127325260584474354974533009 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53546754414292990427759709782016 rfl
  have hInt80 : (-89678127325260584474354974533009 : Int) * 1099511627776 < ((-447080877897 : Int)+1) * 220546546779552694963347128320000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 166999792365259704535587418537983 rfl
  have hBridge81 : (rdn ((q11EdgeS001G030082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G030082Y * q11EdgeS001G030082P01AtanValue.lo))) = N3.frac (-447080877897) 1099511627776 := root129_rdn_cert (-447080877897 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (220546546779552694963347128320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-447080877894 : Int)-1) * 220546546779552694963347128320000 < (-89678127324805033161468049780323 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 113337626422984121153675541348351 rfl
  have hInt84 : (-89678127324805033161468049780323 : Int) * 1099511627776 ≤ (-447080877894 : Int) * 220546546779552694963347128320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 107208920356568573809671586971648 rfl
  have hBridge85 : (rup ((q11EdgeS001G030082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G030082Y * q11EdgeS001G030082P01AtanValue.hi))) = N3.frac (-447080877894) 1099511627776 := root129_rup_cert (-447080877894 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G030082P01.g.lo = N3.frac (-447080877897) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-447080877897 : Int) * 1099511627776 = (-447080877897 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G030082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G030082Y * q11EdgeS001G030082P01AtanValue.lo))) = q11EdgeS001G030082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G030082P01.g.hi = N3.frac (-223540438947) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-447080877894 : Int) * 549755813888 = (-223540438947 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G030082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G030082Y * q11EdgeS001G030082P01AtanValue.hi))) = q11EdgeS001G030082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G030082P01.l.lo = N3.frac (1554496211689) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1554496211689 : Int) * 2199023255552 = (1554496211689 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P01LogValue.lo) = q11EdgeS001G030082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G030082P01.l.hi = N3.frac (1554496211691) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1554496211691 : Int) * 2199023255552 = (1554496211691 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P01LogValue.hi) = q11EdgeS001G030082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G030082P01.a.lo = N3.frac (1660053599759) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1660053599759 : Int) * 1099511627776 = (1660053599759 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G030082P01AtanValue.lo = q11EdgeS001G030082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G030082P01.a.hi = N3.frac (1660053599761) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1660053599761 : Int) * 1099511627776 = (1660053599761 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G030082P01AtanValue.hi = q11EdgeS001G030082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G030082P01_exact : edge (q11EdgeS001G030082X - pinnedEdge 1) q11EdgeS001G030082Y = q11EdgeS001G030082P01 := by
  rw [q11EdgeS001G030082P01U_exact]
  exact q11EdgeS001G030082P01AtU_exact

end Li2Lean.P0.Q11Data
end
