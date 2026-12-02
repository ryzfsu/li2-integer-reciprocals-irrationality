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
def q11EdgeS001G030082E2U : Rat := ((80020163867657279561 : Rat) / 200585915790318445000)
def q11EdgeS001G030082E2LogArgument : Rat := ((7017746824608515114944731661195308352721 : Rat) / 40234709613440722488007594507218025000000)
def q11EdgeS001G030082E2AtanArgument : Rat := ((80020163867657279561 : Rat) / 24789517930000000000)
theorem q11EdgeS001G030082E2U_exact : q11EdgeS001G030082X - 2 = q11EdgeS001G030082E2U := by
  have hBridge1 : q11EdgeS001G030082X = N3.frac (481191995448294169561) (200585915790318445000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481191995448294169561 : Int) * 1 - (2 : Int) * 200585915790318445000) * (200585915790318445000 : Int) = (80020163867657279561 : Int) * 200585915790318445000 * 1 := rfl
  have hBridge7 : (q11EdgeS001G030082X - (2 : Rat)) = N3.frac (80020163867657279561) (200585915790318445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G030082E2U = N3.frac (80020163867657279561) (200585915790318445000) := rfl
  have hInt9 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (80020163867657279561 : Int) * 200585915790318445000 = (80020163867657279561 : Int) * 200585915790318445000 := rfl
  have hBridge12 : (q11EdgeS001G030082X - (2 : Rat)) = q11EdgeS001G030082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G030082E2LogArgument_exact : q11EdgeS001G030082E2U ^ 2 + q11EdgeS001G030082Y ^ 2 = q11EdgeS001G030082E2LogArgument := by
  have hBridge1 : q11EdgeS001G030082E2U = N3.frac (80020163867657279561) (200585915790318445000) := rfl
  have hInt2 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40234709613440722488007594507218025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (80020163867657279561 : Int) * (80020163867657279561 : Int) * (40234709613440722488007594507218025000000 : Int) = (6403226625406723630044731661195308352721 : Int) * 200585915790318445000 * 200585915790318445000 := rfl
  have hBridge6 : (q11EdgeS001G030082E2U * q11EdgeS001G030082E2U) = N3.frac (6403226625406723630044731661195308352721) (40234709613440722488007594507218025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082E2U ^ 2) = (q11EdgeS001G030082E2U * q11EdgeS001G030082E2U) := pow_two q11EdgeS001G030082E2U
  have hBridge8 : (q11EdgeS001G030082E2U ^ 2) = N3.frac (6403226625406723630044731661195308352721) (40234709613440722488007594507218025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082Y = N3.frac (4957903586000000) (40117183158063689) := rfl
  have hInt10 : (40117183158063689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40117183158063689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1609388384537628899520303780288721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4957903586000000 : Int) * (4957903586000000 : Int) * (1609388384537628899520303780288721 : Int) = (24580807968071659396000000000000 : Int) * 40117183158063689 * 40117183158063689 := rfl
  have hBridge14 : (q11EdgeS001G030082Y * q11EdgeS001G030082Y) = N3.frac (24580807968071659396000000000000) (1609388384537628899520303780288721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G030082Y ^ 2) = (q11EdgeS001G030082Y * q11EdgeS001G030082Y) := pow_two q11EdgeS001G030082Y
  have hBridge16 : (q11EdgeS001G030082Y ^ 2) = N3.frac (24580807968071659396000000000000) (1609388384537628899520303780288721) := hBridge15.trans hBridge14
  have hInt17 : (40234709613440722488007594507218025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1609388384537628899520303780288721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (40234709613440722488007594507218025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((6403226625406723630044731661195308352721 : Int) * 1609388384537628899520303780288721 + (24580807968071659396000000000000 : Int) * 40234709613440722488007594507218025000000) * (40234709613440722488007594507218025000000 : Int) = (7017746824608515114944731661195308352721 : Int) * 40234709613440722488007594507218025000000 * 1609388384537628899520303780288721 := rfl
  have hBridge21 : ((q11EdgeS001G030082E2U ^ 2) + (q11EdgeS001G030082Y ^ 2)) = N3.frac (7017746824608515114944731661195308352721) (40234709613440722488007594507218025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G030082E2LogArgument = N3.frac (7017746824608515114944731661195308352721) (40234709613440722488007594507218025000000) := rfl
  have hInt23 : (40234709613440722488007594507218025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40234709613440722488007594507218025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7017746824608515114944731661195308352721 : Int) * 40234709613440722488007594507218025000000 = (7017746824608515114944731661195308352721 : Int) * 40234709613440722488007594507218025000000 := rfl
  have hBridge26 : ((q11EdgeS001G030082E2U ^ 2) + (q11EdgeS001G030082Y ^ 2)) = q11EdgeS001G030082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G030082E2AtanArgument_exact : q11EdgeS001G030082E2U / q11EdgeS001G030082Y = q11EdgeS001G030082E2AtanArgument := by
  have hBridge1 : q11EdgeS001G030082E2U = N3.frac (80020163867657279561) (200585915790318445000) := rfl
  have hBridge2 : q11EdgeS001G030082Y = N3.frac (4957903586000000) (40117183158063689) := rfl
  have hInt3 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40117183158063689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24789517930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4957903586000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (80020163867657279561 : Int) * 40117183158063689 * (24789517930000000000 : Int) = (80020163867657279561 : Int) * 200585915790318445000 * (4957903586000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G030082E2U / q11EdgeS001G030082Y) = N3.frac (80020163867657279561) (24789517930000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G030082E2AtanArgument = N3.frac (80020163867657279561) (24789517930000000000) := rfl
  have hInt10 : (24789517930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (24789517930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (80020163867657279561 : Int) * 24789517930000000000 = (80020163867657279561 : Int) * 24789517930000000000 := rfl
  have hBridge13 : (q11EdgeS001G030082E2U / q11EdgeS001G030082Y) = q11EdgeS001G030082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G030082E2LogK : Int := -2
def q11EdgeS001G030082E2LogDown : Rat := ((191777057883 : Rat) / 274877906944)
def q11EdgeS001G030082E2LogUp : Rat := ((767108231533 : Rat) / 1099511627776)
def q11EdgeS001G030082E2LogY : Rat := ((-83100849061 : Rat) / 466654964827)
theorem q11EdgeS001G030082E2LogK_exact : logRed q11EdgeS001G030082E2LogArgument = q11EdgeS001G030082E2LogK := by
  have hBridge1 : q11EdgeS001G030082E2LogArgument = N3.frac (7017746824608515114944731661195308352721) (40234709613440722488007594507218025000000) := rfl
  have hInt2 : (40234709613440722488007594507218025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1093185844737584938291974105181037757681 : Int) * 7017746824608515114944731661195308352721 + (-190673713426065624099286316388377613347 : Int) * 40234709613440722488007594507218025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G030082E2LogArgument.num = (7017746824608515114944731661195308352721 : Int) ∧ q11EdgeS001G030082E2LogArgument.den = (40234709613440722488007594507218025000000 : Nat) := N3.canonical hInt2 (1093185844737584938291974105181037757681) (-190673713426065624099286316388377613347) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 132 ≤ 7017746824608515114944731661195308352721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (7017746824608515114944731661195308352721 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 7017746824608515114944731661195308352721 = 132 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40234709613440722488007594507218025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40234709613440722488007594507218025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40234709613440722488007594507218025000000 = 134 := N3.log2 hInt8 hInt9
  have hInt11 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt12 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge13 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge13]
  have hBridge16 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge15
  have hBridge17 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge16.trans hBridge14
  have hInt18 : (40234709613440722488007594507218025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10058677403360180622001898626804506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7017746824608515114944731661195308352721 : Int) * 4 * (10058677403360180622001898626804506250000 : Int) = (7017746824608515114944731661195308352721 : Int) * 40234709613440722488007594507218025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS001G030082E2LogArgument / pow2z (-2 : Int)) = N3.frac (7017746824608515114944731661195308352721) (10058677403360180622001898626804506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (10058677403360180622001898626804506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10058677403360180622001898626804506249999 rfl
  have hInt41 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt42 : (7017746824608515114944731661195308352721 : Int) * 3 ≤ (4 : Int) * 10058677403360180622001898626804506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19181469139615177143173399523632099941837 rfl
  have hBridge43 : (q11EdgeS001G030082E2LogArgument / pow2z (-2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : 0 < (10058677403360180622001898626804506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10058677403360180622001898626804506249999 rfl
  have hInt46 : (2 : Int) * 10058677403360180622001898626804506250000 ≤ (7017746824608515114944731661195308352721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 935885667105184100830397729976912558163 rfl
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G030082E2LogArgument / pow2z (-2 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (132 : Int) - 134 = -2 := rfl
  have he : (Nat.log2 q11EdgeS001G030082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G030082E2LogArgument.den : Int) = -2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 7017746824608515114944731661195308352721 : Int) - (Nat.log2 40234709613440722488007594507218025000000 : Int)) = -2
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS001G030082E2LogArgument (-2) he hBridge43 hBridge47
theorem q11EdgeS001G030082E2LogDown_exact : rdn (q11EdgeS001G030082E2LogArgument / pow2z q11EdgeS001G030082E2LogK) = q11EdgeS001G030082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS001G030082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS001G030082E2LogK]
  have hBridge9 : pow2z q11EdgeS001G030082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS001G030082E2LogArgument = N3.frac (7017746824608515114944731661195308352721) (40234709613440722488007594507218025000000) := rfl
  have hInt11 : (40234709613440722488007594507218025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10058677403360180622001898626804506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7017746824608515114944731661195308352721 : Int) * 4 * (10058677403360180622001898626804506250000 : Int) = (7017746824608515114944731661195308352721 : Int) * 40234709613440722488007594507218025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS001G030082E2LogArgument / pow2z q11EdgeS001G030082E2LogK) = N3.frac (7017746824608515114944731661195308352721) (10058677403360180622001898626804506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (10058677403360180622001898626804506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (767108231532 : Int) * 10058677403360180622001898626804506250000 ≤ (7017746824608515114944731661195308352721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2645636611209427922033979028574793778496 rfl
  have hInt19 : (7017746824608515114944731661195308352721 : Int) * 1099511627776 < ((767108231532 : Int)+1) * 10058677403360180622001898626804506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7413040792150752699967919598229712471503 rfl
  have hBridge20 : (rdn (q11EdgeS001G030082E2LogArgument / pow2z q11EdgeS001G030082E2LogK)) = N3.frac (767108231532) 1099511627776 := root129_rdn_cert (767108231532 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS001G030082E2LogDown = N3.frac (191777057883) (274877906944) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (767108231532 : Int) * 274877906944 = (191777057883 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS001G030082E2LogArgument / pow2z q11EdgeS001G030082E2LogK)) = q11EdgeS001G030082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS001G030082E2LogUp_exact : rup (q11EdgeS001G030082E2LogArgument / pow2z q11EdgeS001G030082E2LogK) = q11EdgeS001G030082E2LogUp := by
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
  have hBridge15 : pow2z q11EdgeS001G030082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS001G030082E2LogK]
  have hBridge16 : pow2z q11EdgeS001G030082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS001G030082E2LogArgument = N3.frac (7017746824608515114944731661195308352721) (40234709613440722488007594507218025000000) := rfl
  have hInt18 : (40234709613440722488007594507218025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10058677403360180622001898626804506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7017746824608515114944731661195308352721 : Int) * 4 * (10058677403360180622001898626804506250000 : Int) = (7017746824608515114944731661195308352721 : Int) * 40234709613440722488007594507218025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS001G030082E2LogArgument / pow2z q11EdgeS001G030082E2LogK) = N3.frac (7017746824608515114944731661195308352721) (10058677403360180622001898626804506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (10058677403360180622001898626804506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((767108231533 : Int)-1) * 10058677403360180622001898626804506250000 < (7017746824608515114944731661195308352721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2645636611209427922033979028574793778495 rfl
  have hInt26 : (7017746824608515114944731661195308352721 : Int) * 1099511627776 ≤ (767108231533 : Int) * 10058677403360180622001898626804506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7413040792150752699967919598229712471504 rfl
  have hBridge27 : (rup (q11EdgeS001G030082E2LogArgument / pow2z q11EdgeS001G030082E2LogK)) = N3.frac (767108231533) 1099511627776 := root129_rup_cert (767108231533 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS001G030082E2LogUp = N3.frac (767108231533) (1099511627776) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (767108231533 : Int) * 1099511627776 = (767108231533 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS001G030082E2LogArgument / pow2z q11EdgeS001G030082E2LogK)) = q11EdgeS001G030082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS001G030082E2LogY_exact : logCoordinate q11EdgeS001G030082E2LogDown = q11EdgeS001G030082E2LogY := by
  have hBridge1 : q11EdgeS001G030082E2LogDown = N3.frac (191777057883) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((191777057883 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-83100849061 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS001G030082E2LogDown - (1 : Rat)) = N3.frac (-83100849061) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((191777057883 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (466654964827 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS001G030082E2LogDown + (1 : Rat)) = N3.frac (466654964827) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (466654964827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (466654964827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-83100849061 : Int) * 274877906944 * (466654964827 : Int) = (-83100849061 : Int) * 274877906944 * (466654964827 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G030082E2LogDown - (1 : Rat)) / (q11EdgeS001G030082E2LogDown + (1 : Rat))) = N3.frac (-83100849061) (466654964827) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G030082E2LogDown = ((q11EdgeS001G030082E2LogDown - (1 : Rat)) / (q11EdgeS001G030082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G030082E2LogDown = N3.frac (-83100849061) (466654964827) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G030082E2LogY = N3.frac (-83100849061) (466654964827) := rfl
  have hInt23 : (466654964827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (466654964827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-83100849061 : Int) * 466654964827 = (-83100849061 : Int) * 466654964827 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G030082E2LogDown = q11EdgeS001G030082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G030082E2LogH0 : Rat := ((1715209683526847008804076397865337129618837647884633635060305573658215916367956226878287474823170923887039976478145992972 : Rat) / 1696923039489208501429592459258360464203817522017019599138240034958934993356025734483894049374805212369379447448885798785)
def q11EdgeS001G030082E2LogH1 : Rat := ((2648031145927159446954757116802439766921913696996388923601435347608034508471872299773724255497347 : Rat) / 7792384337627315037441006708461835153905420713193702155240735622963738198600645745209960327074665)
def q11EdgeS001G030082E2LogH2 : Rat := ((7322838488059830678843049584033095221655362474477687022373559461774240352 : Rat) / 35783151181433200841665144896315437177117074440643495465617613138292138385)
def q11EdgeS001G030082E2LogH3 : Rat := ((4813618359931154649822378646786229102066390766335 : Rat) / 32863725735149778726302729962305618727788584653413)
def q11EdgeS001G030082E2LogH4 : Rat := ((2457587178206506619774708 : Rat) / 21558918763571172106852971)
def q11EdgeS001G030082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G030082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G030082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G030082E2LogP1 : Rat := ((6905751114659104581721 : Rat) / 217766856197688607139929)
def q11EdgeS001G030082E2LogP2 : Rat := ((47689398457615465395359018424033614367321841 : Rat) / 47422403658224788926843766179373187197386125041)
def q11EdgeS001G030082E2LogP3 : Rat := ((329331116556100182960561735778185512523577016693498352063292668361 : Rat) / 10327027757989379752284313101389736559052546736116448907826150977862089)
def q11EdgeS001G030082E2LogP4 : Rat := ((2274278725249216329800921334037170874307631616964117078056744808838887615652082875629281 : Rat) / 2248884368723611843417317953380039005456109873937576379578855879643214487330633692701287251681)
def q11EdgeS001G030082E2LogP5 : Rat := ((15705602841935263125072057711290037925729275846928308212194079693451528693042768280390523813173098118164972601 : Rat) / 489732478929064502577082960824923654892876629730741587052883126972275611358160385132436955086523870813673722207470649)
def q11EdgeS001G030082E2LogP6 : Rat := ((108458984332087644033659374350224163688491788968690478735468524834130020985007970823966707768074372848762607960078044012255530426321 : Rat) / 106647502314283155378086643401691298196074130294731979220787087639247899290620653317611597968556508013617127476643576359795931868965103443921)
theorem q11EdgeS001G030082E2LogH6_exact : hsum (q11EdgeS001G030082E2LogY ^ 2) 6 0 = q11EdgeS001G030082E2LogH6 := by
  have hBridge1 : q11EdgeS001G030082E2LogY = N3.frac (-83100849061) (466654964827) := rfl
  have hInt2 : (466654964827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (466654964827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (217766856197688607139929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-83100849061 : Int) * (-83100849061 : Int) * (217766856197688607139929 : Int) = (6905751114659104581721 : Int) * 466654964827 * 466654964827 := rfl
  have hBridge6 : (q11EdgeS001G030082E2LogY * q11EdgeS001G030082E2LogY) = N3.frac (6905751114659104581721) (217766856197688607139929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082E2LogY ^ 2) = (q11EdgeS001G030082E2LogY * q11EdgeS001G030082E2LogY) := pow_two q11EdgeS001G030082E2LogY
  have hBridge8 : (q11EdgeS001G030082E2LogY ^ 2) = N3.frac (6905751114659104581721) (217766856197688607139929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G030082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G030082E2LogH5_exact : hsum (q11EdgeS001G030082E2LogY ^ 2) 5 1 = q11EdgeS001G030082E2LogH5 := by
  have hBridge1 : q11EdgeS001G030082E2LogY = N3.frac (-83100849061) (466654964827) := rfl
  have hInt2 : (466654964827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (466654964827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (217766856197688607139929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-83100849061 : Int) * (-83100849061 : Int) * (217766856197688607139929 : Int) = (6905751114659104581721 : Int) * 466654964827 * 466654964827 := rfl
  have hBridge6 : (q11EdgeS001G030082E2LogY * q11EdgeS001G030082E2LogY) = N3.frac (6905751114659104581721) (217766856197688607139929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082E2LogY ^ 2) = (q11EdgeS001G030082E2LogY * q11EdgeS001G030082E2LogY) := pow_two q11EdgeS001G030082E2LogY
  have hBridge8 : (q11EdgeS001G030082E2LogY ^ 2) = N3.frac (6905751114659104581721) (217766856197688607139929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G030082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (217766856197688607139929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6905751114659104581721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 217766856197688607139929 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G030082E2LogY ^ 2) * q11EdgeS001G030082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G030082E2LogY ^ 2) * q11EdgeS001G030082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G030082E2LogY ^ 2) * q11EdgeS001G030082E2LogH6)) = q11EdgeS001G030082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G030082E2LogY ^ 2) 5 0 q11EdgeS001G030082E2LogH6 q11EdgeS001G030082E2LogH5 q11EdgeS001G030082E2LogH6_exact hBridge32
theorem q11EdgeS001G030082E2LogH4_exact : hsum (q11EdgeS001G030082E2LogY ^ 2) 4 2 = q11EdgeS001G030082E2LogH4 := by
  have hBridge1 : q11EdgeS001G030082E2LogY = N3.frac (-83100849061) (466654964827) := rfl
  have hInt2 : (466654964827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (466654964827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (217766856197688607139929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-83100849061 : Int) * (-83100849061 : Int) * (217766856197688607139929 : Int) = (6905751114659104581721 : Int) * 466654964827 * 466654964827 := rfl
  have hBridge6 : (q11EdgeS001G030082E2LogY * q11EdgeS001G030082E2LogY) = N3.frac (6905751114659104581721) (217766856197688607139929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082E2LogY ^ 2) = (q11EdgeS001G030082E2LogY * q11EdgeS001G030082E2LogY) := pow_two q11EdgeS001G030082E2LogY
  have hBridge8 : (q11EdgeS001G030082E2LogY ^ 2) = N3.frac (6905751114659104581721) (217766856197688607139929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082E2LogH4 = N3.frac (2457587178206506619774708) (21558918763571172106852971) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G030082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (217766856197688607139929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2395435418174574678539219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6905751114659104581721 : Int) * (1 : Int) * (2395435418174574678539219 : Int) = (6905751114659104581721 : Int) * 217766856197688607139929 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G030082E2LogY ^ 2) * q11EdgeS001G030082E2LogH5) = N3.frac (6905751114659104581721) (2395435418174574678539219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2395435418174574678539219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21558918763571172106852971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2395435418174574678539219 + (6905751114659104581721 : Int) * 9) * (21558918763571172106852971 : Int) = (2457587178206506619774708 : Int) * 9 * 2395435418174574678539219 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G030082E2LogY ^ 2) * q11EdgeS001G030082E2LogH5)) = N3.frac (2457587178206506619774708) (21558918763571172106852971) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21558918763571172106852971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21558918763571172106852971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2457587178206506619774708 : Int) * 21558918763571172106852971 = (2457587178206506619774708 : Int) * 21558918763571172106852971 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G030082E2LogY ^ 2) * q11EdgeS001G030082E2LogH5)) = q11EdgeS001G030082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G030082E2LogY ^ 2) 4 1 q11EdgeS001G030082E2LogH5 q11EdgeS001G030082E2LogH4 q11EdgeS001G030082E2LogH5_exact hBridge32
theorem q11EdgeS001G030082E2LogH3_exact : hsum (q11EdgeS001G030082E2LogY ^ 2) 3 3 = q11EdgeS001G030082E2LogH3 := by
  have hBridge1 : q11EdgeS001G030082E2LogY = N3.frac (-83100849061) (466654964827) := rfl
  have hInt2 : (466654964827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (466654964827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (217766856197688607139929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-83100849061 : Int) * (-83100849061 : Int) * (217766856197688607139929 : Int) = (6905751114659104581721 : Int) * 466654964827 * 466654964827 := rfl
  have hBridge6 : (q11EdgeS001G030082E2LogY * q11EdgeS001G030082E2LogY) = N3.frac (6905751114659104581721) (217766856197688607139929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082E2LogY ^ 2) = (q11EdgeS001G030082E2LogY * q11EdgeS001G030082E2LogY) := pow_two q11EdgeS001G030082E2LogY
  have hBridge8 : (q11EdgeS001G030082E2LogY ^ 2) = N3.frac (6905751114659104581721) (217766856197688607139929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082E2LogH3 = N3.frac (4813618359931154649822378646786229102066390766335) (32863725735149778726302729962305618727788584653413) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G030082E2LogH4 = N3.frac (2457587178206506619774708) (21558918763571172106852971) := rfl
  have hInt19 : (217766856197688607139929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21558918763571172106852971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4694817962164254103757532851757945532541226379059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6905751114659104581721 : Int) * (2457587178206506619774708 : Int) * (4694817962164254103757532851757945532541226379059 : Int) = (16971485395271506580692256432611938503594912468 : Int) * 217766856197688607139929 * 21558918763571172106852971 := rfl
  have hBridge23 : ((q11EdgeS001G030082E2LogY ^ 2) * q11EdgeS001G030082E2LogH4) = N3.frac (16971485395271506580692256432611938503594912468) (4694817962164254103757532851757945532541226379059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4694817962164254103757532851757945532541226379059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (32863725735149778726302729962305618727788584653413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4694817962164254103757532851757945532541226379059 + (16971485395271506580692256432611938503594912468 : Int) * 7) * (32863725735149778726302729962305618727788584653413 : Int) = (4813618359931154649822378646786229102066390766335 : Int) * 7 * 4694817962164254103757532851757945532541226379059 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G030082E2LogY ^ 2) * q11EdgeS001G030082E2LogH4)) = N3.frac (4813618359931154649822378646786229102066390766335) (32863725735149778726302729962305618727788584653413) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (32863725735149778726302729962305618727788584653413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32863725735149778726302729962305618727788584653413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4813618359931154649822378646786229102066390766335 : Int) * 32863725735149778726302729962305618727788584653413 = (4813618359931154649822378646786229102066390766335 : Int) * 32863725735149778726302729962305618727788584653413 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G030082E2LogY ^ 2) * q11EdgeS001G030082E2LogH4)) = q11EdgeS001G030082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G030082E2LogY ^ 2) 3 2 q11EdgeS001G030082E2LogH4 q11EdgeS001G030082E2LogH3 q11EdgeS001G030082E2LogH4_exact hBridge32
theorem q11EdgeS001G030082E2LogH2_exact : hsum (q11EdgeS001G030082E2LogY ^ 2) 2 4 = q11EdgeS001G030082E2LogH2 := by
  have hBridge1 : q11EdgeS001G030082E2LogY = N3.frac (-83100849061) (466654964827) := rfl
  have hInt2 : (466654964827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (466654964827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (217766856197688607139929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-83100849061 : Int) * (-83100849061 : Int) * (217766856197688607139929 : Int) = (6905751114659104581721 : Int) * 466654964827 * 466654964827 := rfl
  have hBridge6 : (q11EdgeS001G030082E2LogY * q11EdgeS001G030082E2LogY) = N3.frac (6905751114659104581721) (217766856197688607139929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082E2LogY ^ 2) = (q11EdgeS001G030082E2LogY * q11EdgeS001G030082E2LogY) := pow_two q11EdgeS001G030082E2LogY
  have hBridge8 : (q11EdgeS001G030082E2LogY ^ 2) = N3.frac (6905751114659104581721) (217766856197688607139929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082E2LogH2 = N3.frac (7322838488059830678843049584033095221655362474477687022373559461774240352) (35783151181433200841665144896315437177117074440643495465617613138292138385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G030082E2LogH3 = N3.frac (4813618359931154649822378646786229102066390766335) (32863725735149778726302729962305618727788584653413) := rfl
  have hInt19 : (217766856197688607139929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32863725735149778726302729962305618727788584653413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7156630236286640168333028979263087435423414888128699093123522627658427677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6905751114659104581721 : Int) * (4813618359931154649822378646786229102066390766335 : Int) * (7156630236286640168333028979263087435423414888128699093123522627658427677 : Int) = (33241650354638102102004120954001557246389517269797585850007366823162535 : Int) * 217766856197688607139929 * 32863725735149778726302729962305618727788584653413 := rfl
  have hBridge23 : ((q11EdgeS001G030082E2LogY ^ 2) * q11EdgeS001G030082E2LogH3) = N3.frac (33241650354638102102004120954001557246389517269797585850007366823162535) (7156630236286640168333028979263087435423414888128699093123522627658427677) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7156630236286640168333028979263087435423414888128699093123522627658427677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (35783151181433200841665144896315437177117074440643495465617613138292138385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7156630236286640168333028979263087435423414888128699093123522627658427677 + (33241650354638102102004120954001557246389517269797585850007366823162535 : Int) * 5) * (35783151181433200841665144896315437177117074440643495465617613138292138385 : Int) = (7322838488059830678843049584033095221655362474477687022373559461774240352 : Int) * 5 * 7156630236286640168333028979263087435423414888128699093123522627658427677 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G030082E2LogY ^ 2) * q11EdgeS001G030082E2LogH3)) = N3.frac (7322838488059830678843049584033095221655362474477687022373559461774240352) (35783151181433200841665144896315437177117074440643495465617613138292138385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (35783151181433200841665144896315437177117074440643495465617613138292138385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (35783151181433200841665144896315437177117074440643495465617613138292138385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7322838488059830678843049584033095221655362474477687022373559461774240352 : Int) * 35783151181433200841665144896315437177117074440643495465617613138292138385 = (7322838488059830678843049584033095221655362474477687022373559461774240352 : Int) * 35783151181433200841665144896315437177117074440643495465617613138292138385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G030082E2LogY ^ 2) * q11EdgeS001G030082E2LogH3)) = q11EdgeS001G030082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G030082E2LogY ^ 2) 2 3 q11EdgeS001G030082E2LogH3 q11EdgeS001G030082E2LogH2 q11EdgeS001G030082E2LogH3_exact hBridge32
theorem q11EdgeS001G030082E2LogH1_exact : hsum (q11EdgeS001G030082E2LogY ^ 2) 1 5 = q11EdgeS001G030082E2LogH1 := by
  have hBridge1 : q11EdgeS001G030082E2LogY = N3.frac (-83100849061) (466654964827) := rfl
  have hInt2 : (466654964827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (466654964827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (217766856197688607139929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-83100849061 : Int) * (-83100849061 : Int) * (217766856197688607139929 : Int) = (6905751114659104581721 : Int) * 466654964827 * 466654964827 := rfl
  have hBridge6 : (q11EdgeS001G030082E2LogY * q11EdgeS001G030082E2LogY) = N3.frac (6905751114659104581721) (217766856197688607139929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082E2LogY ^ 2) = (q11EdgeS001G030082E2LogY * q11EdgeS001G030082E2LogY) := pow_two q11EdgeS001G030082E2LogY
  have hBridge8 : (q11EdgeS001G030082E2LogY ^ 2) = N3.frac (6905751114659104581721) (217766856197688607139929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082E2LogH1 = N3.frac (2648031145927159446954757116802439766921913696996388923601435347608034508471872299773724255497347) (7792384337627315037441006708461835153905420713193702155240735622963738198600645745209960327074665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G030082E2LogH2 = N3.frac (7322838488059830678843049584033095221655362474477687022373559461774240352) (35783151181433200841665144896315437177117074440643495465617613138292138385) := rfl
  have hInt19 : (217766856197688607139929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (35783151181433200841665144896315437177117074440643495465617613138292138385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7792384337627315037441006708461835153905420713193702155240735622963738198600645745209960327074665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6905751114659104581721 : Int) * (7322838488059830678843049584033095221655362474477687022373559461774240352 : Int) * (7792384337627315037441006708461835153905420713193702155240735622963738198600645745209960327074665 : Int) = (50569700051387767807754880648494715620106792598488205187856806620121775604990384703737479805792 : Int) * 217766856197688607139929 * 35783151181433200841665144896315437177117074440643495465617613138292138385 := rfl
  have hBridge23 : ((q11EdgeS001G030082E2LogY ^ 2) * q11EdgeS001G030082E2LogH2) = N3.frac (50569700051387767807754880648494715620106792598488205187856806620121775604990384703737479805792) (7792384337627315037441006708461835153905420713193702155240735622963738198600645745209960327074665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7792384337627315037441006708461835153905420713193702155240735622963738198600645745209960327074665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7792384337627315037441006708461835153905420713193702155240735622963738198600645745209960327074665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7792384337627315037441006708461835153905420713193702155240735622963738198600645745209960327074665 + (50569700051387767807754880648494715620106792598488205187856806620121775604990384703737479805792 : Int) * 3) * (7792384337627315037441006708461835153905420713193702155240735622963738198600645745209960327074665 : Int) = (2648031145927159446954757116802439766921913696996388923601435347608034508471872299773724255497347 : Int) * 3 * 7792384337627315037441006708461835153905420713193702155240735622963738198600645745209960327074665 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G030082E2LogY ^ 2) * q11EdgeS001G030082E2LogH2)) = N3.frac (2648031145927159446954757116802439766921913696996388923601435347608034508471872299773724255497347) (7792384337627315037441006708461835153905420713193702155240735622963738198600645745209960327074665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7792384337627315037441006708461835153905420713193702155240735622963738198600645745209960327074665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7792384337627315037441006708461835153905420713193702155240735622963738198600645745209960327074665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2648031145927159446954757116802439766921913696996388923601435347608034508471872299773724255497347 : Int) * 7792384337627315037441006708461835153905420713193702155240735622963738198600645745209960327074665 = (2648031145927159446954757116802439766921913696996388923601435347608034508471872299773724255497347 : Int) * 7792384337627315037441006708461835153905420713193702155240735622963738198600645745209960327074665 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G030082E2LogY ^ 2) * q11EdgeS001G030082E2LogH2)) = q11EdgeS001G030082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G030082E2LogY ^ 2) 1 4 q11EdgeS001G030082E2LogH2 q11EdgeS001G030082E2LogH1 q11EdgeS001G030082E2LogH2_exact hBridge32
theorem q11EdgeS001G030082E2LogH0_exact : hsum (q11EdgeS001G030082E2LogY ^ 2) 0 6 = q11EdgeS001G030082E2LogH0 := by
  have hBridge1 : q11EdgeS001G030082E2LogY = N3.frac (-83100849061) (466654964827) := rfl
  have hInt2 : (466654964827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (466654964827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (217766856197688607139929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-83100849061 : Int) * (-83100849061 : Int) * (217766856197688607139929 : Int) = (6905751114659104581721 : Int) * 466654964827 * 466654964827 := rfl
  have hBridge6 : (q11EdgeS001G030082E2LogY * q11EdgeS001G030082E2LogY) = N3.frac (6905751114659104581721) (217766856197688607139929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082E2LogY ^ 2) = (q11EdgeS001G030082E2LogY * q11EdgeS001G030082E2LogY) := pow_two q11EdgeS001G030082E2LogY
  have hBridge8 : (q11EdgeS001G030082E2LogY ^ 2) = N3.frac (6905751114659104581721) (217766856197688607139929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082E2LogH0 = N3.frac (1715209683526847008804076397865337129618837647884633635060305573658215916367956226878287474823170923887039976478145992972) (1696923039489208501429592459258360464203817522017019599138240034958934993356025734483894049374805212369379447448885798785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G030082E2LogH1 = N3.frac (2648031145927159446954757116802439766921913696996388923601435347608034508471872299773724255497347) (7792384337627315037441006708461835153905420713193702155240735622963738198600645745209960327074665) := rfl
  have hInt19 : (217766856197688607139929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7792384337627315037441006708461835153905420713193702155240735622963738198600645745209960327074665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1696923039489208501429592459258360464203817522017019599138240034958934993356025734483894049374805212369379447448885798785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6905751114659104581721 : Int) * (2648031145927159446954757116802439766921913696996388923601435347608034508471872299773724255497347 : Int) * (1696923039489208501429592459258360464203817522017019599138240034958934993356025734483894049374805212369379447448885798785 : Int) = (18286644037638507374483938606976665415020125867614035922065538699280923011930492394393425448365711517660529029260194187 : Int) * 217766856197688607139929 * 7792384337627315037441006708461835153905420713193702155240735622963738198600645745209960327074665 := rfl
  have hBridge23 : ((q11EdgeS001G030082E2LogY ^ 2) * q11EdgeS001G030082E2LogH1) = N3.frac (18286644037638507374483938606976665415020125867614035922065538699280923011930492394393425448365711517660529029260194187) (1696923039489208501429592459258360464203817522017019599138240034958934993356025734483894049374805212369379447448885798785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1696923039489208501429592459258360464203817522017019599138240034958934993356025734483894049374805212369379447448885798785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1696923039489208501429592459258360464203817522017019599138240034958934993356025734483894049374805212369379447448885798785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1696923039489208501429592459258360464203817522017019599138240034958934993356025734483894049374805212369379447448885798785 + (18286644037638507374483938606976665415020125867614035922065538699280923011930492394393425448365711517660529029260194187 : Int) * 1) * (1696923039489208501429592459258360464203817522017019599138240034958934993356025734483894049374805212369379447448885798785 : Int) = (1715209683526847008804076397865337129618837647884633635060305573658215916367956226878287474823170923887039976478145992972 : Int) * 1 * 1696923039489208501429592459258360464203817522017019599138240034958934993356025734483894049374805212369379447448885798785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G030082E2LogY ^ 2) * q11EdgeS001G030082E2LogH1)) = N3.frac (1715209683526847008804076397865337129618837647884633635060305573658215916367956226878287474823170923887039976478145992972) (1696923039489208501429592459258360464203817522017019599138240034958934993356025734483894049374805212369379447448885798785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1696923039489208501429592459258360464203817522017019599138240034958934993356025734483894049374805212369379447448885798785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1696923039489208501429592459258360464203817522017019599138240034958934993356025734483894049374805212369379447448885798785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1715209683526847008804076397865337129618837647884633635060305573658215916367956226878287474823170923887039976478145992972 : Int) * 1696923039489208501429592459258360464203817522017019599138240034958934993356025734483894049374805212369379447448885798785 = (1715209683526847008804076397865337129618837647884633635060305573658215916367956226878287474823170923887039976478145992972 : Int) * 1696923039489208501429592459258360464203817522017019599138240034958934993356025734483894049374805212369379447448885798785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G030082E2LogY ^ 2) * q11EdgeS001G030082E2LogH1)) = q11EdgeS001G030082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G030082E2LogY ^ 2) 0 5 q11EdgeS001G030082E2LogH1 q11EdgeS001G030082E2LogH0 q11EdgeS001G030082E2LogH1_exact hBridge32
theorem q11EdgeS001G030082E2LogP0_exact : (q11EdgeS001G030082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G030082E2LogP0 := by
  have hBridge1 : q11EdgeS001G030082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G030082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G030082E2LogP1_exact : (q11EdgeS001G030082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G030082E2LogP1 := by
  have hBridge1 : q11EdgeS001G030082E2LogP1 = N3.frac (6905751114659104581721) (217766856197688607139929) := rfl
  have hBridge2 : q11EdgeS001G030082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G030082E2LogY = N3.frac (-83100849061) (466654964827) := rfl
  have hInt4 : (466654964827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (466654964827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (217766856197688607139929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-83100849061 : Int) * (-83100849061 : Int) * (217766856197688607139929 : Int) = (6905751114659104581721 : Int) * 466654964827 * 466654964827 := rfl
  have hBridge8 : (q11EdgeS001G030082E2LogY * q11EdgeS001G030082E2LogY) = N3.frac (6905751114659104581721) (217766856197688607139929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082E2LogY ^ 2) = (q11EdgeS001G030082E2LogY * q11EdgeS001G030082E2LogY) := pow_two q11EdgeS001G030082E2LogY
  have hBridge10 : (q11EdgeS001G030082E2LogY ^ 2) = N3.frac (6905751114659104581721) (217766856197688607139929) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (217766856197688607139929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (217766856197688607139929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (6905751114659104581721 : Int) * (217766856197688607139929 : Int) = (6905751114659104581721 : Int) * 1 * 217766856197688607139929 := rfl
  have hBridge15 : (q11EdgeS001G030082E2LogP0 * (q11EdgeS001G030082E2LogY ^ 2)) = N3.frac (6905751114659104581721) (217766856197688607139929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (217766856197688607139929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (217766856197688607139929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6905751114659104581721 : Int) * 217766856197688607139929 = (6905751114659104581721 : Int) * 217766856197688607139929 := rfl
  have hBridge19 : (q11EdgeS001G030082E2LogP0 * (q11EdgeS001G030082E2LogY ^ 2)) = q11EdgeS001G030082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082E2LogY ^ 2) 0 q11EdgeS001G030082E2LogP0 q11EdgeS001G030082E2LogP1 q11EdgeS001G030082E2LogP0_exact hBridge19
theorem q11EdgeS001G030082E2LogP2_exact : (q11EdgeS001G030082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G030082E2LogP2 := by
  have hBridge1 : q11EdgeS001G030082E2LogP2 = N3.frac (47689398457615465395359018424033614367321841) (47422403658224788926843766179373187197386125041) := rfl
  have hBridge2 : q11EdgeS001G030082E2LogP1 = N3.frac (6905751114659104581721) (217766856197688607139929) := rfl
  have hBridge3 : q11EdgeS001G030082E2LogY = N3.frac (-83100849061) (466654964827) := rfl
  have hInt4 : (466654964827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (466654964827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (217766856197688607139929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-83100849061 : Int) * (-83100849061 : Int) * (217766856197688607139929 : Int) = (6905751114659104581721 : Int) * 466654964827 * 466654964827 := rfl
  have hBridge8 : (q11EdgeS001G030082E2LogY * q11EdgeS001G030082E2LogY) = N3.frac (6905751114659104581721) (217766856197688607139929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082E2LogY ^ 2) = (q11EdgeS001G030082E2LogY * q11EdgeS001G030082E2LogY) := pow_two q11EdgeS001G030082E2LogY
  have hBridge10 : (q11EdgeS001G030082E2LogY ^ 2) = N3.frac (6905751114659104581721) (217766856197688607139929) := hBridge9.trans hBridge8
  have hInt11 : (217766856197688607139929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (217766856197688607139929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (47422403658224788926843766179373187197386125041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6905751114659104581721 : Int) * (6905751114659104581721 : Int) * (47422403658224788926843766179373187197386125041 : Int) = (47689398457615465395359018424033614367321841 : Int) * 217766856197688607139929 * 217766856197688607139929 := rfl
  have hBridge15 : (q11EdgeS001G030082E2LogP1 * (q11EdgeS001G030082E2LogY ^ 2)) = N3.frac (47689398457615465395359018424033614367321841) (47422403658224788926843766179373187197386125041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (47422403658224788926843766179373187197386125041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (47422403658224788926843766179373187197386125041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (47689398457615465395359018424033614367321841 : Int) * 47422403658224788926843766179373187197386125041 = (47689398457615465395359018424033614367321841 : Int) * 47422403658224788926843766179373187197386125041 := rfl
  have hBridge19 : (q11EdgeS001G030082E2LogP1 * (q11EdgeS001G030082E2LogY ^ 2)) = q11EdgeS001G030082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082E2LogY ^ 2) 1 q11EdgeS001G030082E2LogP1 q11EdgeS001G030082E2LogP2 q11EdgeS001G030082E2LogP1_exact hBridge19
theorem q11EdgeS001G030082E2LogP3_exact : (q11EdgeS001G030082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G030082E2LogP3 := by
  have hBridge1 : q11EdgeS001G030082E2LogP3 = N3.frac (329331116556100182960561735778185512523577016693498352063292668361) (10327027757989379752284313101389736559052546736116448907826150977862089) := rfl
  have hBridge2 : q11EdgeS001G030082E2LogP2 = N3.frac (47689398457615465395359018424033614367321841) (47422403658224788926843766179373187197386125041) := rfl
  have hBridge3 : q11EdgeS001G030082E2LogY = N3.frac (-83100849061) (466654964827) := rfl
  have hInt4 : (466654964827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (466654964827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (217766856197688607139929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-83100849061 : Int) * (-83100849061 : Int) * (217766856197688607139929 : Int) = (6905751114659104581721 : Int) * 466654964827 * 466654964827 := rfl
  have hBridge8 : (q11EdgeS001G030082E2LogY * q11EdgeS001G030082E2LogY) = N3.frac (6905751114659104581721) (217766856197688607139929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082E2LogY ^ 2) = (q11EdgeS001G030082E2LogY * q11EdgeS001G030082E2LogY) := pow_two q11EdgeS001G030082E2LogY
  have hBridge10 : (q11EdgeS001G030082E2LogY ^ 2) = N3.frac (6905751114659104581721) (217766856197688607139929) := hBridge9.trans hBridge8
  have hInt11 : (47422403658224788926843766179373187197386125041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (217766856197688607139929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10327027757989379752284313101389736559052546736116448907826150977862089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (47689398457615465395359018424033614367321841 : Int) * (6905751114659104581721 : Int) * (10327027757989379752284313101389736559052546736116448907826150977862089 : Int) = (329331116556100182960561735778185512523577016693498352063292668361 : Int) * 47422403658224788926843766179373187197386125041 * 217766856197688607139929 := rfl
  have hBridge15 : (q11EdgeS001G030082E2LogP2 * (q11EdgeS001G030082E2LogY ^ 2)) = N3.frac (329331116556100182960561735778185512523577016693498352063292668361) (10327027757989379752284313101389736559052546736116448907826150977862089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10327027757989379752284313101389736559052546736116448907826150977862089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10327027757989379752284313101389736559052546736116448907826150977862089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (329331116556100182960561735778185512523577016693498352063292668361 : Int) * 10327027757989379752284313101389736559052546736116448907826150977862089 = (329331116556100182960561735778185512523577016693498352063292668361 : Int) * 10327027757989379752284313101389736559052546736116448907826150977862089 := rfl
  have hBridge19 : (q11EdgeS001G030082E2LogP2 * (q11EdgeS001G030082E2LogY ^ 2)) = q11EdgeS001G030082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082E2LogY ^ 2) 2 q11EdgeS001G030082E2LogP2 q11EdgeS001G030082E2LogP3 q11EdgeS001G030082E2LogP2_exact hBridge19
theorem q11EdgeS001G030082E2LogP4_exact : (q11EdgeS001G030082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G030082E2LogP4 := by
  have hBridge1 : q11EdgeS001G030082E2LogP4 = N3.frac (2274278725249216329800921334037170874307631616964117078056744808838887615652082875629281) (2248884368723611843417317953380039005456109873937576379578855879643214487330633692701287251681) := rfl
  have hBridge2 : q11EdgeS001G030082E2LogP3 = N3.frac (329331116556100182960561735778185512523577016693498352063292668361) (10327027757989379752284313101389736559052546736116448907826150977862089) := rfl
  have hBridge3 : q11EdgeS001G030082E2LogY = N3.frac (-83100849061) (466654964827) := rfl
  have hInt4 : (466654964827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (466654964827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (217766856197688607139929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-83100849061 : Int) * (-83100849061 : Int) * (217766856197688607139929 : Int) = (6905751114659104581721 : Int) * 466654964827 * 466654964827 := rfl
  have hBridge8 : (q11EdgeS001G030082E2LogY * q11EdgeS001G030082E2LogY) = N3.frac (6905751114659104581721) (217766856197688607139929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082E2LogY ^ 2) = (q11EdgeS001G030082E2LogY * q11EdgeS001G030082E2LogY) := pow_two q11EdgeS001G030082E2LogY
  have hBridge10 : (q11EdgeS001G030082E2LogY ^ 2) = N3.frac (6905751114659104581721) (217766856197688607139929) := hBridge9.trans hBridge8
  have hInt11 : (10327027757989379752284313101389736559052546736116448907826150977862089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (217766856197688607139929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2248884368723611843417317953380039005456109873937576379578855879643214487330633692701287251681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (329331116556100182960561735778185512523577016693498352063292668361 : Int) * (6905751114659104581721 : Int) * (2248884368723611843417317953380039005456109873937576379578855879643214487330633692701287251681 : Int) = (2274278725249216329800921334037170874307631616964117078056744808838887615652082875629281 : Int) * 10327027757989379752284313101389736559052546736116448907826150977862089 * 217766856197688607139929 := rfl
  have hBridge15 : (q11EdgeS001G030082E2LogP3 * (q11EdgeS001G030082E2LogY ^ 2)) = N3.frac (2274278725249216329800921334037170874307631616964117078056744808838887615652082875629281) (2248884368723611843417317953380039005456109873937576379578855879643214487330633692701287251681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2248884368723611843417317953380039005456109873937576379578855879643214487330633692701287251681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2248884368723611843417317953380039005456109873937576379578855879643214487330633692701287251681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2274278725249216329800921334037170874307631616964117078056744808838887615652082875629281 : Int) * 2248884368723611843417317953380039005456109873937576379578855879643214487330633692701287251681 = (2274278725249216329800921334037170874307631616964117078056744808838887615652082875629281 : Int) * 2248884368723611843417317953380039005456109873937576379578855879643214487330633692701287251681 := rfl
  have hBridge19 : (q11EdgeS001G030082E2LogP3 * (q11EdgeS001G030082E2LogY ^ 2)) = q11EdgeS001G030082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082E2LogY ^ 2) 3 q11EdgeS001G030082E2LogP3 q11EdgeS001G030082E2LogP4 q11EdgeS001G030082E2LogP3_exact hBridge19
theorem q11EdgeS001G030082E2LogP5_exact : (q11EdgeS001G030082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G030082E2LogP5 := by
  have hBridge1 : q11EdgeS001G030082E2LogP5 = N3.frac (15705602841935263125072057711290037925729275846928308212194079693451528693042768280390523813173098118164972601) (489732478929064502577082960824923654892876629730741587052883126972275611358160385132436955086523870813673722207470649) := rfl
  have hBridge2 : q11EdgeS001G030082E2LogP4 = N3.frac (2274278725249216329800921334037170874307631616964117078056744808838887615652082875629281) (2248884368723611843417317953380039005456109873937576379578855879643214487330633692701287251681) := rfl
  have hBridge3 : q11EdgeS001G030082E2LogY = N3.frac (-83100849061) (466654964827) := rfl
  have hInt4 : (466654964827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (466654964827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (217766856197688607139929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-83100849061 : Int) * (-83100849061 : Int) * (217766856197688607139929 : Int) = (6905751114659104581721 : Int) * 466654964827 * 466654964827 := rfl
  have hBridge8 : (q11EdgeS001G030082E2LogY * q11EdgeS001G030082E2LogY) = N3.frac (6905751114659104581721) (217766856197688607139929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082E2LogY ^ 2) = (q11EdgeS001G030082E2LogY * q11EdgeS001G030082E2LogY) := pow_two q11EdgeS001G030082E2LogY
  have hBridge10 : (q11EdgeS001G030082E2LogY ^ 2) = N3.frac (6905751114659104581721) (217766856197688607139929) := hBridge9.trans hBridge8
  have hInt11 : (2248884368723611843417317953380039005456109873937576379578855879643214487330633692701287251681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (217766856197688607139929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (489732478929064502577082960824923654892876629730741587052883126972275611358160385132436955086523870813673722207470649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2274278725249216329800921334037170874307631616964117078056744808838887615652082875629281 : Int) * (6905751114659104581721 : Int) * (489732478929064502577082960824923654892876629730741587052883126972275611358160385132436955086523870813673722207470649 : Int) = (15705602841935263125072057711290037925729275846928308212194079693451528693042768280390523813173098118164972601 : Int) * 2248884368723611843417317953380039005456109873937576379578855879643214487330633692701287251681 * 217766856197688607139929 := rfl
  have hBridge15 : (q11EdgeS001G030082E2LogP4 * (q11EdgeS001G030082E2LogY ^ 2)) = N3.frac (15705602841935263125072057711290037925729275846928308212194079693451528693042768280390523813173098118164972601) (489732478929064502577082960824923654892876629730741587052883126972275611358160385132436955086523870813673722207470649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (489732478929064502577082960824923654892876629730741587052883126972275611358160385132436955086523870813673722207470649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (489732478929064502577082960824923654892876629730741587052883126972275611358160385132436955086523870813673722207470649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15705602841935263125072057711290037925729275846928308212194079693451528693042768280390523813173098118164972601 : Int) * 489732478929064502577082960824923654892876629730741587052883126972275611358160385132436955086523870813673722207470649 = (15705602841935263125072057711290037925729275846928308212194079693451528693042768280390523813173098118164972601 : Int) * 489732478929064502577082960824923654892876629730741587052883126972275611358160385132436955086523870813673722207470649 := rfl
  have hBridge19 : (q11EdgeS001G030082E2LogP4 * (q11EdgeS001G030082E2LogY ^ 2)) = q11EdgeS001G030082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082E2LogY ^ 2) 4 q11EdgeS001G030082E2LogP4 q11EdgeS001G030082E2LogP5 q11EdgeS001G030082E2LogP4_exact hBridge19
theorem q11EdgeS001G030082E2LogP6_exact : (q11EdgeS001G030082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G030082E2LogP6 := by
  have hBridge1 : q11EdgeS001G030082E2LogP6 = N3.frac (108458984332087644033659374350224163688491788968690478735468524834130020985007970823966707768074372848762607960078044012255530426321) (106647502314283155378086643401691298196074130294731979220787087639247899290620653317611597968556508013617127476643576359795931868965103443921) := rfl
  have hBridge2 : q11EdgeS001G030082E2LogP5 = N3.frac (15705602841935263125072057711290037925729275846928308212194079693451528693042768280390523813173098118164972601) (489732478929064502577082960824923654892876629730741587052883126972275611358160385132436955086523870813673722207470649) := rfl
  have hBridge3 : q11EdgeS001G030082E2LogY = N3.frac (-83100849061) (466654964827) := rfl
  have hInt4 : (466654964827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (466654964827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (217766856197688607139929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-83100849061 : Int) * (-83100849061 : Int) * (217766856197688607139929 : Int) = (6905751114659104581721 : Int) * 466654964827 * 466654964827 := rfl
  have hBridge8 : (q11EdgeS001G030082E2LogY * q11EdgeS001G030082E2LogY) = N3.frac (6905751114659104581721) (217766856197688607139929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082E2LogY ^ 2) = (q11EdgeS001G030082E2LogY * q11EdgeS001G030082E2LogY) := pow_two q11EdgeS001G030082E2LogY
  have hBridge10 : (q11EdgeS001G030082E2LogY ^ 2) = N3.frac (6905751114659104581721) (217766856197688607139929) := hBridge9.trans hBridge8
  have hInt11 : (489732478929064502577082960824923654892876629730741587052883126972275611358160385132436955086523870813673722207470649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (217766856197688607139929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (106647502314283155378086643401691298196074130294731979220787087639247899290620653317611597968556508013617127476643576359795931868965103443921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15705602841935263125072057711290037925729275846928308212194079693451528693042768280390523813173098118164972601 : Int) * (6905751114659104581721 : Int) * (106647502314283155378086643401691298196074130294731979220787087639247899290620653317611597968556508013617127476643576359795931868965103443921 : Int) = (108458984332087644033659374350224163688491788968690478735468524834130020985007970823966707768074372848762607960078044012255530426321 : Int) * 489732478929064502577082960824923654892876629730741587052883126972275611358160385132436955086523870813673722207470649 * 217766856197688607139929 := rfl
  have hBridge15 : (q11EdgeS001G030082E2LogP5 * (q11EdgeS001G030082E2LogY ^ 2)) = N3.frac (108458984332087644033659374350224163688491788968690478735468524834130020985007970823966707768074372848762607960078044012255530426321) (106647502314283155378086643401691298196074130294731979220787087639247899290620653317611597968556508013617127476643576359795931868965103443921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (106647502314283155378086643401691298196074130294731979220787087639247899290620653317611597968556508013617127476643576359795931868965103443921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (106647502314283155378086643401691298196074130294731979220787087639247899290620653317611597968556508013617127476643576359795931868965103443921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (108458984332087644033659374350224163688491788968690478735468524834130020985007970823966707768074372848762607960078044012255530426321 : Int) * 106647502314283155378086643401691298196074130294731979220787087639247899290620653317611597968556508013617127476643576359795931868965103443921 = (108458984332087644033659374350224163688491788968690478735468524834130020985007970823966707768074372848762607960078044012255530426321 : Int) * 106647502314283155378086643401691298196074130294731979220787087639247899290620653317611597968556508013617127476643576359795931868965103443921 := rfl
  have hBridge19 : (q11EdgeS001G030082E2LogP5 * (q11EdgeS001G030082E2LogY ^ 2)) = q11EdgeS001G030082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082E2LogY ^ 2) 5 q11EdgeS001G030082E2LogP5 q11EdgeS001G030082E2LogP6 q11EdgeS001G030082E2LogP5_exact hBridge19
def q11EdgeS001G030082E2LogPositive : QI := ⟨((-120003986959 : Rat) / 68719476736), ((-1920063790519 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G030082E2LogPositive_exact : logPos q11EdgeS001G030082E2LogArgument q11EdgeS001G030082E2LogK = q11EdgeS001G030082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G030082E2LogArgument q11EdgeS001G030082E2LogK q11EdgeS001G030082E2LogDown q11EdgeS001G030082E2LogUp q11EdgeS001G030082E2LogY q11EdgeS001G030082E2LogH0 q11EdgeS001G030082E2LogP6 q11EdgeS001G030082E2LogPositive
    q11EdgeS001G030082E2LogDown_exact q11EdgeS001G030082E2LogUp_exact q11EdgeS001G030082E2LogY_exact q11EdgeS001G030082E2LogH0_exact q11EdgeS001G030082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082E2LogDown = N3.frac (191777057883) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G030082E2LogUp = N3.frac (767108231533) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G030082E2LogY = N3.frac (-83100849061) (466654964827) := rfl
  have hBridge7 : q11EdgeS001G030082E2LogH0 = N3.frac (1715209683526847008804076397865337129618837647884633635060305573658215916367956226878287474823170923887039976478145992972) (1696923039489208501429592459258360464203817522017019599138240034958934993356025734483894049374805212369379447448885798785) := rfl
  have hBridge8 : q11EdgeS001G030082E2LogP6 = N3.frac (108458984332087644033659374350224163688491788968690478735468524834130020985007970823966707768074372848762607960078044012255530426321) (106647502314283155378086643401691298196074130294731979220787087639247899290620653317611597968556508013617127476643576359795931868965103443921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (191777057883 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 191777057882 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G030082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (466654964827 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 466654964826 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-83100849061 : Int) * 1 < (0 : Int) * 466654964827 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 83100849060 rfl
  have hBridge16 : q11EdgeS001G030082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G030082E2LogY) = N3.frac (83100849061) (466654964827) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-83100849061) (466654964827))
  have hInt18 : (466654964827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1696923039489208501429592459258360464203817522017019599138240034958934993356025734483894049374805212369379447448885798785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (791877561306962525280695848292154632928719858295978579131225043024445059713935667814088418608994327718209031381076497312353974335195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-83100849061 : Int) * (1715209683526847008804076397865337129618837647884633635060305573658215916367956226878287474823170923887039976478145992972 : Int) * (791877561306962525280695848292154632928719858295978579131225043024445059713935667814088418608994327718209031381076497312353974335195 : Int) = (-142535381018730091419866890860519963412334019839125205648430211109108418468641329746867638663447164611340828499383400527088138799292 : Int) * 466654964827 * 1696923039489208501429592459258360464203817522017019599138240034958934993356025734483894049374805212369379447448885798785 := rfl
  have hBridge22 : (q11EdgeS001G030082E2LogY * q11EdgeS001G030082E2LogH0) = N3.frac (-142535381018730091419866890860519963412334019839125205648430211109108418468641329746867638663447164611340828499383400527088138799292) (791877561306962525280695848292154632928719858295978579131225043024445059713935667814088418608994327718209031381076497312353974335195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (791877561306962525280695848292154632928719858295978579131225043024445059713935667814088418608994327718209031381076497312353974335195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (791877561306962525280695848292154632928719858295978579131225043024445059713935667814088418608994327718209031381076497312353974335195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-142535381018730091419866890860519963412334019839125205648430211109108418468641329746867638663447164611340828499383400527088138799292 : Int) * (791877561306962525280695848292154632928719858295978579131225043024445059713935667814088418608994327718209031381076497312353974335195 : Int) = (-285070762037460182839733781721039926824668039678250411296860422218216836937282659493735277326894329222681656998766801054176277598584 : Int) * 1 * 791877561306962525280695848292154632928719858295978579131225043024445059713935667814088418608994327718209031381076497312353974335195 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G030082E2LogY * q11EdgeS001G030082E2LogH0)) = N3.frac (-285070762037460182839733781721039926824668039678250411296860422218216836937282659493735277326894329222681656998766801054176277598584) (791877561306962525280695848292154632928719858295978579131225043024445059713935667814088418608994327718209031381076497312353974335195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (466654964827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (106647502314283155378086643401691298196074130294731979220787087639247899290620653317611597968556508013617127476643576359795931868965103443921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (49767586441359206972679598463174744392000941822172766906668493249548994908198219224929801109664001899056444259657883390196059283209598720513370821966667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (83100849061 : Int) * (108458984332087644033659374350224163688491788968690478735468524834130020985007970823966707768074372848762607960078044012255530426321 : Int) * (49767586441359206972679598463174744392000941822172766906668493249548994908198219224929801109664001899056444259657883390196059283209598720513370821966667 : Int) = (9013033686290179205864224871365673178192313177825012328224000029357368935123909927324349183523844652727258064711162649242561668120194402534581 : Int) * 466654964827 * 106647502314283155378086643401691298196074130294731979220787087639247899290620653317611597968556508013617127476643576359795931868965103443921 := rfl
  have hBridge32 : ((-q11EdgeS001G030082E2LogY) * q11EdgeS001G030082E2LogP6) = N3.frac (9013033686290179205864224871365673178192313177825012328224000029357368935123909927324349183523844652727258064711162649242561668120194402534581) (49767586441359206972679598463174744392000941822172766906668493249548994908198219224929801109664001899056444259657883390196059283209598720513370821966667) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (466654964827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (466654964827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (217766856197688607139929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-83100849061 : Int) * (-83100849061 : Int) * (217766856197688607139929 : Int) = (6905751114659104581721 : Int) * 466654964827 * 466654964827 := rfl
  have hBridge37 : (q11EdgeS001G030082E2LogY * q11EdgeS001G030082E2LogY) = N3.frac (6905751114659104581721) (217766856197688607139929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G030082E2LogY ^ 2) = (q11EdgeS001G030082E2LogY * q11EdgeS001G030082E2LogY) := pow_two q11EdgeS001G030082E2LogY
  have hBridge39 : (q11EdgeS001G030082E2LogY ^ 2) = N3.frac (6905751114659104581721) (217766856197688607139929) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (217766856197688607139929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (217766856197688607139929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 217766856197688607139929 - (6905751114659104581721 : Int) * 1) * (217766856197688607139929 : Int) = (210861105083029502558208 : Int) * 1 * 217766856197688607139929 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G030082E2LogY ^ 2)) = N3.frac (210861105083029502558208) (217766856197688607139929) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (49767586441359206972679598463174744392000941822172766906668493249548994908198219224929801109664001899056444259657883390196059283209598720513370821966667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (217766856197688607139929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (48189373064254130527157841006797002175835807595458852791238261836485381233766976844210501404627099025002217807835689525890813842533303445593509156880384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (210861105083029502558208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (9013033686290179205864224871365673178192313177825012328224000029357368935123909927324349183523844652727258064711162649242561668120194402534581 : Int) * 217766856197688607139929 * (48189373064254130527157841006797002175835807595458852791238261836485381233766976844210501404627099025002217807835689525890813842533303445593509156880384 : Int) = (9013033686290179205864224871365673178192313177825012328224000029357368935123909927324349183523844652727258064711162649242561668120194402534581 : Int) * 49767586441359206972679598463174744392000941822172766906668493249548994908198219224929801109664001899056444259657883390196059283209598720513370821966667 * (210861105083029502558208 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G030082E2LogY) * q11EdgeS001G030082E2LogP6) / ((1 : Rat) - (q11EdgeS001G030082E2LogY ^ 2))) = N3.frac (9013033686290179205864224871365673178192313177825012328224000029357368935123909927324349183523844652727258064711162649242561668120194402534581) (48189373064254130527157841006797002175835807595458852791238261836485381233766976844210501404627099025002217807835689525890813842533303445593509156880384) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (48189373064254130527157841006797002175835807595458852791238261836485381233766976844210501404627099025002217807835689525890813842533303445593509156880384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (24094686532127065263578920503398501087917903797729426395619130918242690616883488422105250702313549512501108903917844762945406921266651722796754578440192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (9013033686290179205864224871365673178192313177825012328224000029357368935123909927324349183523844652727258064711162649242561668120194402534581 : Int) * (24094686532127065263578920503398501087917903797729426395619130918242690616883488422105250702313549512501108903917844762945406921266651722796754578440192 : Int) = (9013033686290179205864224871365673178192313177825012328224000029357368935123909927324349183523844652727258064711162649242561668120194402534581 : Int) * 1 * 48189373064254130527157841006797002175835807595458852791238261836485381233766976844210501404627099025002217807835689525890813842533303445593509156880384 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G030082E2LogY) * q11EdgeS001G030082E2LogP6) / ((1 : Rat) - (q11EdgeS001G030082E2LogY ^ 2)))) = N3.frac (9013033686290179205864224871365673178192313177825012328224000029357368935123909927324349183523844652727258064711162649242561668120194402534581) (24094686532127065263578920503398501087917903797729426395619130918242690616883488422105250702313549512501108903917844762945406921266651722796754578440192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS001G030082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS001G030082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS001G030082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS001G030082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((767108231533 : Int) * 274877906944 - (191777057883 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS001G030082E2LogUp - q11EdgeS001G030082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (767108231532 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (191777057883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (767108231532 : Int) = (1 : Int) * 1099511627776 * (191777057883 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G030082E2LogUp - q11EdgeS001G030082E2LogDown) / q11EdgeS001G030082E2LogDown) = N3.frac (1) (767108231532) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (791877561306962525280695848292154632928719858295978579131225043024445059713935667814088418608994327718209031381076497312353974335195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (24094686532127065263578920503398501087917903797729426395619130918242690616883488422105250702313549512501108903917844762945406921266651722796754578440192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (3092151438289640042159294797936140972949464320708609720771121801174478629166714347503507173463572187437642309336123411244660554895886971092250170899824640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-285070762037460182839733781721039926824668039678250411296860422218216836937282659493735277326894329222681656998766801054176277598584 : Int) * 24094686532127065263578920503398501087917903797729426395619130918242690616883488422105250702313549512501108903917844762945406921266651722796754578440192 - (9013033686290179205864224871365673178192313177825012328224000029357368935123909927324349183523844652727258064711162649242561668120194402534581 : Int) * 791877561306962525280695848292154632928719858295978579131225043024445059713935667814088418608994327718209031381076497312353974335195) * (3092151438289640042159294797936140972949464320708609720771121801174478629166714347503507173463572187437642309336123411244660554895886971092250170899824640 : Int) = (-1113154369861861343684052764399721750544620779683691493293212519783006929243202701168530102131022505683548106471577490887485859520445756804940077786722663 : Int) * 791877561306962525280695848292154632928719858295978579131225043024445059713935667814088418608994327718209031381076497312353974335195 * 24094686532127065263578920503398501087917903797729426395619130918242690616883488422105250702313549512501108903917844762945406921266651722796754578440192 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G030082E2LogY * q11EdgeS001G030082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G030082E2LogY) * q11EdgeS001G030082E2LogP6) / ((1 : Rat) - (q11EdgeS001G030082E2LogY ^ 2))))) = N3.frac (-1113154369861861343684052764399721750544620779683691493293212519783006929243202701168530102131022505683548106471577490887485859520445756804940077786722663) (3092151438289640042159294797936140972949464320708609720771121801174478629166714347503507173463572187437642309336123411244660554895886971092250170899824640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G030082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (3092151438289640042159294797936140972949464320708609720771121801174478629166714347503507173463572187437642309336123411244660554895886971092250170899824640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (294890540913547519889764289659132096571871215887890789105522327535102713505431589842177121492726534599079352315533009647813849916065880879616753664000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1113154369861861343684052764399721750544620779683691493293212519783006929243202701168530102131022505683548106471577490887485859520445756804940077786722663 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 3092151438289640042159294797936140972949464320708609720771121801174478629166714347503507173463572187437642309336123411244660554895886971092250170899824640) * (294890540913547519889764289659132096571871215887890789105522327535102713505431589842177121492726534599079352315533009647813849916065880879616753664000000000000000000000 : Int) = (-514963767289309384185834676416148319478934881430566700640913089165859678824688732573594175964513482546968416795188918220822024749291847405502656843356644931198289399479 : Int) * 3092151438289640042159294797936140972949464320708609720771121801174478629166714347503507173463572187437642309336123411244660554895886971092250170899824640 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G030082E2LogY * q11EdgeS001G030082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G030082E2LogY) * q11EdgeS001G030082E2LogP6) / ((1 : Rat) - (q11EdgeS001G030082E2LogY ^ 2))))) + ((q11EdgeS001G030082E2LogK : Rat) * L2.hi)) = N3.frac (-514963767289309384185834676416148319478934881430566700640913089165859678824688732573594175964513482546968416795188918220822024749291847405502656843356644931198289399479) (294890540913547519889764289659132096571871215887890789105522327535102713505431589842177121492726534599079352315533009647813849916065880879616753664000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (791877561306962525280695848292154632928719858295978579131225043024445059713935667814088418608994327718209031381076497312353974335195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (24094686532127065263578920503398501087917903797729426395619130918242690616883488422105250702313549512501108903917844762945406921266651722796754578440192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (9276454314868920126477884393808422918848392962125829162313365403523435887500143042510521520390716562312926928008370233733981664687660913276750512699473920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-285070762037460182839733781721039926824668039678250411296860422218216836937282659493735277326894329222681656998766801054176277598584 : Int) * 24094686532127065263578920503398501087917903797729426395619130918242690616883488422105250702313549512501108903917844762945406921266651722796754578440192 + (9013033686290179205864224871365673178192313177825012328224000029357368935123909927324349183523844652727258064711162649242561668120194402534581 : Int) * 791877561306962525280695848292154632928719858295978579131225043024445059713935667814088418608994327718209031381076497312353974335195) * (9276454314868920126477884393808422918848392962125829162313365403523435887500143042510521520390716562312926928008370233733981664687660913276750512699473920 : Int) = (-3339463102645548092608720304683712100682293991842993332954378066616540765124434023460179662353318645737283936814743762834862338644564785962270543408540619 : Int) * 791877561306962525280695848292154632928719858295978579131225043024445059713935667814088418608994327718209031381076497312353974335195 * 24094686532127065263578920503398501087917903797729426395619130918242690616883488422105250702313549512501108903917844762945406921266651722796754578440192 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G030082E2LogY * q11EdgeS001G030082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G030082E2LogY) * q11EdgeS001G030082E2LogP6) / ((1 : Rat) - (q11EdgeS001G030082E2LogY ^ 2))))) = N3.frac (-3339463102645548092608720304683712100682293991842993332954378066616540765124434023460179662353318645737283936814743762834862338644564785962270543408540619) (9276454314868920126477884393808422918848392962125829162313365403523435887500143042510521520390716562312926928008370233733981664687660913276750512699473920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (9276454314868920126477884393808422918848392962125829162313365403523435887500143042510521520390716562312926928008370233733981664687660913276750512699473920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (767108231532 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (9276454314868920126477884393808422918848392962125829162313365403523435887500143042510521520390716562312926928008370233733981664687660913276750512699473920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-3339463102645548092608720304683712100682293991842993332954378066616540765124434023460179662353318645737283936814743762834862338644564785962270543408540619 : Int) * 767108231532 + (1 : Int) * 9276454314868920126477884393808422918848392962125829162313365403523435887500143042510521520390716562312926928008370233733981664687660913276750512699473920) * (9276454314868920126477884393808422918848392962125829162313365403523435887500143042510521520390716562312926928008370233733981664687660913276750512699473920 : Int) = (-3339463102633455334463832699125745302856381879481024492099171018489660197472145367602330343922351785058251088996079890502511898576188635858998415882202059 : Int) * 9276454314868920126477884393808422918848392962125829162313365403523435887500143042510521520390716562312926928008370233733981664687660913276750512699473920 * 767108231532 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G030082E2LogY * q11EdgeS001G030082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G030082E2LogY) * q11EdgeS001G030082E2LogP6) / ((1 : Rat) - (q11EdgeS001G030082E2LogY ^ 2))))) + ((q11EdgeS001G030082E2LogUp - q11EdgeS001G030082E2LogDown) / q11EdgeS001G030082E2LogDown)) = N3.frac (-3339463102633455334463832699125745302856381879481024492099171018489660197472145367602330343922351785058251088996079890502511898576188635858998415882202059) (9276454314868920126477884393808422918848392962125829162313365403523435887500143042510521520390716562312926928008370233733981664687660913276750512699473920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G030082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (9276454314868920126477884393808422918848392962125829162313365403523435887500143042510521520390716562312926928008370233733981664687660913276750512699473920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (884671622740642559669292868977396289715613647663672367316566982605308140516294769526531364478179603797238056946599028943441549748197642638850260992000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-3339463102633455334463832699125745302856381879481024492099171018489660197472145367602330343922351785058251088996079890502511898576188635858998415882202059 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 9276454314868920126477884393808422918848392962125829162313365403523435887500143042510521520390716562312926928008370233733981664687660913276750512699473920) * (884671622740642559669292868977396289715613647663672367316566982605308140516294769526531364478179603797238056946599028943441549748197642638850260992000000000000000000000 : Int) = (-1544891301204921494327020163252736703715121501786276858055040280797176562205907335920559479278493372552650867922165530975811837088035399487388690591625677836869413770203 : Int) * 9276454314868920126477884393808422918848392962125829162313365403523435887500143042510521520390716562312926928008370233733981664687660913276750512699473920 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G030082E2LogY * q11EdgeS001G030082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G030082E2LogY) * q11EdgeS001G030082E2LogP6) / ((1 : Rat) - (q11EdgeS001G030082E2LogY ^ 2))))) + ((q11EdgeS001G030082E2LogUp - q11EdgeS001G030082E2LogDown) / q11EdgeS001G030082E2LogDown)) + ((q11EdgeS001G030082E2LogK : Rat) * L2.lo)) = N3.frac (-1544891301204921494327020163252736703715121501786276858055040280797176562205907335920559479278493372552650867922165530975811837088035399487388690591625677836869413770203) (884671622740642559669292868977396289715613647663672367316566982605308140516294769526531364478179603797238056946599028943441549748197642638850260992000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (294890540913547519889764289659132096571871215887890789105522327535102713505431589842177121492726534599079352315533009647813849916065880879616753664000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1920063791344 : Int) * 294890540913547519889764289659132096571871215887890789105522327535102713505431589842177121492726534599079352315533009647813849916065880879616753664000000000000000000000 ≤ (-514963767289309384185834676416148319478934881430566700640913089165859678824688732573594175964513482546968416795188918220822024749291847405502656843356644931198289399479 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19176243409833393868710033776012337778769245533077562793676828763144040877276362925424734983083894330451208151820602108413974487593124469332964408109296152119183671296 rfl
  have hInt115 : (-514963767289309384185834676416148319478934881430566700640913089165859678824688732573594175964513482546968416795188918220822024749291847405502656843356644931198289399479 : Int) * 1099511627776 < ((-1920063791344 : Int)+1) * 294890540913547519889764289659132096571871215887890789105522327535102713505431589842177121492726534599079352315533009647813849916065880879616753664000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 275714297503714126021054255883119758793101970354813226311845498771958672628155226916752386509642640268628144163712407539399875428472756410283789255890703847880816328703 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G030082E2LogY * q11EdgeS001G030082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G030082E2LogY) * q11EdgeS001G030082E2LogP6) / ((1 : Rat) - (q11EdgeS001G030082E2LogY ^ 2))))) + ((q11EdgeS001G030082E2LogK : Rat) * L2.hi))) = N3.frac (-1920063791344) 1099511627776 := root129_rdn_cert (-1920063791344 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (884671622740642559669292868977396289715613647663672367316566982605308140516294769526531364478179603797238056946599028943441549748197642638850260992000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1920063790519 : Int)-1) * 884671622740642559669292868977396289715613647663672367316566982605308140516294769526531364478179603797238056946599028943441549748197642638850260992000000000000000000000 < (-1544891301204921494327020163252736703715121501786276858055040280797176562205907335920559479278493372552650867922165530975811837088035399487388690591625677836869413770203 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71641609265454299155444242991364146307547834533124874075136536436828801727608901518021812083533074767142901561350023832787358990032358979249883344344277577230264041471 rfl
  have hInt119 : (-1544891301204921494327020163252736703715121501786276858055040280797176562205907335920559479278493372552650867922165530975811837088035399487388690591625677836869413770203 : Int) * 1099511627776 ≤ (-1920063790519 : Int) * 884671622740642559669292868977396289715613647663672367316566982605308140516294769526531364478179603797238056946599028943441549748197642638850260992000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 813030013475188260513848625986032143408065813130547493241430446168479338788685868008509552394646529030095155385249005110654190758165283659600377647655722422769735958528 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G030082E2LogY * q11EdgeS001G030082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G030082E2LogY) * q11EdgeS001G030082E2LogP6) / ((1 : Rat) - (q11EdgeS001G030082E2LogY ^ 2))))) + ((q11EdgeS001G030082E2LogUp - q11EdgeS001G030082E2LogDown) / q11EdgeS001G030082E2LogDown)) + ((q11EdgeS001G030082E2LogK : Rat) * L2.lo))) = N3.frac (-1920063790519) 1099511627776 := root129_rup_cert (-1920063790519 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G030082E2LogPositive.lo = N3.frac (-120003986959) (68719476736) := rfl
  have hBridge122 : q11EdgeS001G030082E2LogPositive.hi = N3.frac (-1920063790519) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1920063791344 : Int) * 68719476736 = (-120003986959 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G030082E2LogY * q11EdgeS001G030082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G030082E2LogY) * q11EdgeS001G030082E2LogP6) / ((1 : Rat) - (q11EdgeS001G030082E2LogY ^ 2))))) + ((q11EdgeS001G030082E2LogK : Rat) * L2.hi))) = q11EdgeS001G030082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1920063790519 : Int) * 1099511627776 = (-1920063790519 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G030082E2LogY * q11EdgeS001G030082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G030082E2LogY) * q11EdgeS001G030082E2LogP6) / ((1 : Rat) - (q11EdgeS001G030082E2LogY ^ 2))))) + ((q11EdgeS001G030082E2LogUp - q11EdgeS001G030082E2LogDown) / q11EdgeS001G030082E2LogDown)) + ((q11EdgeS001G030082E2LogK : Rat) * L2.lo))) = q11EdgeS001G030082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G030082E2LogValue : QI := ⟨((-120003986959 : Rat) / 68719476736), ((-1920063790519 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G030082E2LogValue_exact : logI q11EdgeS001G030082E2LogArgument = q11EdgeS001G030082E2LogValue := by
  refine q11LogI082_exact q11EdgeS001G030082E2LogArgument q11EdgeS001G030082E2LogK q11EdgeS001G030082E2LogPositive q11EdgeS001G030082E2LogValue q11EdgeS001G030082E2LogK_exact q11EdgeS001G030082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082E2LogArgument = N3.frac (7017746824608515114944731661195308352721) (40234709613440722488007594507218025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40234709613440722488007594507218025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40234709613440722488007594507218024999999 rfl
  have hInt7 : (0 : Int) * 40234709613440722488007594507218025000000 < (7017746824608515114944731661195308352721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7017746824608515114944731661195308352720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G030082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G030082E2LogPositive.lo = N3.frac (-120003986959) (68719476736) := rfl
  have hBridge10 : q11EdgeS001G030082E2LogPositive.hi = N3.frac (-1920063790519) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G030082E2LogValue.lo = N3.frac (-120003986959) (68719476736) := rfl
  have hBridge12 : q11EdgeS001G030082E2LogValue.hi = N3.frac (-1920063790519) (1099511627776) := rfl
  have hInt13 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-120003986959 : Int) * 68719476736 = (-120003986959 : Int) * 68719476736 := rfl
  have hBridge16 : q11EdgeS001G030082E2LogPositive.lo = q11EdgeS001G030082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-1920063790519 : Int) * 1099511627776 = (-1920063790519 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G030082E2LogPositive.hi = q11EdgeS001G030082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G030082E2AtanMagnitude : Rat := ((80020163867657279561 : Rat) / 24789517930000000000)
def q11EdgeS001G030082E2AtanReduced : Rat := ((24789517930000000000 : Rat) / 80020163867657279561)
def q11EdgeS001G030082E2AtanRatio : Rat := ((19137907852342720439 : Rat) / 344870173400629118244)
def q11EdgeS001G030082E2AtanDown : Rat := ((15253821465 : Rat) / 274877906944)
def q11EdgeS001G030082E2AtanUp : Rat := ((61015285861 : Rat) / 1099511627776)
def q11EdgeS001G030082E2AtanIndex : Nat := 1
theorem q11EdgeS001G030082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G030082E2AtanArgument = q11EdgeS001G030082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS001G030082E2AtanArgument = N3.frac (80020163867657279561) (24789517930000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (24789517930000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24789517929999999999 rfl
  have hInt5 : (0 : Int) * 24789517930000000000 ≤ (80020163867657279561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 80020163867657279561 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G030082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G030082E2AtanMagnitude = N3.frac (80020163867657279561) (24789517930000000000) := rfl
  have hInt8 : (24789517930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24789517930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (80020163867657279561 : Int) * 24789517930000000000 = (80020163867657279561 : Int) * 24789517930000000000 := rfl
  have hBridge11 : q11EdgeS001G030082E2AtanArgument = q11EdgeS001G030082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G030082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS001G030082E2AtanMagnitude = q11EdgeS001G030082E2AtanReduced := by
  have hBridge1 : q11EdgeS001G030082E2AtanMagnitude = N3.frac (80020163867657279561) (24789517930000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (24789517930000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24789517929999999999 rfl
  have hInt5 : (1 : Int) * 24789517930000000000 < (80020163867657279561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55230645937657279560 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G030082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (24789517930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (80020163867657279561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (80020163867657279561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 24789517930000000000 * (80020163867657279561 : Int) = (24789517930000000000 : Int) * 1 * (80020163867657279561 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G030082E2AtanMagnitude) = N3.frac (24789517930000000000) (80020163867657279561) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G030082E2AtanReduced = N3.frac (24789517930000000000) (80020163867657279561) := rfl
  have hInt14 : (80020163867657279561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (80020163867657279561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (24789517930000000000 : Int) * 80020163867657279561 = (24789517930000000000 : Int) * 80020163867657279561 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G030082E2AtanMagnitude) = q11EdgeS001G030082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G030082E2AtanIndex_exact : atIdx q11EdgeS001G030082E2AtanReduced = q11EdgeS001G030082E2AtanIndex := by
  have hBridge1 : q11EdgeS001G030082E2AtanReduced = N3.frac (24789517930000000000) (80020163867657279561) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (80020163867657279561 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80020163867657279560 rfl
  have hInt12 : (1 : Int) * 80020163867657279561 ≤ (24789517930000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 118295979572342720439 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS001G030082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (80020163867657279561 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80020163867657279560 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (24789517930000000000 : Int) * 8 < (3 : Int) * 80020163867657279561 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41744348162971838682 rfl
  have hBridge25 : q11EdgeS001G030082E2AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS001G030082E2AtanIndex]
theorem q11EdgeS001G030082E2AtanRatio_exact : (q11EdgeS001G030082E2AtanReduced - (q11EdgeS001G030082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS001G030082E2AtanReduced * ((q11EdgeS001G030082E2AtanIndex : Rat) / 4)) = q11EdgeS001G030082E2AtanRatio := by
  have hBridge1 : q11EdgeS001G030082E2AtanReduced = N3.frac (24789517930000000000) (80020163867657279561) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS001G030082E2AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS001G030082E2AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS001G030082E2AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G030082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (80020163867657279561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (320080655470629118244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((24789517930000000000 : Int) * 4 - (1 : Int) * 80020163867657279561) * (320080655470629118244 : Int) = (19137907852342720439 : Int) * 80020163867657279561 * 4 := rfl
  have hBridge16 : (q11EdgeS001G030082E2AtanReduced - ((q11EdgeS001G030082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (19137907852342720439) (320080655470629118244) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (80020163867657279561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (80020163867657279561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (24789517930000000000 : Int) * (1 : Int) * (80020163867657279561 : Int) = (6197379482500000000 : Int) * 80020163867657279561 * 4 := rfl
  have hBridge22 : (q11EdgeS001G030082E2AtanReduced * ((q11EdgeS001G030082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (6197379482500000000) (80020163867657279561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (80020163867657279561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (80020163867657279561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 80020163867657279561 + (6197379482500000000 : Int) * 1) * (80020163867657279561 : Int) = (86217543350157279561 : Int) * 1 * 80020163867657279561 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G030082E2AtanReduced * ((q11EdgeS001G030082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (86217543350157279561) (80020163867657279561) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (320080655470629118244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (80020163867657279561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (344870173400629118244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (86217543350157279561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (19137907852342720439 : Int) * 80020163867657279561 * (344870173400629118244 : Int) = (19137907852342720439 : Int) * 320080655470629118244 * (86217543350157279561 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G030082E2AtanReduced - ((q11EdgeS001G030082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G030082E2AtanReduced * ((q11EdgeS001G030082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (19137907852342720439) (344870173400629118244) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G030082E2AtanRatio = N3.frac (19137907852342720439) (344870173400629118244) := rfl
  have hInt35 : (344870173400629118244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (344870173400629118244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (19137907852342720439 : Int) * 344870173400629118244 = (19137907852342720439 : Int) * 344870173400629118244 := rfl
  have hBridge38 : ((q11EdgeS001G030082E2AtanReduced - ((q11EdgeS001G030082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G030082E2AtanReduced * ((q11EdgeS001G030082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G030082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G030082E2AtanDown_exact : rdn q11EdgeS001G030082E2AtanRatio = q11EdgeS001G030082E2AtanDown := by
  have hBridge1 : q11EdgeS001G030082E2AtanRatio = N3.frac (19137907852342720439) (344870173400629118244) := rfl
  have hInt2 : 0 < (344870173400629118244 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (61015285860 : Int) * 344870173400629118244 ≤ (19137907852342720439 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 329282851411594083824 rfl
  have hInt4 : (19137907852342720439 : Int) * 1099511627776 < ((61015285860 : Int)+1) * 344870173400629118244 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15587321989035034419 rfl
  have hBridge5 : (rdn q11EdgeS001G030082E2AtanRatio) = N3.frac (61015285860) 1099511627776 := root129_rdn_cert (61015285860 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G030082E2AtanDown = N3.frac (15253821465) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (61015285860 : Int) * 274877906944 = (15253821465 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G030082E2AtanRatio) = q11EdgeS001G030082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G030082E2AtanUp_exact : rup q11EdgeS001G030082E2AtanRatio = q11EdgeS001G030082E2AtanUp := by
  have hBridge1 : q11EdgeS001G030082E2AtanRatio = N3.frac (19137907852342720439) (344870173400629118244) := rfl
  have hInt2 : 0 < (344870173400629118244 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((61015285861 : Int)-1) * 344870173400629118244 < (19137907852342720439 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 329282851411594083823 rfl
  have hInt4 : (19137907852342720439 : Int) * 1099511627776 ≤ (61015285861 : Int) * 344870173400629118244 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15587321989035034420 rfl
  have hBridge5 : (rup q11EdgeS001G030082E2AtanRatio) = N3.frac (61015285861) 1099511627776 := root129_rup_cert (61015285861 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G030082E2AtanUp = N3.frac (61015285861) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (61015285861 : Int) * 1099511627776 = (61015285861 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G030082E2AtanRatio) = q11EdgeS001G030082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G030082E2AtanH0 : Rat := ((189427867682096741294476028034026439507656290941104602780827041834871240125722063704878186223910645472887259325764777 : Rat) / (77 * 2 ^ 380))
def q11EdgeS001G030082E2AtanH1 : Rat := ((2505001485279288183959216879562349112552690485496406982930183205491332904366173022410012814037 : Rat) / (231 * 2 ^ 304))
def q11EdgeS001G030082E2AtanH2 : Rat := ((33141768896494243367561188245910345390046462128959360179890864247744237 : Rat) / (385 * 2 ^ 228))
def q11EdgeS001G030082E2AtanH3 : Rat := ((62648864514519184788164569541509112142723701031 : Rat) / (77 * 2 ^ 152))
def q11EdgeS001G030082E2AtanH4 : Rat := ((829042389361482704894471 : Rat) / (99 * 2 ^ 76))
def q11EdgeS001G030082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G030082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G030082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G030082E2AtanP1 : Rat := ((232679069286094746225 : Rat) / (1 * 2 ^ 76))
def q11EdgeS001G030082E2AtanP2 : Rat := ((54139549283843279476698732867547151750625 : Rat) / (1 * 2 ^ 152))
def q11EdgeS001G030082E2AtanP3 : Rat := ((12597139938933311623642091891658446363457114086441623860140625 : Rat) / (1 * 2 ^ 228))
def q11EdgeS001G030082E2AtanP4 : Rat := ((2931090796657695355665858116728263155807790333791059730857095925621962002187890625 : Rat) / (1 * 2 ^ 304))
def q11EdgeS001G030082E2AtanP5 : Rat := ((682003478559350544674172172659010390882587472659550429123180927890789025203751048001365588127431640625 : Rat) / (1 * 2 ^ 380))
def q11EdgeS001G030082E2AtanP6 : Rat := ((158687934641068758102433912159378605260723002688679064568830430462771220889501639837414340770156728890533006310644775390625 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS001G030082E2AtanH6_exact : hsum (-q11EdgeS001G030082E2AtanDown ^ 2) 6 0 = q11EdgeS001G030082E2AtanH6 := by
  have hBridge1 : q11EdgeS001G030082E2AtanDown = N3.frac (15253821465) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15253821465 : Int) * (15253821465 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (232679069286094746225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G030082E2AtanDown * q11EdgeS001G030082E2AtanDown) = N3.frac (232679069286094746225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082E2AtanDown ^ 2) = (q11EdgeS001G030082E2AtanDown * q11EdgeS001G030082E2AtanDown) := pow_two q11EdgeS001G030082E2AtanDown
  have hBridge8 : (q11EdgeS001G030082E2AtanDown ^ 2) = N3.frac (232679069286094746225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082E2AtanDown ^ 2)) = N3.frac (-232679069286094746225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (232679069286094746225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G030082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G030082E2AtanH5_exact : hsum (-q11EdgeS001G030082E2AtanDown ^ 2) 5 1 = q11EdgeS001G030082E2AtanH5 := by
  have hBridge1 : q11EdgeS001G030082E2AtanDown = N3.frac (15253821465) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15253821465 : Int) * (15253821465 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (232679069286094746225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G030082E2AtanDown * q11EdgeS001G030082E2AtanDown) = N3.frac (232679069286094746225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082E2AtanDown ^ 2) = (q11EdgeS001G030082E2AtanDown * q11EdgeS001G030082E2AtanDown) := pow_two q11EdgeS001G030082E2AtanDown
  have hBridge8 : (q11EdgeS001G030082E2AtanDown ^ 2) = N3.frac (232679069286094746225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082E2AtanDown ^ 2)) = N3.frac (-232679069286094746225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (232679069286094746225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G030082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-232679069286094746225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G030082E2AtanDown ^ 2)) * q11EdgeS001G030082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G030082E2AtanDown ^ 2)) * q11EdgeS001G030082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G030082E2AtanDown ^ 2)) * q11EdgeS001G030082E2AtanH6)) = q11EdgeS001G030082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G030082E2AtanDown ^ 2) 5 0 q11EdgeS001G030082E2AtanH6 q11EdgeS001G030082E2AtanH5 q11EdgeS001G030082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_937ca170a0466373 : q11EdgeS001G030082E2AtanH4 = N3.frac (829042389361482704894471) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G030082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082E2AtanH4_exact : hsum (-q11EdgeS001G030082E2AtanDown ^ 2) 4 2 = q11EdgeS001G030082E2AtanH4 := by
  have hBridge1 : q11EdgeS001G030082E2AtanDown = N3.frac (15253821465) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15253821465 : Int) * (15253821465 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (232679069286094746225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G030082E2AtanDown * q11EdgeS001G030082E2AtanDown) = N3.frac (232679069286094746225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082E2AtanDown ^ 2) = (q11EdgeS001G030082E2AtanDown * q11EdgeS001G030082E2AtanDown) := pow_two q11EdgeS001G030082E2AtanDown
  have hBridge8 : (q11EdgeS001G030082E2AtanDown ^ 2) = N3.frac (232679069286094746225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082E2AtanDown ^ 2)) = N3.frac (-232679069286094746225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (232679069286094746225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082E2AtanH4 = N3.frac (829042389361482704894471) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_937ca170a0466373
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G030082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-232679069286094746225 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-232679069286094746225 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G030082E2AtanDown ^ 2)) * q11EdgeS001G030082E2AtanH5) = N3.frac (-232679069286094746225) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-232679069286094746225 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (829042389361482704894471 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G030082E2AtanDown ^ 2)) * q11EdgeS001G030082E2AtanH5)) = N3.frac (829042389361482704894471) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (829042389361482704894471 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (829042389361482704894471 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G030082E2AtanDown ^ 2)) * q11EdgeS001G030082E2AtanH5)) = q11EdgeS001G030082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G030082E2AtanDown ^ 2) 4 1 q11EdgeS001G030082E2AtanH5 q11EdgeS001G030082E2AtanH4 q11EdgeS001G030082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e97c0b113679d611 : q11EdgeS001G030082E2AtanH3 = N3.frac (62648864514519184788164569541509112142723701031) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G030082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082E2AtanH3_exact : hsum (-q11EdgeS001G030082E2AtanDown ^ 2) 3 3 = q11EdgeS001G030082E2AtanH3 := by
  have hBridge1 : q11EdgeS001G030082E2AtanDown = N3.frac (15253821465) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15253821465 : Int) * (15253821465 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (232679069286094746225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G030082E2AtanDown * q11EdgeS001G030082E2AtanDown) = N3.frac (232679069286094746225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082E2AtanDown ^ 2) = (q11EdgeS001G030082E2AtanDown * q11EdgeS001G030082E2AtanDown) := pow_two q11EdgeS001G030082E2AtanDown
  have hBridge8 : (q11EdgeS001G030082E2AtanDown ^ 2) = N3.frac (232679069286094746225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082E2AtanDown ^ 2)) = N3.frac (-232679069286094746225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (232679069286094746225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082E2AtanH3 = N3.frac (62648864514519184788164569541509112142723701031) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_e97c0b113679d611
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G030082E2AtanH4 = N3.frac (829042389361482704894471) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_937ca170a0466373
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-232679069286094746225 : Int) * (829042389361482704894471 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-21433423506149996914287587752667694016735775 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G030082E2AtanDown ^ 2)) * q11EdgeS001G030082E2AtanH4) = N3.frac (-21433423506149996914287587752667694016735775) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-21433423506149996914287587752667694016735775 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62648864514519184788164569541509112142723701031 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G030082E2AtanDown ^ 2)) * q11EdgeS001G030082E2AtanH4)) = N3.frac (62648864514519184788164569541509112142723701031) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62648864514519184788164569541509112142723701031 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62648864514519184788164569541509112142723701031 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G030082E2AtanDown ^ 2)) * q11EdgeS001G030082E2AtanH4)) = q11EdgeS001G030082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G030082E2AtanDown ^ 2) 3 2 q11EdgeS001G030082E2AtanH4 q11EdgeS001G030082E2AtanH3 q11EdgeS001G030082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d3b52a1c6323d710 : q11EdgeS001G030082E2AtanH2 = N3.frac (33141768896494243367561188245910345390046462128959360179890864247744237) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G030082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082E2AtanH2_exact : hsum (-q11EdgeS001G030082E2AtanDown ^ 2) 2 4 = q11EdgeS001G030082E2AtanH2 := by
  have hBridge1 : q11EdgeS001G030082E2AtanDown = N3.frac (15253821465) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15253821465 : Int) * (15253821465 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (232679069286094746225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G030082E2AtanDown * q11EdgeS001G030082E2AtanDown) = N3.frac (232679069286094746225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082E2AtanDown ^ 2) = (q11EdgeS001G030082E2AtanDown * q11EdgeS001G030082E2AtanDown) := pow_two q11EdgeS001G030082E2AtanDown
  have hBridge8 : (q11EdgeS001G030082E2AtanDown ^ 2) = N3.frac (232679069286094746225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082E2AtanDown ^ 2)) = N3.frac (-232679069286094746225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (232679069286094746225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082E2AtanH2 = N3.frac (33141768896494243367561188245910345390046462128959360179890864247744237) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_d3b52a1c6323d710
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G030082E2AtanH3 = N3.frac (62648864514519184788164569541509112142723701031) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_e97c0b113679d611
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-232679069286094746225 : Int) * (62648864514519184788164569541509112142723701031 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-14577079487068971893714868259567919974899959922125023365756715857975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G030082E2AtanDown ^ 2)) * q11EdgeS001G030082E2AtanH3) = N3.frac (-14577079487068971893714868259567919974899959922125023365756715857975) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-14577079487068971893714868259567919974899959922125023365756715857975 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33141768896494243367561188245910345390046462128959360179890864247744237 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G030082E2AtanDown ^ 2)) * q11EdgeS001G030082E2AtanH3)) = N3.frac (33141768896494243367561188245910345390046462128959360179890864247744237) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33141768896494243367561188245910345390046462128959360179890864247744237 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33141768896494243367561188245910345390046462128959360179890864247744237 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G030082E2AtanDown ^ 2)) * q11EdgeS001G030082E2AtanH3)) = q11EdgeS001G030082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G030082E2AtanDown ^ 2) 2 3 q11EdgeS001G030082E2AtanH3 q11EdgeS001G030082E2AtanH2 q11EdgeS001G030082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e0c4bff83bdc5b59 : q11EdgeS001G030082E2AtanH1 = N3.frac (2505001485279288183959216879562349112552690485496406982930183205491332904366173022410012814037) (((231 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G030082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082E2AtanH1_exact : hsum (-q11EdgeS001G030082E2AtanDown ^ 2) 1 5 = q11EdgeS001G030082E2AtanH1 := by
  have hBridge1 : q11EdgeS001G030082E2AtanDown = N3.frac (15253821465) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15253821465 : Int) * (15253821465 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (232679069286094746225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G030082E2AtanDown * q11EdgeS001G030082E2AtanDown) = N3.frac (232679069286094746225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082E2AtanDown ^ 2) = (q11EdgeS001G030082E2AtanDown * q11EdgeS001G030082E2AtanDown) := pow_two q11EdgeS001G030082E2AtanDown
  have hBridge8 : (q11EdgeS001G030082E2AtanDown ^ 2) = N3.frac (232679069286094746225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082E2AtanDown ^ 2)) = N3.frac (-232679069286094746225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (232679069286094746225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082E2AtanH1 = N3.frac (2505001485279288183959216879562349112552690485496406982930183205491332904366173022410012814037) (((231 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_e0c4bff83bdc5b59
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G030082E2AtanH2 = N3.frac (33141768896494243367561188245910345390046462128959360179890864247744237) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_d3b52a1c6323d710
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-232679069286094746225 : Int) * (33141768896494243367561188245910345390046462128959360179890864247744237 : Int) * (((77 * 2 ^ 304 : Nat) : Int) : Int) = (-1542279188266224774502736186001593954239525166675492617847276037754952314085933202644251065 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G030082E2AtanDown ^ 2)) * q11EdgeS001G030082E2AtanH2) = N3.frac (-1542279188266224774502736186001593954239525166675492617847276037754952314085933202644251065) (((77 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 304 : Nat) : Int) + (-1542279188266224774502736186001593954239525166675492617847276037754952314085933202644251065 : Int) * 3) * (((231 * 2 ^ 304 : Nat) : Int) : Int) = (2505001485279288183959216879562349112552690485496406982930183205491332904366173022410012814037 : Int) * 3 * ((77 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G030082E2AtanDown ^ 2)) * q11EdgeS001G030082E2AtanH2)) = N3.frac (2505001485279288183959216879562349112552690485496406982930183205491332904366173022410012814037) (((231 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (2505001485279288183959216879562349112552690485496406982930183205491332904366173022410012814037 : Int) * ((231 * 2 ^ 304 : Nat) : Int) = (2505001485279288183959216879562349112552690485496406982930183205491332904366173022410012814037 : Int) * ((231 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G030082E2AtanDown ^ 2)) * q11EdgeS001G030082E2AtanH2)) = q11EdgeS001G030082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G030082E2AtanDown ^ 2) 1 4 q11EdgeS001G030082E2AtanH2 q11EdgeS001G030082E2AtanH1 q11EdgeS001G030082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_354912db67f5b362 : q11EdgeS001G030082E2AtanH0 = N3.frac (189427867682096741294476028034026439507656290941104602780827041834871240125722063704878186223910645472887259325764777) (((77 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G030082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082E2AtanH0_exact : hsum (-q11EdgeS001G030082E2AtanDown ^ 2) 0 6 = q11EdgeS001G030082E2AtanH0 := by
  have hBridge1 : q11EdgeS001G030082E2AtanDown = N3.frac (15253821465) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15253821465 : Int) * (15253821465 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (232679069286094746225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G030082E2AtanDown * q11EdgeS001G030082E2AtanDown) = N3.frac (232679069286094746225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082E2AtanDown ^ 2) = (q11EdgeS001G030082E2AtanDown * q11EdgeS001G030082E2AtanDown) := pow_two q11EdgeS001G030082E2AtanDown
  have hBridge8 : (q11EdgeS001G030082E2AtanDown ^ 2) = N3.frac (232679069286094746225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082E2AtanDown ^ 2)) = N3.frac (-232679069286094746225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (232679069286094746225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082E2AtanH0 = N3.frac (189427867682096741294476028034026439507656290941104602780827041834871240125722063704878186223910645472887259325764777) (((77 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_354912db67f5b362
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G030082E2AtanH1 = N3.frac (2505001485279288183959216879562349112552690485496406982930183205491332904366173022410012814037) (((231 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_e0c4bff83bdc5b59
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-232679069286094746225 : Int) * (2505001485279288183959216879562349112552690485496406982930183205491332904366173022410012814037 : Int) * (((77 * 2 ^ 380 : Nat) : Int) : Int) = (-194287138051689914616852447914701929289954298010359308674120173061295899608262362552970127723011048494637877586775 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((231 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G030082E2AtanDown ^ 2)) * q11EdgeS001G030082E2AtanH1) = N3.frac (-194287138051689914616852447914701929289954298010359308674120173061295899608262362552970127723011048494637877586775) (((77 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 380 : Nat) : Int) + (-194287138051689914616852447914701929289954298010359308674120173061295899608262362552970127723011048494637877586775 : Int) * 1) * (((77 * 2 ^ 380 : Nat) : Int) : Int) = (189427867682096741294476028034026439507656290941104602780827041834871240125722063704878186223910645472887259325764777 : Int) * 1 * ((77 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G030082E2AtanDown ^ 2)) * q11EdgeS001G030082E2AtanH1)) = N3.frac (189427867682096741294476028034026439507656290941104602780827041834871240125722063704878186223910645472887259325764777) (((77 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (189427867682096741294476028034026439507656290941104602780827041834871240125722063704878186223910645472887259325764777 : Int) * ((77 * 2 ^ 380 : Nat) : Int) = (189427867682096741294476028034026439507656290941104602780827041834871240125722063704878186223910645472887259325764777 : Int) * ((77 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G030082E2AtanDown ^ 2)) * q11EdgeS001G030082E2AtanH1)) = q11EdgeS001G030082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G030082E2AtanDown ^ 2) 0 5 q11EdgeS001G030082E2AtanH1 q11EdgeS001G030082E2AtanH0 q11EdgeS001G030082E2AtanH1_exact hBridge33
theorem q11EdgeS001G030082E2AtanP0_exact : (q11EdgeS001G030082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G030082E2AtanP0 := by
  have hBridge1 : q11EdgeS001G030082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G030082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_638d5b692ef4fdbc : q11EdgeS001G030082E2AtanP1 = N3.frac (232679069286094746225) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G030082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082E2AtanP1_exact : (q11EdgeS001G030082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G030082E2AtanP1 := by
  have hBridge1 : q11EdgeS001G030082E2AtanP1 = N3.frac (232679069286094746225) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_638d5b692ef4fdbc
  have hBridge2 : q11EdgeS001G030082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G030082E2AtanDown = N3.frac (15253821465) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15253821465 : Int) * (15253821465 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (232679069286094746225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G030082E2AtanDown * q11EdgeS001G030082E2AtanDown) = N3.frac (232679069286094746225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082E2AtanDown ^ 2) = (q11EdgeS001G030082E2AtanDown * q11EdgeS001G030082E2AtanDown) := pow_two q11EdgeS001G030082E2AtanDown
  have hBridge10 : (q11EdgeS001G030082E2AtanDown ^ 2) = N3.frac (232679069286094746225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (232679069286094746225 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (232679069286094746225 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082E2AtanP0 * (q11EdgeS001G030082E2AtanDown ^ 2)) = N3.frac (232679069286094746225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (232679069286094746225 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (232679069286094746225 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G030082E2AtanP0 * (q11EdgeS001G030082E2AtanDown ^ 2)) = q11EdgeS001G030082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082E2AtanDown ^ 2) 0 q11EdgeS001G030082E2AtanP0 q11EdgeS001G030082E2AtanP1 q11EdgeS001G030082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_114c7813b5c946e0 : q11EdgeS001G030082E2AtanP2 = N3.frac (54139549283843279476698732867547151750625) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G030082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082E2AtanP2_exact : (q11EdgeS001G030082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G030082E2AtanP2 := by
  have hBridge1 : q11EdgeS001G030082E2AtanP2 = N3.frac (54139549283843279476698732867547151750625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_114c7813b5c946e0
  have hBridge2 : q11EdgeS001G030082E2AtanP1 = N3.frac (232679069286094746225) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_638d5b692ef4fdbc
  have hBridge3 : q11EdgeS001G030082E2AtanDown = N3.frac (15253821465) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15253821465 : Int) * (15253821465 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (232679069286094746225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G030082E2AtanDown * q11EdgeS001G030082E2AtanDown) = N3.frac (232679069286094746225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082E2AtanDown ^ 2) = (q11EdgeS001G030082E2AtanDown * q11EdgeS001G030082E2AtanDown) := pow_two q11EdgeS001G030082E2AtanDown
  have hBridge10 : (q11EdgeS001G030082E2AtanDown ^ 2) = N3.frac (232679069286094746225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (232679069286094746225 : Int) * (232679069286094746225 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (54139549283843279476698732867547151750625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082E2AtanP1 * (q11EdgeS001G030082E2AtanDown ^ 2)) = N3.frac (54139549283843279476698732867547151750625) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (54139549283843279476698732867547151750625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (54139549283843279476698732867547151750625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G030082E2AtanP1 * (q11EdgeS001G030082E2AtanDown ^ 2)) = q11EdgeS001G030082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082E2AtanDown ^ 2) 1 q11EdgeS001G030082E2AtanP1 q11EdgeS001G030082E2AtanP2 q11EdgeS001G030082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_78feba3bbd865a80 : q11EdgeS001G030082E2AtanP3 = N3.frac (12597139938933311623642091891658446363457114086441623860140625) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G030082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082E2AtanP3_exact : (q11EdgeS001G030082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G030082E2AtanP3 := by
  have hBridge1 : q11EdgeS001G030082E2AtanP3 = N3.frac (12597139938933311623642091891658446363457114086441623860140625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_78feba3bbd865a80
  have hBridge2 : q11EdgeS001G030082E2AtanP2 = N3.frac (54139549283843279476698732867547151750625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_114c7813b5c946e0
  have hBridge3 : q11EdgeS001G030082E2AtanDown = N3.frac (15253821465) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15253821465 : Int) * (15253821465 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (232679069286094746225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G030082E2AtanDown * q11EdgeS001G030082E2AtanDown) = N3.frac (232679069286094746225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082E2AtanDown ^ 2) = (q11EdgeS001G030082E2AtanDown * q11EdgeS001G030082E2AtanDown) := pow_two q11EdgeS001G030082E2AtanDown
  have hBridge10 : (q11EdgeS001G030082E2AtanDown ^ 2) = N3.frac (232679069286094746225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (54139549283843279476698732867547151750625 : Int) * (232679069286094746225 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (12597139938933311623642091891658446363457114086441623860140625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082E2AtanP2 * (q11EdgeS001G030082E2AtanDown ^ 2)) = N3.frac (12597139938933311623642091891658446363457114086441623860140625) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12597139938933311623642091891658446363457114086441623860140625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (12597139938933311623642091891658446363457114086441623860140625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G030082E2AtanP2 * (q11EdgeS001G030082E2AtanDown ^ 2)) = q11EdgeS001G030082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082E2AtanDown ^ 2) 2 q11EdgeS001G030082E2AtanP2 q11EdgeS001G030082E2AtanP3 q11EdgeS001G030082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_036e38f0b67ce8f1 : q11EdgeS001G030082E2AtanP4 = N3.frac (2931090796657695355665858116728263155807790333791059730857095925621962002187890625) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G030082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082E2AtanP4_exact : (q11EdgeS001G030082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G030082E2AtanP4 := by
  have hBridge1 : q11EdgeS001G030082E2AtanP4 = N3.frac (2931090796657695355665858116728263155807790333791059730857095925621962002187890625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_036e38f0b67ce8f1
  have hBridge2 : q11EdgeS001G030082E2AtanP3 = N3.frac (12597139938933311623642091891658446363457114086441623860140625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_78feba3bbd865a80
  have hBridge3 : q11EdgeS001G030082E2AtanDown = N3.frac (15253821465) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15253821465 : Int) * (15253821465 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (232679069286094746225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G030082E2AtanDown * q11EdgeS001G030082E2AtanDown) = N3.frac (232679069286094746225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082E2AtanDown ^ 2) = (q11EdgeS001G030082E2AtanDown * q11EdgeS001G030082E2AtanDown) := pow_two q11EdgeS001G030082E2AtanDown
  have hBridge10 : (q11EdgeS001G030082E2AtanDown ^ 2) = N3.frac (232679069286094746225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12597139938933311623642091891658446363457114086441623860140625 : Int) * (232679069286094746225 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (2931090796657695355665858116728263155807790333791059730857095925621962002187890625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082E2AtanP3 * (q11EdgeS001G030082E2AtanDown ^ 2)) = N3.frac (2931090796657695355665858116728263155807790333791059730857095925621962002187890625) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2931090796657695355665858116728263155807790333791059730857095925621962002187890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (2931090796657695355665858116728263155807790333791059730857095925621962002187890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G030082E2AtanP3 * (q11EdgeS001G030082E2AtanDown ^ 2)) = q11EdgeS001G030082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082E2AtanDown ^ 2) 3 q11EdgeS001G030082E2AtanP3 q11EdgeS001G030082E2AtanP4 q11EdgeS001G030082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f50c26646aee1872 : q11EdgeS001G030082E2AtanP5 = N3.frac (682003478559350544674172172659010390882587472659550429123180927890789025203751048001365588127431640625) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G030082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082E2AtanP5_exact : (q11EdgeS001G030082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G030082E2AtanP5 := by
  have hBridge1 : q11EdgeS001G030082E2AtanP5 = N3.frac (682003478559350544674172172659010390882587472659550429123180927890789025203751048001365588127431640625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_f50c26646aee1872
  have hBridge2 : q11EdgeS001G030082E2AtanP4 = N3.frac (2931090796657695355665858116728263155807790333791059730857095925621962002187890625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_036e38f0b67ce8f1
  have hBridge3 : q11EdgeS001G030082E2AtanDown = N3.frac (15253821465) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15253821465 : Int) * (15253821465 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (232679069286094746225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G030082E2AtanDown * q11EdgeS001G030082E2AtanDown) = N3.frac (232679069286094746225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082E2AtanDown ^ 2) = (q11EdgeS001G030082E2AtanDown * q11EdgeS001G030082E2AtanDown) := pow_two q11EdgeS001G030082E2AtanDown
  have hBridge10 : (q11EdgeS001G030082E2AtanDown ^ 2) = N3.frac (232679069286094746225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2931090796657695355665858116728263155807790333791059730857095925621962002187890625 : Int) * (232679069286094746225 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (682003478559350544674172172659010390882587472659550429123180927890789025203751048001365588127431640625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082E2AtanP4 * (q11EdgeS001G030082E2AtanDown ^ 2)) = N3.frac (682003478559350544674172172659010390882587472659550429123180927890789025203751048001365588127431640625) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (682003478559350544674172172659010390882587472659550429123180927890789025203751048001365588127431640625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (682003478559350544674172172659010390882587472659550429123180927890789025203751048001365588127431640625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G030082E2AtanP4 * (q11EdgeS001G030082E2AtanDown ^ 2)) = q11EdgeS001G030082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082E2AtanDown ^ 2) 4 q11EdgeS001G030082E2AtanP4 q11EdgeS001G030082E2AtanP5 q11EdgeS001G030082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_778dfd12dced8059 : q11EdgeS001G030082E2AtanP6 = N3.frac (158687934641068758102433912159378605260723002688679064568830430462771220889501639837414340770156728890533006310644775390625) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS001G030082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082E2AtanP6_exact : (q11EdgeS001G030082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G030082E2AtanP6 := by
  have hBridge1 : q11EdgeS001G030082E2AtanP6 = N3.frac (158687934641068758102433912159378605260723002688679064568830430462771220889501639837414340770156728890533006310644775390625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_778dfd12dced8059
  have hBridge2 : q11EdgeS001G030082E2AtanP5 = N3.frac (682003478559350544674172172659010390882587472659550429123180927890789025203751048001365588127431640625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_f50c26646aee1872
  have hBridge3 : q11EdgeS001G030082E2AtanDown = N3.frac (15253821465) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15253821465 : Int) * (15253821465 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (232679069286094746225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G030082E2AtanDown * q11EdgeS001G030082E2AtanDown) = N3.frac (232679069286094746225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082E2AtanDown ^ 2) = (q11EdgeS001G030082E2AtanDown * q11EdgeS001G030082E2AtanDown) := pow_two q11EdgeS001G030082E2AtanDown
  have hBridge10 : (q11EdgeS001G030082E2AtanDown ^ 2) = N3.frac (232679069286094746225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (682003478559350544674172172659010390882587472659550429123180927890789025203751048001365588127431640625 : Int) * (232679069286094746225 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (158687934641068758102433912159378605260723002688679064568830430462771220889501639837414340770156728890533006310644775390625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082E2AtanP5 * (q11EdgeS001G030082E2AtanDown ^ 2)) = N3.frac (158687934641068758102433912159378605260723002688679064568830430462771220889501639837414340770156728890533006310644775390625) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (158687934641068758102433912159378605260723002688679064568830430462771220889501639837414340770156728890533006310644775390625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (158687934641068758102433912159378605260723002688679064568830430462771220889501639837414340770156728890533006310644775390625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G030082E2AtanP5 * (q11EdgeS001G030082E2AtanDown ^ 2)) = q11EdgeS001G030082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082E2AtanDown ^ 2) 5 q11EdgeS001G030082E2AtanP5 q11EdgeS001G030082E2AtanP6 q11EdgeS001G030082E2AtanP5_exact hBridge19
def q11EdgeS001G030082E2AtanSeries : QI := ⟨((2838216708168619953261035501353876404588038975876844032573426390726174469461888340628428110207071336764569684256327362036796281840887035236557391105115 : Rat) / (1001 * 2 ^ 494)), ((2838216708215184522066312505515588989121634116626371690822381549041163710468771697266392853401662503553593359471178807169073188917255853872678214333349 : Rat) / (1001 * 2 ^ 494))⟩
def q11EdgeS001G030082E2AtanShifted : QI := ⟨((7334043347777695327528489255079939151842901202512545032297527054553478241050909678409509102192922397757992627358197437020006747067035893138219253025775833873290603799 : Rat) / (477313995361328125 * 2 ^ 494)), ((7334043347799899044239377523605522310529036127855780045414951062120776110472347688027420406911595575815170155639610102648512969393426186787596074798618230347866329833 : Rat) / (477313995361328125 * 2 ^ 494))⟩
def q11EdgeS001G030082E2AtanPositive : QI := ⟨((31013884676963130322447510727211336923064627799613086988119268346365870227475070029165490945967689162829252312568751056799033193906803414620620236037946840571801218327 : Rat) / (477313995361328125 * 2 ^ 494)), ((31013884676985334039280464241786385246735644710386906355613815273495966382912524293337503700317557082516915247458232295206093586469620584423057347797311407889798681321 : Rat) / (477313995361328125 * 2 ^ 494))⟩
def q11EdgeS001G030082E2AtanValue : QI := ⟨((349199792001 : Rat) / 274877906944), ((698399584003 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_da0ba947794ee4c4 : q11EdgeS001G030082E2AtanSeries.lo = N3.frac (2838216708168619953261035501353876404588038975876844032573426390726174469461888340628428110207071336764569684256327362036796281840887035236557391105115) (((1001 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G030082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f084ad6a40f6d848 : q11EdgeS001G030082E2AtanSeries.hi = N3.frac (2838216708215184522066312505515588989121634116626371690822381549041163710468771697266392853401662503553593359471178807169073188917255853872678214333349) (((1001 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G030082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082E2AtanSeries_exact : atser q11EdgeS001G030082E2AtanRatio = q11EdgeS001G030082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G030082E2AtanRatio q11EdgeS001G030082E2AtanDown q11EdgeS001G030082E2AtanUp q11EdgeS001G030082E2AtanH0 q11EdgeS001G030082E2AtanP6 q11EdgeS001G030082E2AtanSeries
    q11EdgeS001G030082E2AtanDown_exact q11EdgeS001G030082E2AtanUp_exact q11EdgeS001G030082E2AtanH0_exact q11EdgeS001G030082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082E2AtanDown = N3.frac (15253821465) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G030082E2AtanUp = N3.frac (61015285861) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G030082E2AtanH0 = N3.frac (189427867682096741294476028034026439507656290941104602780827041834871240125722063704878186223910645472887259325764777) (((77 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_354912db67f5b362
  have hBridge7 : q11EdgeS001G030082E2AtanP6 = N3.frac (158687934641068758102433912159378605260723002688679064568830430462771220889501639837414340770156728890533006310644775390625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_778dfd12dced8059
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (15253821465 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15253821465 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G030082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (15253821465 : Int) * (189427867682096741294476028034026439507656290941104602780827041834871240125722063704878186223910645472887259325764777 : Int) * (((77 * 2 ^ 418 : Nat) : Int) : Int) = (2889498874118347068564230322353374253339411562599706440708478221193211908140908513965568302232555500156332751828372182943538305 : Int) * 274877906944 * ((77 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G030082E2AtanDown * q11EdgeS001G030082E2AtanH0) = N3.frac (2889498874118347068564230322353374253339411562599706440708478221193211908140908513965568302232555500156332751828372182943538305) (((77 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (15253821465 : Int) * (158687934641068758102433912159378605260723002688679064568830430462771220889501639837414340770156728890533006310644775390625 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (2420597423664451692883799078040653869987778459831825427616146590138209532588536506904649981338641342564598006952293732843619384765625 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G030082E2AtanDown * q11EdgeS001G030082E2AtanP6) = N3.frac (2420597423664451692883799078040653869987778459831825427616146590138209532588536506904649981338641342564598006952293732843619384765625) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2420597423664451692883799078040653869987778459831825427616146590138209532588536506904649981338641342564598006952293732843619384765625 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (2420597423664451692883799078040653869987778459831825427616146590138209532588536506904649981338641342564598006952293732843619384765625 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G030082E2AtanDown * q11EdgeS001G030082E2AtanP6) / (13 : Rat)) = N3.frac (2420597423664451692883799078040653869987778459831825427616146590138209532588536506904649981338641342564598006952293732843619384765625) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((2889498874118347068564230322353374253339411562599706440708478221193211908140908513965568302232555500156332751828372182943538305 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (2420597423664451692883799078040653869987778459831825427616146590138209532588536506904649981338641342564598006952293732843619384765625 : Int) * ((77 * 2 ^ 418 : Nat) : Int)) * (((1001 * 2 ^ 494 : Nat) : Int) : Int) = (2838216708168619953261035501353876404588038975876844032573426390726174469461888340628428110207071336764569684256327362036796281840887035236557391105115 : Int) * ((77 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G030082E2AtanDown * q11EdgeS001G030082E2AtanH0) - ((q11EdgeS001G030082E2AtanDown * q11EdgeS001G030082E2AtanP6) / (13 : Rat))) = N3.frac (2838216708168619953261035501353876404588038975876844032573426390726174469461888340628428110207071336764569684256327362036796281840887035236557391105115) (((1001 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((2889498874118347068564230322353374253339411562599706440708478221193211908140908513965568302232555500156332751828372182943538305 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (2420597423664451692883799078040653869987778459831825427616146590138209532588536506904649981338641342564598006952293732843619384765625 : Int) * ((77 * 2 ^ 418 : Nat) : Int)) * (((1001 * 2 ^ 494 : Nat) : Int) : Int) = (2838216708168620326033038745679437108693096994137540010691309204827290322348463221912696128841693400080666810407094116984889352494121893153942645011365 : Int) * ((77 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G030082E2AtanDown * q11EdgeS001G030082E2AtanH0) + ((q11EdgeS001G030082E2AtanDown * q11EdgeS001G030082E2AtanP6) / (13 : Rat))) = N3.frac (2838216708168620326033038745679437108693096994137540010691309204827290322348463221912696128841693400080666810407094116984889352494121893153942645011365) (((1001 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((61015285861 : Int) * 274877906944 - (15253821465 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS001G030082E2AtanUp - q11EdgeS001G030082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((2838216708168620326033038745679437108693096994137540010691309204827290322348463221912696128841693400080666810407094116984889352494121893153942645011365 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 494 : Nat) : Int)) * (((1001 * 2 ^ 494 : Nat) : Int) : Int) = (2838216708215184522066312505515588989121634116626371690822381549041163710468771697266392853401662503553593359471178807169073188917255853872678214333349 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G030082E2AtanDown * q11EdgeS001G030082E2AtanH0) + ((q11EdgeS001G030082E2AtanDown * q11EdgeS001G030082E2AtanP6) / (13 : Rat))) + (q11EdgeS001G030082E2AtanUp - q11EdgeS001G030082E2AtanDown)) = N3.frac (2838216708215184522066312505515588989121634116626371690822381549041163710468771697266392853401662503553593359471178807169073188917255853872678214333349) (((1001 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G030082E2AtanSeries.lo = N3.frac (2838216708168619953261035501353876404588038975876844032573426390726174469461888340628428110207071336764569684256327362036796281840887035236557391105115) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_da0ba947794ee4c4
  have hBridge52 : q11EdgeS001G030082E2AtanSeries.hi = N3.frac (2838216708215184522066312505515588989121634116626371690822381549041163710468771697266392853401662503553593359471178807169073188917255853872678214333349) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f084ad6a40f6d848
  have hInt53 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (2838216708168619953261035501353876404588038975876844032573426390726174469461888340628428110207071336764569684256327362036796281840887035236557391105115 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) = (2838216708168619953261035501353876404588038975876844032573426390726174469461888340628428110207071336764569684256327362036796281840887035236557391105115 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G030082E2AtanDown * q11EdgeS001G030082E2AtanH0) - ((q11EdgeS001G030082E2AtanDown * q11EdgeS001G030082E2AtanP6) / (13 : Rat))) = q11EdgeS001G030082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (2838216708215184522066312505515588989121634116626371690822381549041163710468771697266392853401662503553593359471178807169073188917255853872678214333349 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) = (2838216708215184522066312505515588989121634116626371690822381549041163710468771697266392853401662503553593359471178807169073188917255853872678214333349 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G030082E2AtanDown * q11EdgeS001G030082E2AtanH0) + ((q11EdgeS001G030082E2AtanDown * q11EdgeS001G030082E2AtanP6) / (13 : Rat))) + (q11EdgeS001G030082E2AtanUp - q11EdgeS001G030082E2AtanDown)) = q11EdgeS001G030082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_9eb379c5f0233816 : q11EdgeS001G030082E2AtanShifted.lo = N3.frac (7334043347777695327528489255079939151842901202512545032297527054553478241050909678409509102192922397757992627358197437020006747067035893138219253025775833873290603799) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G030082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0d4a5e1466b1b5dd : q11EdgeS001G030082E2AtanShifted.hi = N3.frac (7334043347799899044239377523605522310529036127855780045414951062120776110472347688027420406911595575815170155639610102648512969393426186787596074798618230347866329833) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G030082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082E2AtanShifted_exact : atanS q11EdgeS001G030082E2AtanReduced = q11EdgeS001G030082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G030082E2AtanReduced q11EdgeS001G030082E2AtanRatio q11EdgeS001G030082E2AtanIndex q11EdgeS001G030082E2AtanSeries q11EdgeS001G030082E2AtanShifted
    q11EdgeS001G030082E2AtanIndex_exact q11EdgeS001G030082E2AtanRatio_exact q11EdgeS001G030082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS001G030082E2AtanSeries.lo = N3.frac (2838216708168619953261035501353876404588038975876844032573426390726174469461888340628428110207071336764569684256327362036796281840887035236557391105115) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_da0ba947794ee4c4
  have hBridge9 : q11EdgeS001G030082E2AtanSeries.hi = N3.frac (2838216708215184522066312505515588989121634116626371690822381549041163710468771697266392853401662503553593359471178807169073188917255853872678214333349) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f084ad6a40f6d848
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt12 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) + (2838216708168619953261035501353876404588038975876844032573426390726174469461888340628428110207071336764569684256327362036796281840887035236557391105115 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (7334043347777695327528489255079939151842901202512545032297527054553478241050909678409509102192922397757992627358197437020006747067035893138219253025775833873290603799 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS001G030082E2AtanSeries.lo) = N3.frac (7334043347777695327528489255079939151842901202512545032297527054553478241050909678409509102192922397757992627358197437020006747067035893138219253025775833873290603799) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt17 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) + (2838216708215184522066312505515588989121634116626371690822381549041163710468771697266392853401662503553593359471178807169073188917255853872678214333349 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (7334043347799899044239377523605522310529036127855780045414951062120776110472347688027420406911595575815170155639610102648512969393426186787596074798618230347866329833 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS001G030082E2AtanSeries.hi) = N3.frac (7334043347799899044239377523605522310529036127855780045414951062120776110472347688027420406911595575815170155639610102648512969393426186787596074798618230347866329833) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS001G030082E2AtanShifted.lo = N3.frac (7334043347777695327528489255079939151842901202512545032297527054553478241050909678409509102192922397757992627358197437020006747067035893138219253025775833873290603799) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9eb379c5f0233816
  have hBridge21 : q11EdgeS001G030082E2AtanShifted.hi = N3.frac (7334043347799899044239377523605522310529036127855780045414951062120776110472347688027420406911595575815170155639610102648512969393426186787596074798618230347866329833) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0d4a5e1466b1b5dd
  have hInt22 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (7334043347777695327528489255079939151842901202512545032297527054553478241050909678409509102192922397757992627358197437020006747067035893138219253025775833873290603799 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (7334043347777695327528489255079939151842901202512545032297527054553478241050909678409509102192922397757992627358197437020006747067035893138219253025775833873290603799 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS001G030082E2AtanSeries.lo) = q11EdgeS001G030082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (7334043347799899044239377523605522310529036127855780045414951062120776110472347688027420406911595575815170155639610102648512969393426186787596074798618230347866329833 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (7334043347799899044239377523605522310529036127855780045414951062120776110472347688027420406911595575815170155639610102648512969393426186787596074798618230347866329833 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS001G030082E2AtanSeries.hi) = q11EdgeS001G030082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS001G030082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_6bfd95accfeda592 : q11EdgeS001G030082E2AtanPositive.lo = N3.frac (31013884676963130322447510727211336923064627799613086988119268346365870227475070029165490945967689162829252312568751056799033193906803414620620236037946840571801218327) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G030082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_681855c915aab70e : q11EdgeS001G030082E2AtanPositive.hi = N3.frac (31013884676985334039280464241786385246735644710386906355613815273495966382912524293337503700317557082516915247458232295206093586469620584423057347797311407889798681321) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G030082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082E2AtanPositive_exact : atanP q11EdgeS001G030082E2AtanMagnitude = q11EdgeS001G030082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G030082E2AtanMagnitude q11EdgeS001G030082E2AtanReduced q11EdgeS001G030082E2AtanShifted q11EdgeS001G030082E2AtanPositive
    q11EdgeS001G030082E2AtanReduced_exact q11EdgeS001G030082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082E2AtanMagnitude = N3.frac (80020163867657279561) (24789517930000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24789517930000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24789517929999999999 rfl
  have hInt7 : (1 : Int) * 24789517930000000000 < (80020163867657279561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55230645937657279560 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G030082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G030082E2AtanShifted.lo = N3.frac (7334043347777695327528489255079939151842901202512545032297527054553478241050909678409509102192922397757992627358197437020006747067035893138219253025775833873290603799) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9eb379c5f0233816
  have hBridge24 : q11EdgeS001G030082E2AtanShifted.hi = N3.frac (7334043347799899044239377523605522310529036127855780045414951062120776110472347688027420406911595575815170155639610102648512969393426186787596074798618230347866329833) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0d4a5e1466b1b5dd
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) - (7334043347799899044239377523605522310529036127855780045414951062120776110472347688027420406911595575815170155639610102648512969393426186787596074798618230347866329833 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (31013884676963130322447510727211336923064627799613086988119268346365870227475070029165490945967689162829252312568751056799033193906803414620620236037946840571801218327 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G030082E2AtanShifted.hi) = N3.frac (31013884676963130322447510727211336923064627799613086988119268346365870227475070029165490945967689162829252312568751056799033193906803414620620236037946840571801218327) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) - (7334043347777695327528489255079939151842901202512545032297527054553478241050909678409509102192922397757992627358197437020006747067035893138219253025775833873290603799 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (31013884676985334039280464241786385246735644710386906355613815273495966382912524293337503700317557082516915247458232295206093586469620584423057347797311407889798681321 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G030082E2AtanShifted.lo) = N3.frac (31013884676985334039280464241786385246735644710386906355613815273495966382912524293337503700317557082516915247458232295206093586469620584423057347797311407889798681321) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G030082E2AtanPositive.lo = N3.frac (31013884676963130322447510727211336923064627799613086988119268346365870227475070029165490945967689162829252312568751056799033193906803414620620236037946840571801218327) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6bfd95accfeda592
  have hBridge46 : q11EdgeS001G030082E2AtanPositive.hi = N3.frac (31013884676985334039280464241786385246735644710386906355613815273495966382912524293337503700317557082516915247458232295206093586469620584423057347797311407889798681321) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_681855c915aab70e
  have hInt47 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (31013884676963130322447510727211336923064627799613086988119268346365870227475070029165490945967689162829252312568751056799033193906803414620620236037946840571801218327 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (31013884676963130322447510727211336923064627799613086988119268346365870227475070029165490945967689162829252312568751056799033193906803414620620236037946840571801218327 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G030082E2AtanShifted.hi) = q11EdgeS001G030082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (31013884676985334039280464241786385246735644710386906355613815273495966382912524293337503700317557082516915247458232295206093586469620584423057347797311407889798681321 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (31013884676985334039280464241786385246735644710386906355613815273495966382912524293337503700317557082516915247458232295206093586469620584423057347797311407889798681321 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G030082E2AtanShifted.lo) = q11EdgeS001G030082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G030082E2AtanValue_exact : atanI q11EdgeS001G030082E2AtanArgument = q11EdgeS001G030082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G030082E2AtanArgument q11EdgeS001G030082E2AtanMagnitude q11EdgeS001G030082E2AtanPositive q11EdgeS001G030082E2AtanValue
    q11EdgeS001G030082E2AtanMagnitude_exact q11EdgeS001G030082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082E2AtanArgument = N3.frac (80020163867657279561) (24789517930000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24789517930000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24789517929999999999 rfl
  have hInt7 : (0 : Int) * 24789517930000000000 ≤ (80020163867657279561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 80020163867657279561 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G030082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G030082E2AtanPositive.lo = N3.frac (31013884676963130322447510727211336923064627799613086988119268346365870227475070029165490945967689162829252312568751056799033193906803414620620236037946840571801218327) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6bfd95accfeda592
  have hBridge10 : q11EdgeS001G030082E2AtanPositive.hi = N3.frac (31013884676985334039280464241786385246735644710386906355613815273495966382912524293337503700317557082516915247458232295206093586469620584423057347797311407889798681321) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_681855c915aab70e
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1396799168004 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) ≤ (31013884676963130322447510727211336923064627799613086988119268346365870227475070029165490945967689162829252312568751056799033193906803414620620236037946840571801218327 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5577293157936174481783379539002251088954149849555476401053577729264095434989074324358740830748419684351701496552976810497545732067364777501022014057516167019733450752 rfl
  have hInt13 : (31013884676963130322447510727211336923064627799613086988119268346365870227475070029165490945967689162829252312568751056799033193906803414620620236037946840571801218327 : Int) * 1099511627776 < ((1396799168004 : Int)+1) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 18835756051956858515193017547114619786470434063004180802149673181556194491249874001738340490865294871359132550732398420114512265237069391183325377942483832980266549247 rfl
  have hBridge14 : (rdn q11EdgeS001G030082E2AtanPositive.lo) = N3.frac (1396799168004) 1099511627776 := root129_rdn_cert (1396799168004 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1396799168006 : Int)-1) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) < (31013884676985334039280464241786385246735644710386906355613815273495966382912524293337503700317557082516915247458232295206093586469620584423057347797311407889798681321 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5577488785721231772958505726265295691674650455519853850281206802878656866072186395718160495519816174195886550426903097766158436521951691227641245286837324190995972095 rfl
  have hInt17 : (31013884676985334039280464241786385246735644710386906355613815273495966382912524293337503700317557082516915247458232295206093586469620584423057347797311407889798681321 : Int) * 1099511627776 ≤ (1396799168006 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 18835560424171801224017891359851575183749933457039803352922044107941633060166761930378920826093898381514947496858472132845899560782482477456706146713162675809004027904 rfl
  have hBridge18 : (rup q11EdgeS001G030082E2AtanPositive.hi) = N3.frac (1396799168006) 1099511627776 := root129_rup_cert (1396799168006 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G030082E2AtanValue.lo = N3.frac (349199792001) (274877906944) := rfl
  have hBridge20 : q11EdgeS001G030082E2AtanValue.hi = N3.frac (698399584003) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1396799168004 : Int) * 274877906944 = (349199792001 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G030082E2AtanPositive.lo) = q11EdgeS001G030082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1396799168006 : Int) * 549755813888 = (698399584003 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G030082E2AtanPositive.hi) = q11EdgeS001G030082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G030082E2 : EV := ⟨⟨((-324496941139 : Rat) / 549755813888), ((-648993882113 : Rat) / 1099511627776)⟩, ⟨((-120003986959 : Rat) / 137438953472), ((-1920063790519 : Rat) / 2199023255552)⟩, ⟨((349199792001 : Rat) / 274877906944), ((698399584003 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G030082E2AtU_exact : edge q11EdgeS001G030082E2U q11EdgeS001G030082Y = q11EdgeS001G030082E2 := by
  refine q11Edge082_exact q11EdgeS001G030082E2U q11EdgeS001G030082Y q11EdgeS001G030082E2LogArgument q11EdgeS001G030082E2AtanArgument q11EdgeS001G030082E2LogValue q11EdgeS001G030082E2AtanValue q11EdgeS001G030082E2
    q11EdgeS001G030082E2LogArgument_exact q11EdgeS001G030082E2AtanArgument_exact q11EdgeS001G030082E2LogValue_exact q11EdgeS001G030082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082E2U = N3.frac (80020163867657279561) (200585915790318445000) := rfl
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
  have hInt17 : 0 < (200585915790318445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200585915790318444999 rfl
  have hInt18 : (0 : Int) * 200585915790318445000 ≤ (80020163867657279561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 80020163867657279561 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G030082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40117183158063689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40117183158063688 rfl
  have hInt22 : (0 : Int) * 40117183158063689 ≤ (4957903586000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4957903586000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G030082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G030082E2LogValue.lo = N3.frac (-120003986959) (68719476736) := rfl
  have hBridge25 : q11EdgeS001G030082E2LogValue.hi = N3.frac (-1920063790519) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-120003986959 : Int) * (137438953472 : Int) = (-120003986959 : Int) * 2 * 68719476736 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082E2LogValue.lo) = N3.frac (-120003986959) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-1920063790519 : Int) * (2199023255552 : Int) = (-1920063790519 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082E2LogValue.hi) = N3.frac (-1920063790519) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G030082E2AtanValue.lo = N3.frac (349199792001) (274877906944) := rfl
  have hBridge37 : q11EdgeS001G030082E2AtanValue.hi = N3.frac (698399584003) (549755813888) := rfl
  have hInt38 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-120003986959 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-257442940431 : Int) * 137438953472 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082E2LogValue.lo) - (1 : Rat)) = N3.frac (-257442940431) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (27568318347444086870418391040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (80020163867657279561 : Int) * (-257442940431 : Int) * (27568318347444086870418391040000 : Int) = (-20600626279860151589546036830791 : Int) * 200585915790318445000 * 137438953472 := rfl
  have hBridge47 : (q11EdgeS001G030082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082E2LogValue.lo) - (1 : Rat))) = N3.frac (-20600626279860151589546036830791) (27568318347444086870418391040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40117183158063689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (86150994835762771470057472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4957903586000000 : Int) * (349199792001 : Int) * (86150994835762771470057472 : Int) = (13525772664001656371765625 : Int) * 40117183158063689 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS001G030082Y * q11EdgeS001G030082E2AtanValue.lo) = N3.frac (13525772664001656371765625) (86150994835762771470057472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (27568318347444086870418391040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (86150994835762771470057472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (27568318347444086870418391040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-20600626279860151589546036830791 : Int) * 86150994835762771470057472 + (13525772664001656371765625 : Int) * 27568318347444086870418391040000) * (27568318347444086870418391040000 : Int) = (-16272379027379621550581036830791 : Int) * 27568318347444086870418391040000 * 86150994835762771470057472 := rfl
  have hBridge57 : ((q11EdgeS001G030082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G030082Y * q11EdgeS001G030082E2AtanValue.lo)) = N3.frac (-16272379027379621550581036830791) (27568318347444086870418391040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-1920063790519 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4119087046071 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082E2LogValue.hi) - (1 : Rat)) = N3.frac (-4119087046071) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (441093093559105389926694256640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (80020163867657279561 : Int) * (-4119087046071 : Int) * (441093093559105389926694256640000 : Int) = (-329610020411745790241919333654831 : Int) * 200585915790318445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G030082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082E2LogValue.hi) - (1 : Rat))) = N3.frac (-329610020411745790241919333654831) (441093093559105389926694256640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40117183158063689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (172301989671525542940114944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (4957903586000000 : Int) * (698399584003 : Int) * (172301989671525542940114944 : Int) = (27051545328042046365296875 : Int) * 40117183158063689 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G030082Y * q11EdgeS001G030082E2AtanValue.hi) = N3.frac (27051545328042046365296875) (172301989671525542940114944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (441093093559105389926694256640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (172301989671525542940114944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (441093093559105389926694256640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-329610020411745790241919333654831 : Int) * 172301989671525542940114944 + (27051545328042046365296875 : Int) * 441093093559105389926694256640000) * (441093093559105389926694256640000 : Int) = (-260358064371958151546759333654831 : Int) * 441093093559105389926694256640000 * 172301989671525542940114944 := rfl
  have hBridge77 : ((q11EdgeS001G030082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G030082Y * q11EdgeS001G030082E2AtanValue.hi)) = N3.frac (-260358064371958151546759333654831) (441093093559105389926694256640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (27568318347444086870418391040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-648993882278 : Int) * 27568318347444086870418391040000 ≤ (-16272379027379621550581036830791 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1343853597313790799109301469184 rfl
  have hInt80 : (-16272379027379621550581036830791 : Int) * 1099511627776 < ((-648993882278 : Int)+1) * 27568318347444086870418391040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26224464750130296071309089570815 rfl
  have hBridge81 : (rdn ((q11EdgeS001G030082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G030082Y * q11EdgeS001G030082E2AtanValue.lo))) = N3.frac (-648993882278) 1099511627776 := root129_rdn_cert (-648993882278 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (441093093559105389926694256640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-648993882113 : Int)-1) * 441093093559105389926694256640000 < (-260358064371958151546759333654831 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 377317785657568370996689600774143 rfl
  have hInt84 : (-260358064371958151546759333654831 : Int) * 1099511627776 ≤ (-648993882113 : Int) * 441093093559105389926694256640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63775307901537018930004655865856 rfl
  have hBridge85 : (rup ((q11EdgeS001G030082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G030082Y * q11EdgeS001G030082E2AtanValue.hi))) = N3.frac (-648993882113) 1099511627776 := root129_rup_cert (-648993882113 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G030082E2.g.lo = N3.frac (-324496941139) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-648993882278 : Int) * 549755813888 = (-324496941139 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G030082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G030082Y * q11EdgeS001G030082E2AtanValue.lo))) = q11EdgeS001G030082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G030082E2.g.hi = N3.frac (-648993882113) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-648993882113 : Int) * 1099511627776 = (-648993882113 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G030082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G030082Y * q11EdgeS001G030082E2AtanValue.hi))) = q11EdgeS001G030082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G030082E2.l.lo = N3.frac (-120003986959) (137438953472) := rfl
  have hInt97 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-120003986959 : Int) * 137438953472 = (-120003986959 : Int) * 137438953472 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082E2LogValue.lo) = q11EdgeS001G030082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G030082E2.l.hi = N3.frac (-1920063790519) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-1920063790519 : Int) * 2199023255552 = (-1920063790519 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082E2LogValue.hi) = q11EdgeS001G030082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G030082E2.a.lo = N3.frac (349199792001) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (349199792001 : Int) * 274877906944 = (349199792001 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS001G030082E2AtanValue.lo = q11EdgeS001G030082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G030082E2.a.hi = N3.frac (698399584003) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (698399584003 : Int) * 549755813888 = (698399584003 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G030082E2AtanValue.hi = q11EdgeS001G030082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G030082E2_exact : edge (q11EdgeS001G030082X - 2) q11EdgeS001G030082Y = q11EdgeS001G030082E2 := by
  rw [q11EdgeS001G030082E2U_exact]
  exact q11EdgeS001G030082E2AtU_exact

end Li2Lean.P0.Q11Data
end
