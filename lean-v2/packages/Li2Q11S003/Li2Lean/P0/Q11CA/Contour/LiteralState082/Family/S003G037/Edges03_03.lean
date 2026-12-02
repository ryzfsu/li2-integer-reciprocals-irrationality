/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G037.Coordinates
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
def q11EdgeS003G037082P03U : Rat := ((2173579905943928269719 : Rat) / 1318588872621351561250)
def q11EdgeS003G037082P03LogArgument : Rat := ((5174058241165253216475183621764705212338961 : Rat) / 1738676615000846892914230582667812501562500)
def q11EdgeS003G037082P03AtanArgument : Rat := ((2173579905943928269719 : Rat) / 670528622537500000000)
theorem q11EdgeS003G037082P03U_exact : q11EdgeS003G037082X - pinnedEdge 3 = q11EdgeS003G037082P03U := by
  have hBridge1 : q11EdgeS003G037082X = N3.frac (11990791805329091982001) (5274355490485406245000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1318588872621351561250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11990791805329091982001 : Int) * 32 - (20 : Int) * 5274355490485406245000) * (1318588872621351561250 : Int) = (2173579905943928269719 : Int) * 5274355490485406245000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G037082X - pinnedEdge 3) = N3.frac (2173579905943928269719) (1318588872621351561250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G037082P03U = N3.frac (2173579905943928269719) (1318588872621351561250) := rfl
  have hInt9 : (1318588872621351561250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1318588872621351561250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2173579905943928269719 : Int) * 1318588872621351561250 = (2173579905943928269719 : Int) * 1318588872621351561250 := rfl
  have hBridge12 : (q11EdgeS003G037082X - pinnedEdge 3) = q11EdgeS003G037082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G037082P03LogArgument_exact : q11EdgeS003G037082P03U ^ 2 + q11EdgeS003G037082Y ^ 2 = q11EdgeS003G037082P03LogArgument := by
  have hBridge1 : q11EdgeS003G037082P03U = N3.frac (2173579905943928269719) (1318588872621351561250) := rfl
  have hInt2 : (1318588872621351561250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1318588872621351561250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1738676615000846892914230582667812501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2173579905943928269719 : Int) * (2173579905943928269719 : Int) * (1738676615000846892914230582667812501562500 : Int) = (4724449607523216063536277371764705212338961 : Int) * 1318588872621351561250 * 1318588872621351561250 := rfl
  have hBridge6 : (q11EdgeS003G037082P03U * q11EdgeS003G037082P03U) = N3.frac (4724449607523216063536277371764705212338961) (1738676615000846892914230582667812501562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P03U ^ 2) = (q11EdgeS003G037082P03U * q11EdgeS003G037082P03U) := pow_two q11EdgeS003G037082P03U
  have hBridge8 : (q11EdgeS003G037082P03U ^ 2) = N3.frac (4724449607523216063536277371764705212338961) (1738676615000846892914230582667812501562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082Y = N3.frac (536422898030000000) (1054871098097081249) := rfl
  have hInt10 : (1054871098097081249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1054871098097081249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1112753033600542011465107572907400001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (536422898030000000 : Int) * (536422898030000000 : Int) * (1112753033600542011465107572907400001 : Int) = (287749525530903777880900000000000000 : Int) * 1054871098097081249 * 1054871098097081249 := rfl
  have hBridge14 : (q11EdgeS003G037082Y * q11EdgeS003G037082Y) = N3.frac (287749525530903777880900000000000000) (1112753033600542011465107572907400001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G037082Y ^ 2) = (q11EdgeS003G037082Y * q11EdgeS003G037082Y) := pow_two q11EdgeS003G037082Y
  have hBridge16 : (q11EdgeS003G037082Y ^ 2) = N3.frac (287749525530903777880900000000000000) (1112753033600542011465107572907400001) := hBridge15.trans hBridge14
  have hInt17 : (1738676615000846892914230582667812501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1112753033600542011465107572907400001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1738676615000846892914230582667812501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4724449607523216063536277371764705212338961 : Int) * 1112753033600542011465107572907400001 + (287749525530903777880900000000000000 : Int) * 1738676615000846892914230582667812501562500) * (1738676615000846892914230582667812501562500 : Int) = (5174058241165253216475183621764705212338961 : Int) * 1738676615000846892914230582667812501562500 * 1112753033600542011465107572907400001 := rfl
  have hBridge21 : ((q11EdgeS003G037082P03U ^ 2) + (q11EdgeS003G037082Y ^ 2)) = N3.frac (5174058241165253216475183621764705212338961) (1738676615000846892914230582667812501562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G037082P03LogArgument = N3.frac (5174058241165253216475183621764705212338961) (1738676615000846892914230582667812501562500) := rfl
  have hInt23 : (1738676615000846892914230582667812501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1738676615000846892914230582667812501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5174058241165253216475183621764705212338961 : Int) * 1738676615000846892914230582667812501562500 = (5174058241165253216475183621764705212338961 : Int) * 1738676615000846892914230582667812501562500 := rfl
  have hBridge26 : ((q11EdgeS003G037082P03U ^ 2) + (q11EdgeS003G037082Y ^ 2)) = q11EdgeS003G037082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G037082P03AtanArgument_exact : q11EdgeS003G037082P03U / q11EdgeS003G037082Y = q11EdgeS003G037082P03AtanArgument := by
  have hBridge1 : q11EdgeS003G037082P03U = N3.frac (2173579905943928269719) (1318588872621351561250) := rfl
  have hBridge2 : q11EdgeS003G037082Y = N3.frac (536422898030000000) (1054871098097081249) := rfl
  have hInt3 : (1318588872621351561250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1054871098097081249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (670528622537500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (536422898030000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2173579905943928269719 : Int) * 1054871098097081249 * (670528622537500000000 : Int) = (2173579905943928269719 : Int) * 1318588872621351561250 * (536422898030000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G037082P03U / q11EdgeS003G037082Y) = N3.frac (2173579905943928269719) (670528622537500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G037082P03AtanArgument = N3.frac (2173579905943928269719) (670528622537500000000) := rfl
  have hInt10 : (670528622537500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (670528622537500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2173579905943928269719 : Int) * 670528622537500000000 = (2173579905943928269719 : Int) * 670528622537500000000 := rfl
  have hBridge13 : (q11EdgeS003G037082P03U / q11EdgeS003G037082Y) = q11EdgeS003G037082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G037082P03LogK : Int := 2
def q11EdgeS003G037082P03LogDown : Rat := ((817998176007 : Rat) / 1099511627776)
def q11EdgeS003G037082P03LogUp : Rat := ((102249772001 : Rat) / 137438953472)
def q11EdgeS003G037082P03LogY : Rat := ((-281513451769 : Rat) / 1917509803783)
theorem q11EdgeS003G037082P03LogK_exact : logRed q11EdgeS003G037082P03LogArgument = q11EdgeS003G037082P03LogK := by
  have hBridge1 : q11EdgeS003G037082P03LogArgument = N3.frac (5174058241165253216475183621764705212338961) (1738676615000846892914230582667812501562500) := rfl
  have hInt2 : (1738676615000846892914230582667812501562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (337714640863094681876853172035883540116641 : Int) * 5174058241165253216475183621764705212338961 + (-1004991500802469642694712270863958641615596 : Int) * 1738676615000846892914230582667812501562500 = 1 := rfl
  have hBridge4 : q11EdgeS003G037082P03LogArgument.num = (5174058241165253216475183621764705212338961 : Int) ∧ q11EdgeS003G037082P03LogArgument.den = (1738676615000846892914230582667812501562500 : Nat) := N3.canonical hInt2 (337714640863094681876853172035883540116641) (-1004991500802469642694712270863958641615596) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 5174058241165253216475183621764705212338961 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (5174058241165253216475183621764705212338961 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 5174058241165253216475183621764705212338961 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1738676615000846892914230582667812501562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1738676615000846892914230582667812501562500 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1738676615000846892914230582667812501562500 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1738676615000846892914230582667812501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3477353230001693785828461165335625003125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5174058241165253216475183621764705212338961 : Int) * 1 * (3477353230001693785828461165335625003125000 : Int) = (5174058241165253216475183621764705212338961 : Int) * 1738676615000846892914230582667812501562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G037082P03LogArgument / pow2z (1 : Int)) = N3.frac (5174058241165253216475183621764705212338961) (3477353230001693785828461165335625003125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3477353230001693785828461165335625003125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3477353230001693785828461165335625003124999 rfl
  have hInt41 : (4 : Int) * 3477353230001693785828461165335625003125000 < (5174058241165253216475183621764705212338961 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1612761803488984506111706203951615624516882 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G037082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G037082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G037082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 5174058241165253216475183621764705212338961 : Int) - (Nat.log2 1738676615000846892914230582667812501562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G037082P03LogArgument (1) he hBridge42
theorem q11EdgeS003G037082P03LogDown_exact : rdn (q11EdgeS003G037082P03LogArgument / pow2z q11EdgeS003G037082P03LogK) = q11EdgeS003G037082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G037082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G037082P03LogK]
  have hBridge8 : pow2z q11EdgeS003G037082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082P03LogArgument = N3.frac (5174058241165253216475183621764705212338961) (1738676615000846892914230582667812501562500) := rfl
  have hInt10 : (1738676615000846892914230582667812501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6954706460003387571656922330671250006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5174058241165253216475183621764705212338961 : Int) * 1 * (6954706460003387571656922330671250006250000 : Int) = (5174058241165253216475183621764705212338961 : Int) * 1738676615000846892914230582667812501562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082P03LogArgument / pow2z q11EdgeS003G037082P03LogK) = N3.frac (5174058241165253216475183621764705212338961) (6954706460003387571656922330671250006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6954706460003387571656922330671250006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (817998176007 : Int) * 6954706460003387571656922330671250006250000 ≤ (5174058241165253216475183621764705212338961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4564202401393367810656312616415379330830736 rfl
  have hInt18 : (5174058241165253216475183621764705212338961 : Int) * 1099511627776 < ((817998176007 : Int)+1) * 6954706460003387571656922330671250006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2390504058610019761000609714255870675419263 rfl
  have hBridge19 : (rdn (q11EdgeS003G037082P03LogArgument / pow2z q11EdgeS003G037082P03LogK)) = N3.frac (817998176007) 1099511627776 := root129_rdn_cert (817998176007 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G037082P03LogDown = N3.frac (817998176007) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (817998176007 : Int) * 1099511627776 = (817998176007 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G037082P03LogArgument / pow2z q11EdgeS003G037082P03LogK)) = q11EdgeS003G037082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G037082P03LogUp_exact : rup (q11EdgeS003G037082P03LogArgument / pow2z q11EdgeS003G037082P03LogK) = q11EdgeS003G037082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G037082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G037082P03LogK]
  have hBridge8 : pow2z q11EdgeS003G037082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082P03LogArgument = N3.frac (5174058241165253216475183621764705212338961) (1738676615000846892914230582667812501562500) := rfl
  have hInt10 : (1738676615000846892914230582667812501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6954706460003387571656922330671250006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5174058241165253216475183621764705212338961 : Int) * 1 * (6954706460003387571656922330671250006250000 : Int) = (5174058241165253216475183621764705212338961 : Int) * 1738676615000846892914230582667812501562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082P03LogArgument / pow2z q11EdgeS003G037082P03LogK) = N3.frac (5174058241165253216475183621764705212338961) (6954706460003387571656922330671250006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6954706460003387571656922330671250006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((817998176008 : Int)-1) * 6954706460003387571656922330671250006250000 < (5174058241165253216475183621764705212338961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4564202401393367810656312616415379330830735 rfl
  have hInt18 : (5174058241165253216475183621764705212338961 : Int) * 1099511627776 ≤ (817998176008 : Int) * 6954706460003387571656922330671250006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2390504058610019761000609714255870675419264 rfl
  have hBridge19 : (rup (q11EdgeS003G037082P03LogArgument / pow2z q11EdgeS003G037082P03LogK)) = N3.frac (817998176008) 1099511627776 := root129_rup_cert (817998176008 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G037082P03LogUp = N3.frac (102249772001) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (817998176008 : Int) * 137438953472 = (102249772001 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G037082P03LogArgument / pow2z q11EdgeS003G037082P03LogK)) = q11EdgeS003G037082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G037082P03LogY_exact : logCoordinate q11EdgeS003G037082P03LogDown = q11EdgeS003G037082P03LogY := by
  have hBridge1 : q11EdgeS003G037082P03LogDown = N3.frac (817998176007) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((817998176007 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-281513451769 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G037082P03LogDown - (1 : Rat)) = N3.frac (-281513451769) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((817998176007 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1917509803783 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G037082P03LogDown + (1 : Rat)) = N3.frac (1917509803783) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1917509803783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1917509803783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-281513451769 : Int) * 1099511627776 * (1917509803783 : Int) = (-281513451769 : Int) * 1099511627776 * (1917509803783 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G037082P03LogDown - (1 : Rat)) / (q11EdgeS003G037082P03LogDown + (1 : Rat))) = N3.frac (-281513451769) (1917509803783) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G037082P03LogDown = ((q11EdgeS003G037082P03LogDown - (1 : Rat)) / (q11EdgeS003G037082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G037082P03LogDown = N3.frac (-281513451769) (1917509803783) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G037082P03LogY = N3.frac (-281513451769) (1917509803783) := rfl
  have hInt23 : (1917509803783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1917509803783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-281513451769 : Int) * 1917509803783 = (-281513451769 : Int) * 1917509803783 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G037082P03LogDown = q11EdgeS003G037082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G037082P03LogH0 : Rat := ((30460582573947519375915590432375083934980714202986735813676889869565357686199286065601342445463290670666675867911624010649436 : Rat) / 30240463579170559719601532395232130919249107552620175274785500066101024007088186719619293517331086551382489249170116026650205)
def q11EdgeS003G037082P03LogH1 : Rat := ((2777532932956653274802992713700674822105551673679473497595645874208976441922079090438887729206618671 : Rat) / 8224571081221547359264749673787649770916932995956731113735737456245392888479227684214653382794020845)
def q11EdgeS003G037082P03LogH2 : Rat := ((454376270048299720215984349251188713882321548710320600146500528076975862496 : Rat) / 2236856233799875869197395011048240151718856680241778167989352047708477908605)
def q11EdgeS003G037082P03LogH3 : Rat := ((17678331576213713756339394973307392741878863553355 : Rat) / 121672626116965130813383232094562987251284988893289)
def q11EdgeS003G037082P03LogH4 : Rat := ((3741684612307744052298748 : Rat) / 33091594628435272449999801)
def q11EdgeS003G037082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G037082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G037082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G037082P03LogP1 : Rat := ((79249823526897089229361 : Rat) / 3676843847603919161111089)
def q11EdgeS003G037082P03LogP2 : Rat := ((6280534529044331398904673944579207512864468321 : Rat) / 13519180679662792312598136899395887472364998765921)
def q11EdgeS003G037082P03LogP3 : Rat := ((497731253081346984674491650130921388751886026486207207225724887572881 : Rat) / 49707916306663908204386555801072003371530148449817292621985601060188397969)
def q11EdgeS003G037082P03LogP4 : Rat := ((39445113970518101604081320249761535646216186502089584374843825445802899283565760182012559041 : Rat) / 182768246249367719094772214973058883798154066576816246971905276805453175299538392982547852950978241)
def q11EdgeS003G037082P03LogP5 : Rat := ((3126018321161902505805851049788597953060625169992186801833823995853641479925642851630726450328753584250114203202801 : Rat) / 672010301759345771546700719894047353761091278947115006106344445913356089046404149324873189274024145586277538870447022814449)
def q11EdgeS003G037082P03LogP6 : Rat := ((247736400293927882226230384231034213133558982480790373129218055329593503398604720488410551005086053088835544247162684776523767307086640161 : Rat) / 2470876943550303672553468089766423638094961300052038714711604530564357104596606780063643688540734200070450475249575118671594667573931988074723324961)
theorem q11EdgeS003G037082P03LogH6_exact : hsum (q11EdgeS003G037082P03LogY ^ 2) 6 0 = q11EdgeS003G037082P03LogH6 := by
  have hBridge1 : q11EdgeS003G037082P03LogY = N3.frac (-281513451769) (1917509803783) := rfl
  have hInt2 : (1917509803783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917509803783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3676843847603919161111089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281513451769 : Int) * (-281513451769 : Int) * (3676843847603919161111089 : Int) = (79249823526897089229361 : Int) * 1917509803783 * 1917509803783 := rfl
  have hBridge6 : (q11EdgeS003G037082P03LogY * q11EdgeS003G037082P03LogY) = N3.frac (79249823526897089229361) (3676843847603919161111089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P03LogY ^ 2) = (q11EdgeS003G037082P03LogY * q11EdgeS003G037082P03LogY) := pow_two q11EdgeS003G037082P03LogY
  have hBridge8 : (q11EdgeS003G037082P03LogY ^ 2) = N3.frac (79249823526897089229361) (3676843847603919161111089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G037082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G037082P03LogH5_exact : hsum (q11EdgeS003G037082P03LogY ^ 2) 5 1 = q11EdgeS003G037082P03LogH5 := by
  have hBridge1 : q11EdgeS003G037082P03LogY = N3.frac (-281513451769) (1917509803783) := rfl
  have hInt2 : (1917509803783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917509803783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3676843847603919161111089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281513451769 : Int) * (-281513451769 : Int) * (3676843847603919161111089 : Int) = (79249823526897089229361 : Int) * 1917509803783 * 1917509803783 := rfl
  have hBridge6 : (q11EdgeS003G037082P03LogY * q11EdgeS003G037082P03LogY) = N3.frac (79249823526897089229361) (3676843847603919161111089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P03LogY ^ 2) = (q11EdgeS003G037082P03LogY * q11EdgeS003G037082P03LogY) := pow_two q11EdgeS003G037082P03LogY
  have hBridge8 : (q11EdgeS003G037082P03LogY ^ 2) = N3.frac (79249823526897089229361) (3676843847603919161111089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G037082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3676843847603919161111089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79249823526897089229361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3676843847603919161111089 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G037082P03LogY ^ 2) * q11EdgeS003G037082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G037082P03LogY ^ 2) * q11EdgeS003G037082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G037082P03LogY ^ 2) * q11EdgeS003G037082P03LogH6)) = q11EdgeS003G037082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G037082P03LogY ^ 2) 5 0 q11EdgeS003G037082P03LogH6 q11EdgeS003G037082P03LogH5 q11EdgeS003G037082P03LogH6_exact hBridge32
theorem q11EdgeS003G037082P03LogH4_exact : hsum (q11EdgeS003G037082P03LogY ^ 2) 4 2 = q11EdgeS003G037082P03LogH4 := by
  have hBridge1 : q11EdgeS003G037082P03LogY = N3.frac (-281513451769) (1917509803783) := rfl
  have hInt2 : (1917509803783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917509803783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3676843847603919161111089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281513451769 : Int) * (-281513451769 : Int) * (3676843847603919161111089 : Int) = (79249823526897089229361 : Int) * 1917509803783 * 1917509803783 := rfl
  have hBridge6 : (q11EdgeS003G037082P03LogY * q11EdgeS003G037082P03LogY) = N3.frac (79249823526897089229361) (3676843847603919161111089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P03LogY ^ 2) = (q11EdgeS003G037082P03LogY * q11EdgeS003G037082P03LogY) := pow_two q11EdgeS003G037082P03LogY
  have hBridge8 : (q11EdgeS003G037082P03LogY ^ 2) = N3.frac (79249823526897089229361) (3676843847603919161111089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082P03LogH4 = N3.frac (3741684612307744052298748) (33091594628435272449999801) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G037082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3676843847603919161111089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3676843847603919161111089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79249823526897089229361 : Int) * (1 : Int) * (3676843847603919161111089 : Int) = (7204529411536099020851 : Int) * 3676843847603919161111089 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G037082P03LogY ^ 2) * q11EdgeS003G037082P03LogH5) = N3.frac (7204529411536099020851) (3676843847603919161111089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3676843847603919161111089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (33091594628435272449999801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3676843847603919161111089 + (7204529411536099020851 : Int) * 9) * (33091594628435272449999801 : Int) = (3741684612307744052298748 : Int) * 9 * 3676843847603919161111089 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G037082P03LogY ^ 2) * q11EdgeS003G037082P03LogH5)) = N3.frac (3741684612307744052298748) (33091594628435272449999801) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (33091594628435272449999801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (33091594628435272449999801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3741684612307744052298748 : Int) * 33091594628435272449999801 = (3741684612307744052298748 : Int) * 33091594628435272449999801 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G037082P03LogY ^ 2) * q11EdgeS003G037082P03LogH5)) = q11EdgeS003G037082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G037082P03LogY ^ 2) 4 1 q11EdgeS003G037082P03LogH5 q11EdgeS003G037082P03LogH4 q11EdgeS003G037082P03LogH5_exact hBridge32
theorem q11EdgeS003G037082P03LogH3_exact : hsum (q11EdgeS003G037082P03LogY ^ 2) 3 3 = q11EdgeS003G037082P03LogH3 := by
  have hBridge1 : q11EdgeS003G037082P03LogY = N3.frac (-281513451769) (1917509803783) := rfl
  have hInt2 : (1917509803783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917509803783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3676843847603919161111089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281513451769 : Int) * (-281513451769 : Int) * (3676843847603919161111089 : Int) = (79249823526897089229361 : Int) * 1917509803783 * 1917509803783 := rfl
  have hBridge6 : (q11EdgeS003G037082P03LogY * q11EdgeS003G037082P03LogY) = N3.frac (79249823526897089229361) (3676843847603919161111089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P03LogY ^ 2) = (q11EdgeS003G037082P03LogY * q11EdgeS003G037082P03LogY) := pow_two q11EdgeS003G037082P03LogY
  have hBridge8 : (q11EdgeS003G037082P03LogY ^ 2) = N3.frac (79249823526897089229361) (3676843847603919161111089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082P03LogH3 = N3.frac (17678331576213713756339394973307392741878863553355) (121672626116965130813383232094562987251284988893289) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G037082P03LogH4 = N3.frac (3741684612307744052298748) (33091594628435272449999801) := rfl
  have hInt19 : (3676843847603919161111089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (33091594628435272449999801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (121672626116965130813383232094562987251284988893289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79249823526897089229361 : Int) * (3741684612307744052298748 : Int) * (121672626116965130813383232094562987251284988893289 : Int) = (296527845218695068713218959798394563123865140028 : Int) * 3676843847603919161111089 * 33091594628435272449999801 := rfl
  have hBridge23 : ((q11EdgeS003G037082P03LogY ^ 2) * q11EdgeS003G037082P03LogH4) = N3.frac (296527845218695068713218959798394563123865140028) (121672626116965130813383232094562987251284988893289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (121672626116965130813383232094562987251284988893289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (121672626116965130813383232094562987251284988893289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 121672626116965130813383232094562987251284988893289 + (296527845218695068713218959798394563123865140028 : Int) * 7) * (121672626116965130813383232094562987251284988893289 : Int) = (17678331576213713756339394973307392741878863553355 : Int) * 7 * 121672626116965130813383232094562987251284988893289 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G037082P03LogY ^ 2) * q11EdgeS003G037082P03LogH4)) = N3.frac (17678331576213713756339394973307392741878863553355) (121672626116965130813383232094562987251284988893289) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (121672626116965130813383232094562987251284988893289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (121672626116965130813383232094562987251284988893289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17678331576213713756339394973307392741878863553355 : Int) * 121672626116965130813383232094562987251284988893289 = (17678331576213713756339394973307392741878863553355 : Int) * 121672626116965130813383232094562987251284988893289 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G037082P03LogY ^ 2) * q11EdgeS003G037082P03LogH4)) = q11EdgeS003G037082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G037082P03LogY ^ 2) 3 2 q11EdgeS003G037082P03LogH4 q11EdgeS003G037082P03LogH3 q11EdgeS003G037082P03LogH4_exact hBridge32
theorem q11EdgeS003G037082P03LogH2_exact : hsum (q11EdgeS003G037082P03LogY ^ 2) 2 4 = q11EdgeS003G037082P03LogH2 := by
  have hBridge1 : q11EdgeS003G037082P03LogY = N3.frac (-281513451769) (1917509803783) := rfl
  have hInt2 : (1917509803783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917509803783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3676843847603919161111089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281513451769 : Int) * (-281513451769 : Int) * (3676843847603919161111089 : Int) = (79249823526897089229361 : Int) * 1917509803783 * 1917509803783 := rfl
  have hBridge6 : (q11EdgeS003G037082P03LogY * q11EdgeS003G037082P03LogY) = N3.frac (79249823526897089229361) (3676843847603919161111089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P03LogY ^ 2) = (q11EdgeS003G037082P03LogY * q11EdgeS003G037082P03LogY) := pow_two q11EdgeS003G037082P03LogY
  have hBridge8 : (q11EdgeS003G037082P03LogY ^ 2) = N3.frac (79249823526897089229361) (3676843847603919161111089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082P03LogH2 = N3.frac (454376270048299720215984349251188713882321548710320600146500528076975862496) (2236856233799875869197395011048240151718856680241778167989352047708477908605) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G037082P03LogH3 = N3.frac (17678331576213713756339394973307392741878863553355) (121672626116965130813383232094562987251284988893289) := rfl
  have hInt19 : (3676843847603919161111089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (121672626116965130813383232094562987251284988893289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (447371246759975173839479002209648030343771336048355633597870409541695581721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79249823526897089229361 : Int) * (17678331576213713756339394973307392741878863553355 : Int) * (447371246759975173839479002209648030343771336048355633597870409541695581721 : Int) = (1401004657664909275301069408308136707710042532392993309726023707056056155 : Int) * 3676843847603919161111089 * 121672626116965130813383232094562987251284988893289 := rfl
  have hBridge23 : ((q11EdgeS003G037082P03LogY ^ 2) * q11EdgeS003G037082P03LogH3) = N3.frac (1401004657664909275301069408308136707710042532392993309726023707056056155) (447371246759975173839479002209648030343771336048355633597870409541695581721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (447371246759975173839479002209648030343771336048355633597870409541695581721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2236856233799875869197395011048240151718856680241778167989352047708477908605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 447371246759975173839479002209648030343771336048355633597870409541695581721 + (1401004657664909275301069408308136707710042532392993309726023707056056155 : Int) * 5) * (2236856233799875869197395011048240151718856680241778167989352047708477908605 : Int) = (454376270048299720215984349251188713882321548710320600146500528076975862496 : Int) * 5 * 447371246759975173839479002209648030343771336048355633597870409541695581721 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G037082P03LogY ^ 2) * q11EdgeS003G037082P03LogH3)) = N3.frac (454376270048299720215984349251188713882321548710320600146500528076975862496) (2236856233799875869197395011048240151718856680241778167989352047708477908605) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2236856233799875869197395011048240151718856680241778167989352047708477908605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2236856233799875869197395011048240151718856680241778167989352047708477908605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (454376270048299720215984349251188713882321548710320600146500528076975862496 : Int) * 2236856233799875869197395011048240151718856680241778167989352047708477908605 = (454376270048299720215984349251188713882321548710320600146500528076975862496 : Int) * 2236856233799875869197395011048240151718856680241778167989352047708477908605 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G037082P03LogY ^ 2) * q11EdgeS003G037082P03LogH3)) = q11EdgeS003G037082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G037082P03LogY ^ 2) 2 3 q11EdgeS003G037082P03LogH3 q11EdgeS003G037082P03LogH2 q11EdgeS003G037082P03LogH3_exact hBridge32
theorem q11EdgeS003G037082P03LogH1_exact : hsum (q11EdgeS003G037082P03LogY ^ 2) 1 5 = q11EdgeS003G037082P03LogH1 := by
  have hBridge1 : q11EdgeS003G037082P03LogY = N3.frac (-281513451769) (1917509803783) := rfl
  have hInt2 : (1917509803783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917509803783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3676843847603919161111089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281513451769 : Int) * (-281513451769 : Int) * (3676843847603919161111089 : Int) = (79249823526897089229361 : Int) * 1917509803783 * 1917509803783 := rfl
  have hBridge6 : (q11EdgeS003G037082P03LogY * q11EdgeS003G037082P03LogY) = N3.frac (79249823526897089229361) (3676843847603919161111089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P03LogY ^ 2) = (q11EdgeS003G037082P03LogY * q11EdgeS003G037082P03LogY) := pow_two q11EdgeS003G037082P03LogY
  have hBridge8 : (q11EdgeS003G037082P03LogY ^ 2) = N3.frac (79249823526897089229361) (3676843847603919161111089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082P03LogH1 = N3.frac (2777532932956653274802992713700674822105551673679473497595645874208976441922079090438887729206618671) (8224571081221547359264749673787649770916932995956731113735737456245392888479227684214653382794020845) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G037082P03LogH2 = N3.frac (454376270048299720215984349251188713882321548710320600146500528076975862496) (2236856233799875869197395011048240151718856680241778167989352047708477908605) := rfl
  have hInt19 : (3676843847603919161111089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2236856233799875869197395011048240151718856680241778167989352047708477908605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8224571081221547359264749673787649770916932995956731113735737456245392888479227684214653382794020845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79249823526897089229361 : Int) * (454376270048299720215984349251188713882321548710320600146500528076975862496 : Int) * (8224571081221547359264749673787649770916932995956731113735737456245392888479227684214653382794020845 : Int) = (36009239216137488381409489104791565133240675027229793017066722127178812429003195700669934941945056 : Int) * 3676843847603919161111089 * 2236856233799875869197395011048240151718856680241778167989352047708477908605 := rfl
  have hBridge23 : ((q11EdgeS003G037082P03LogY ^ 2) * q11EdgeS003G037082P03LogH2) = N3.frac (36009239216137488381409489104791565133240675027229793017066722127178812429003195700669934941945056) (8224571081221547359264749673787649770916932995956731113735737456245392888479227684214653382794020845) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8224571081221547359264749673787649770916932995956731113735737456245392888479227684214653382794020845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8224571081221547359264749673787649770916932995956731113735737456245392888479227684214653382794020845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8224571081221547359264749673787649770916932995956731113735737456245392888479227684214653382794020845 + (36009239216137488381409489104791565133240675027229793017066722127178812429003195700669934941945056 : Int) * 3) * (8224571081221547359264749673787649770916932995956731113735737456245392888479227684214653382794020845 : Int) = (2777532932956653274802992713700674822105551673679473497595645874208976441922079090438887729206618671 : Int) * 3 * 8224571081221547359264749673787649770916932995956731113735737456245392888479227684214653382794020845 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G037082P03LogY ^ 2) * q11EdgeS003G037082P03LogH2)) = N3.frac (2777532932956653274802992713700674822105551673679473497595645874208976441922079090438887729206618671) (8224571081221547359264749673787649770916932995956731113735737456245392888479227684214653382794020845) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8224571081221547359264749673787649770916932995956731113735737456245392888479227684214653382794020845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8224571081221547359264749673787649770916932995956731113735737456245392888479227684214653382794020845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2777532932956653274802992713700674822105551673679473497595645874208976441922079090438887729206618671 : Int) * 8224571081221547359264749673787649770916932995956731113735737456245392888479227684214653382794020845 = (2777532932956653274802992713700674822105551673679473497595645874208976441922079090438887729206618671 : Int) * 8224571081221547359264749673787649770916932995956731113735737456245392888479227684214653382794020845 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G037082P03LogY ^ 2) * q11EdgeS003G037082P03LogH2)) = q11EdgeS003G037082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G037082P03LogY ^ 2) 1 4 q11EdgeS003G037082P03LogH2 q11EdgeS003G037082P03LogH1 q11EdgeS003G037082P03LogH2_exact hBridge32
theorem q11EdgeS003G037082P03LogH0_exact : hsum (q11EdgeS003G037082P03LogY ^ 2) 0 6 = q11EdgeS003G037082P03LogH0 := by
  have hBridge1 : q11EdgeS003G037082P03LogY = N3.frac (-281513451769) (1917509803783) := rfl
  have hInt2 : (1917509803783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917509803783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3676843847603919161111089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281513451769 : Int) * (-281513451769 : Int) * (3676843847603919161111089 : Int) = (79249823526897089229361 : Int) * 1917509803783 * 1917509803783 := rfl
  have hBridge6 : (q11EdgeS003G037082P03LogY * q11EdgeS003G037082P03LogY) = N3.frac (79249823526897089229361) (3676843847603919161111089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P03LogY ^ 2) = (q11EdgeS003G037082P03LogY * q11EdgeS003G037082P03LogY) := pow_two q11EdgeS003G037082P03LogY
  have hBridge8 : (q11EdgeS003G037082P03LogY ^ 2) = N3.frac (79249823526897089229361) (3676843847603919161111089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082P03LogH0 = N3.frac (30460582573947519375915590432375083934980714202986735813676889869565357686199286065601342445463290670666675867911624010649436) (30240463579170559719601532395232130919249107552620175274785500066101024007088186719619293517331086551382489249170116026650205) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G037082P03LogH1 = N3.frac (2777532932956653274802992713700674822105551673679473497595645874208976441922079090438887729206618671) (8224571081221547359264749673787649770916932995956731113735737456245392888479227684214653382794020845) := rfl
  have hInt19 : (3676843847603919161111089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8224571081221547359264749673787649770916932995956731113735737456245392888479227684214653382794020845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (30240463579170559719601532395232130919249107552620175274785500066101024007088186719619293517331086551382489249170116026650205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79249823526897089229361 : Int) * (2777532932956653274802992713700674822105551673679473497595645874208976441922079090438887729206618671 : Int) * (30240463579170559719601532395232130919249107552620175274785500066101024007088186719619293517331086551382489249170116026650205 : Int) = (220118994776959656314058037142953015731606650366560538891389803464333679111099345982048928132204119284186618741507983999231 : Int) * 3676843847603919161111089 * 8224571081221547359264749673787649770916932995956731113735737456245392888479227684214653382794020845 := rfl
  have hBridge23 : ((q11EdgeS003G037082P03LogY ^ 2) * q11EdgeS003G037082P03LogH1) = N3.frac (220118994776959656314058037142953015731606650366560538891389803464333679111099345982048928132204119284186618741507983999231) (30240463579170559719601532395232130919249107552620175274785500066101024007088186719619293517331086551382489249170116026650205) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (30240463579170559719601532395232130919249107552620175274785500066101024007088186719619293517331086551382489249170116026650205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (30240463579170559719601532395232130919249107552620175274785500066101024007088186719619293517331086551382489249170116026650205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 30240463579170559719601532395232130919249107552620175274785500066101024007088186719619293517331086551382489249170116026650205 + (220118994776959656314058037142953015731606650366560538891389803464333679111099345982048928132204119284186618741507983999231 : Int) * 1) * (30240463579170559719601532395232130919249107552620175274785500066101024007088186719619293517331086551382489249170116026650205 : Int) = (30460582573947519375915590432375083934980714202986735813676889869565357686199286065601342445463290670666675867911624010649436 : Int) * 1 * 30240463579170559719601532395232130919249107552620175274785500066101024007088186719619293517331086551382489249170116026650205 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G037082P03LogY ^ 2) * q11EdgeS003G037082P03LogH1)) = N3.frac (30460582573947519375915590432375083934980714202986735813676889869565357686199286065601342445463290670666675867911624010649436) (30240463579170559719601532395232130919249107552620175274785500066101024007088186719619293517331086551382489249170116026650205) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (30240463579170559719601532395232130919249107552620175274785500066101024007088186719619293517331086551382489249170116026650205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (30240463579170559719601532395232130919249107552620175274785500066101024007088186719619293517331086551382489249170116026650205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (30460582573947519375915590432375083934980714202986735813676889869565357686199286065601342445463290670666675867911624010649436 : Int) * 30240463579170559719601532395232130919249107552620175274785500066101024007088186719619293517331086551382489249170116026650205 = (30460582573947519375915590432375083934980714202986735813676889869565357686199286065601342445463290670666675867911624010649436 : Int) * 30240463579170559719601532395232130919249107552620175274785500066101024007088186719619293517331086551382489249170116026650205 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G037082P03LogY ^ 2) * q11EdgeS003G037082P03LogH1)) = q11EdgeS003G037082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G037082P03LogY ^ 2) 0 5 q11EdgeS003G037082P03LogH1 q11EdgeS003G037082P03LogH0 q11EdgeS003G037082P03LogH1_exact hBridge32
theorem q11EdgeS003G037082P03LogP0_exact : (q11EdgeS003G037082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G037082P03LogP0 := by
  have hBridge1 : q11EdgeS003G037082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G037082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G037082P03LogP1_exact : (q11EdgeS003G037082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G037082P03LogP1 := by
  have hBridge1 : q11EdgeS003G037082P03LogP1 = N3.frac (79249823526897089229361) (3676843847603919161111089) := rfl
  have hBridge2 : q11EdgeS003G037082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G037082P03LogY = N3.frac (-281513451769) (1917509803783) := rfl
  have hInt4 : (1917509803783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1917509803783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3676843847603919161111089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-281513451769 : Int) * (-281513451769 : Int) * (3676843847603919161111089 : Int) = (79249823526897089229361 : Int) * 1917509803783 * 1917509803783 := rfl
  have hBridge8 : (q11EdgeS003G037082P03LogY * q11EdgeS003G037082P03LogY) = N3.frac (79249823526897089229361) (3676843847603919161111089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P03LogY ^ 2) = (q11EdgeS003G037082P03LogY * q11EdgeS003G037082P03LogY) := pow_two q11EdgeS003G037082P03LogY
  have hBridge10 : (q11EdgeS003G037082P03LogY ^ 2) = N3.frac (79249823526897089229361) (3676843847603919161111089) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3676843847603919161111089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3676843847603919161111089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (79249823526897089229361 : Int) * (3676843847603919161111089 : Int) = (79249823526897089229361 : Int) * 1 * 3676843847603919161111089 := rfl
  have hBridge15 : (q11EdgeS003G037082P03LogP0 * (q11EdgeS003G037082P03LogY ^ 2)) = N3.frac (79249823526897089229361) (3676843847603919161111089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3676843847603919161111089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3676843847603919161111089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (79249823526897089229361 : Int) * 3676843847603919161111089 = (79249823526897089229361 : Int) * 3676843847603919161111089 := rfl
  have hBridge19 : (q11EdgeS003G037082P03LogP0 * (q11EdgeS003G037082P03LogY ^ 2)) = q11EdgeS003G037082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P03LogY ^ 2) 0 q11EdgeS003G037082P03LogP0 q11EdgeS003G037082P03LogP1 q11EdgeS003G037082P03LogP0_exact hBridge19
theorem q11EdgeS003G037082P03LogP2_exact : (q11EdgeS003G037082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G037082P03LogP2 := by
  have hBridge1 : q11EdgeS003G037082P03LogP2 = N3.frac (6280534529044331398904673944579207512864468321) (13519180679662792312598136899395887472364998765921) := rfl
  have hBridge2 : q11EdgeS003G037082P03LogP1 = N3.frac (79249823526897089229361) (3676843847603919161111089) := rfl
  have hBridge3 : q11EdgeS003G037082P03LogY = N3.frac (-281513451769) (1917509803783) := rfl
  have hInt4 : (1917509803783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1917509803783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3676843847603919161111089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-281513451769 : Int) * (-281513451769 : Int) * (3676843847603919161111089 : Int) = (79249823526897089229361 : Int) * 1917509803783 * 1917509803783 := rfl
  have hBridge8 : (q11EdgeS003G037082P03LogY * q11EdgeS003G037082P03LogY) = N3.frac (79249823526897089229361) (3676843847603919161111089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P03LogY ^ 2) = (q11EdgeS003G037082P03LogY * q11EdgeS003G037082P03LogY) := pow_two q11EdgeS003G037082P03LogY
  have hBridge10 : (q11EdgeS003G037082P03LogY ^ 2) = N3.frac (79249823526897089229361) (3676843847603919161111089) := hBridge9.trans hBridge8
  have hInt11 : (3676843847603919161111089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3676843847603919161111089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13519180679662792312598136899395887472364998765921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79249823526897089229361 : Int) * (79249823526897089229361 : Int) * (13519180679662792312598136899395887472364998765921 : Int) = (6280534529044331398904673944579207512864468321 : Int) * 3676843847603919161111089 * 3676843847603919161111089 := rfl
  have hBridge15 : (q11EdgeS003G037082P03LogP1 * (q11EdgeS003G037082P03LogY ^ 2)) = N3.frac (6280534529044331398904673944579207512864468321) (13519180679662792312598136899395887472364998765921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13519180679662792312598136899395887472364998765921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13519180679662792312598136899395887472364998765921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6280534529044331398904673944579207512864468321 : Int) * 13519180679662792312598136899395887472364998765921 = (6280534529044331398904673944579207512864468321 : Int) * 13519180679662792312598136899395887472364998765921 := rfl
  have hBridge19 : (q11EdgeS003G037082P03LogP1 * (q11EdgeS003G037082P03LogY ^ 2)) = q11EdgeS003G037082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P03LogY ^ 2) 1 q11EdgeS003G037082P03LogP1 q11EdgeS003G037082P03LogP2 q11EdgeS003G037082P03LogP1_exact hBridge19
theorem q11EdgeS003G037082P03LogP3_exact : (q11EdgeS003G037082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G037082P03LogP3 := by
  have hBridge1 : q11EdgeS003G037082P03LogP3 = N3.frac (497731253081346984674491650130921388751886026486207207225724887572881) (49707916306663908204386555801072003371530148449817292621985601060188397969) := rfl
  have hBridge2 : q11EdgeS003G037082P03LogP2 = N3.frac (6280534529044331398904673944579207512864468321) (13519180679662792312598136899395887472364998765921) := rfl
  have hBridge3 : q11EdgeS003G037082P03LogY = N3.frac (-281513451769) (1917509803783) := rfl
  have hInt4 : (1917509803783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1917509803783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3676843847603919161111089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-281513451769 : Int) * (-281513451769 : Int) * (3676843847603919161111089 : Int) = (79249823526897089229361 : Int) * 1917509803783 * 1917509803783 := rfl
  have hBridge8 : (q11EdgeS003G037082P03LogY * q11EdgeS003G037082P03LogY) = N3.frac (79249823526897089229361) (3676843847603919161111089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P03LogY ^ 2) = (q11EdgeS003G037082P03LogY * q11EdgeS003G037082P03LogY) := pow_two q11EdgeS003G037082P03LogY
  have hBridge10 : (q11EdgeS003G037082P03LogY ^ 2) = N3.frac (79249823526897089229361) (3676843847603919161111089) := hBridge9.trans hBridge8
  have hInt11 : (13519180679662792312598136899395887472364998765921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3676843847603919161111089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (49707916306663908204386555801072003371530148449817292621985601060188397969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6280534529044331398904673944579207512864468321 : Int) * (79249823526897089229361 : Int) * (49707916306663908204386555801072003371530148449817292621985601060188397969 : Int) = (497731253081346984674491650130921388751886026486207207225724887572881 : Int) * 13519180679662792312598136899395887472364998765921 * 3676843847603919161111089 := rfl
  have hBridge15 : (q11EdgeS003G037082P03LogP2 * (q11EdgeS003G037082P03LogY ^ 2)) = N3.frac (497731253081346984674491650130921388751886026486207207225724887572881) (49707916306663908204386555801072003371530148449817292621985601060188397969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (49707916306663908204386555801072003371530148449817292621985601060188397969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (49707916306663908204386555801072003371530148449817292621985601060188397969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (497731253081346984674491650130921388751886026486207207225724887572881 : Int) * 49707916306663908204386555801072003371530148449817292621985601060188397969 = (497731253081346984674491650130921388751886026486207207225724887572881 : Int) * 49707916306663908204386555801072003371530148449817292621985601060188397969 := rfl
  have hBridge19 : (q11EdgeS003G037082P03LogP2 * (q11EdgeS003G037082P03LogY ^ 2)) = q11EdgeS003G037082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P03LogY ^ 2) 2 q11EdgeS003G037082P03LogP2 q11EdgeS003G037082P03LogP3 q11EdgeS003G037082P03LogP2_exact hBridge19
theorem q11EdgeS003G037082P03LogP4_exact : (q11EdgeS003G037082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G037082P03LogP4 := by
  have hBridge1 : q11EdgeS003G037082P03LogP4 = N3.frac (39445113970518101604081320249761535646216186502089584374843825445802899283565760182012559041) (182768246249367719094772214973058883798154066576816246971905276805453175299538392982547852950978241) := rfl
  have hBridge2 : q11EdgeS003G037082P03LogP3 = N3.frac (497731253081346984674491650130921388751886026486207207225724887572881) (49707916306663908204386555801072003371530148449817292621985601060188397969) := rfl
  have hBridge3 : q11EdgeS003G037082P03LogY = N3.frac (-281513451769) (1917509803783) := rfl
  have hInt4 : (1917509803783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1917509803783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3676843847603919161111089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-281513451769 : Int) * (-281513451769 : Int) * (3676843847603919161111089 : Int) = (79249823526897089229361 : Int) * 1917509803783 * 1917509803783 := rfl
  have hBridge8 : (q11EdgeS003G037082P03LogY * q11EdgeS003G037082P03LogY) = N3.frac (79249823526897089229361) (3676843847603919161111089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P03LogY ^ 2) = (q11EdgeS003G037082P03LogY * q11EdgeS003G037082P03LogY) := pow_two q11EdgeS003G037082P03LogY
  have hBridge10 : (q11EdgeS003G037082P03LogY ^ 2) = N3.frac (79249823526897089229361) (3676843847603919161111089) := hBridge9.trans hBridge8
  have hInt11 : (49707916306663908204386555801072003371530148449817292621985601060188397969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3676843847603919161111089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (182768246249367719094772214973058883798154066576816246971905276805453175299538392982547852950978241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (497731253081346984674491650130921388751886026486207207225724887572881 : Int) * (79249823526897089229361 : Int) * (182768246249367719094772214973058883798154066576816246971905276805453175299538392982547852950978241 : Int) = (39445113970518101604081320249761535646216186502089584374843825445802899283565760182012559041 : Int) * 49707916306663908204386555801072003371530148449817292621985601060188397969 * 3676843847603919161111089 := rfl
  have hBridge15 : (q11EdgeS003G037082P03LogP3 * (q11EdgeS003G037082P03LogY ^ 2)) = N3.frac (39445113970518101604081320249761535646216186502089584374843825445802899283565760182012559041) (182768246249367719094772214973058883798154066576816246971905276805453175299538392982547852950978241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (182768246249367719094772214973058883798154066576816246971905276805453175299538392982547852950978241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (182768246249367719094772214973058883798154066576816246971905276805453175299538392982547852950978241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (39445113970518101604081320249761535646216186502089584374843825445802899283565760182012559041 : Int) * 182768246249367719094772214973058883798154066576816246971905276805453175299538392982547852950978241 = (39445113970518101604081320249761535646216186502089584374843825445802899283565760182012559041 : Int) * 182768246249367719094772214973058883798154066576816246971905276805453175299538392982547852950978241 := rfl
  have hBridge19 : (q11EdgeS003G037082P03LogP3 * (q11EdgeS003G037082P03LogY ^ 2)) = q11EdgeS003G037082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P03LogY ^ 2) 3 q11EdgeS003G037082P03LogP3 q11EdgeS003G037082P03LogP4 q11EdgeS003G037082P03LogP3_exact hBridge19
theorem q11EdgeS003G037082P03LogP5_exact : (q11EdgeS003G037082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G037082P03LogP5 := by
  have hBridge1 : q11EdgeS003G037082P03LogP5 = N3.frac (3126018321161902505805851049788597953060625169992186801833823995853641479925642851630726450328753584250114203202801) (672010301759345771546700719894047353761091278947115006106344445913356089046404149324873189274024145586277538870447022814449) := rfl
  have hBridge2 : q11EdgeS003G037082P03LogP4 = N3.frac (39445113970518101604081320249761535646216186502089584374843825445802899283565760182012559041) (182768246249367719094772214973058883798154066576816246971905276805453175299538392982547852950978241) := rfl
  have hBridge3 : q11EdgeS003G037082P03LogY = N3.frac (-281513451769) (1917509803783) := rfl
  have hInt4 : (1917509803783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1917509803783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3676843847603919161111089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-281513451769 : Int) * (-281513451769 : Int) * (3676843847603919161111089 : Int) = (79249823526897089229361 : Int) * 1917509803783 * 1917509803783 := rfl
  have hBridge8 : (q11EdgeS003G037082P03LogY * q11EdgeS003G037082P03LogY) = N3.frac (79249823526897089229361) (3676843847603919161111089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P03LogY ^ 2) = (q11EdgeS003G037082P03LogY * q11EdgeS003G037082P03LogY) := pow_two q11EdgeS003G037082P03LogY
  have hBridge10 : (q11EdgeS003G037082P03LogY ^ 2) = N3.frac (79249823526897089229361) (3676843847603919161111089) := hBridge9.trans hBridge8
  have hInt11 : (182768246249367719094772214973058883798154066576816246971905276805453175299538392982547852950978241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3676843847603919161111089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (672010301759345771546700719894047353761091278947115006106344445913356089046404149324873189274024145586277538870447022814449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (39445113970518101604081320249761535646216186502089584374843825445802899283565760182012559041 : Int) * (79249823526897089229361 : Int) * (672010301759345771546700719894047353761091278947115006106344445913356089046404149324873189274024145586277538870447022814449 : Int) = (3126018321161902505805851049788597953060625169992186801833823995853641479925642851630726450328753584250114203202801 : Int) * 182768246249367719094772214973058883798154066576816246971905276805453175299538392982547852950978241 * 3676843847603919161111089 := rfl
  have hBridge15 : (q11EdgeS003G037082P03LogP4 * (q11EdgeS003G037082P03LogY ^ 2)) = N3.frac (3126018321161902505805851049788597953060625169992186801833823995853641479925642851630726450328753584250114203202801) (672010301759345771546700719894047353761091278947115006106344445913356089046404149324873189274024145586277538870447022814449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (672010301759345771546700719894047353761091278947115006106344445913356089046404149324873189274024145586277538870447022814449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (672010301759345771546700719894047353761091278947115006106344445913356089046404149324873189274024145586277538870447022814449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3126018321161902505805851049788597953060625169992186801833823995853641479925642851630726450328753584250114203202801 : Int) * 672010301759345771546700719894047353761091278947115006106344445913356089046404149324873189274024145586277538870447022814449 = (3126018321161902505805851049788597953060625169992186801833823995853641479925642851630726450328753584250114203202801 : Int) * 672010301759345771546700719894047353761091278947115006106344445913356089046404149324873189274024145586277538870447022814449 := rfl
  have hBridge19 : (q11EdgeS003G037082P03LogP4 * (q11EdgeS003G037082P03LogY ^ 2)) = q11EdgeS003G037082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P03LogY ^ 2) 4 q11EdgeS003G037082P03LogP4 q11EdgeS003G037082P03LogP5 q11EdgeS003G037082P03LogP4_exact hBridge19
theorem q11EdgeS003G037082P03LogP6_exact : (q11EdgeS003G037082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G037082P03LogP6 := by
  have hBridge1 : q11EdgeS003G037082P03LogP6 = N3.frac (247736400293927882226230384231034213133558982480790373129218055329593503398604720488410551005086053088835544247162684776523767307086640161) (2470876943550303672553468089766423638094961300052038714711604530564357104596606780063643688540734200070450475249575118671594667573931988074723324961) := rfl
  have hBridge2 : q11EdgeS003G037082P03LogP5 = N3.frac (3126018321161902505805851049788597953060625169992186801833823995853641479925642851630726450328753584250114203202801) (672010301759345771546700719894047353761091278947115006106344445913356089046404149324873189274024145586277538870447022814449) := rfl
  have hBridge3 : q11EdgeS003G037082P03LogY = N3.frac (-281513451769) (1917509803783) := rfl
  have hInt4 : (1917509803783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1917509803783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3676843847603919161111089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-281513451769 : Int) * (-281513451769 : Int) * (3676843847603919161111089 : Int) = (79249823526897089229361 : Int) * 1917509803783 * 1917509803783 := rfl
  have hBridge8 : (q11EdgeS003G037082P03LogY * q11EdgeS003G037082P03LogY) = N3.frac (79249823526897089229361) (3676843847603919161111089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P03LogY ^ 2) = (q11EdgeS003G037082P03LogY * q11EdgeS003G037082P03LogY) := pow_two q11EdgeS003G037082P03LogY
  have hBridge10 : (q11EdgeS003G037082P03LogY ^ 2) = N3.frac (79249823526897089229361) (3676843847603919161111089) := hBridge9.trans hBridge8
  have hInt11 : (672010301759345771546700719894047353761091278947115006106344445913356089046404149324873189274024145586277538870447022814449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3676843847603919161111089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2470876943550303672553468089766423638094961300052038714711604530564357104596606780063643688540734200070450475249575118671594667573931988074723324961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3126018321161902505805851049788597953060625169992186801833823995853641479925642851630726450328753584250114203202801 : Int) * (79249823526897089229361 : Int) * (2470876943550303672553468089766423638094961300052038714711604530564357104596606780063643688540734200070450475249575118671594667573931988074723324961 : Int) = (247736400293927882226230384231034213133558982480790373129218055329593503398604720488410551005086053088835544247162684776523767307086640161 : Int) * 672010301759345771546700719894047353761091278947115006106344445913356089046404149324873189274024145586277538870447022814449 * 3676843847603919161111089 := rfl
  have hBridge15 : (q11EdgeS003G037082P03LogP5 * (q11EdgeS003G037082P03LogY ^ 2)) = N3.frac (247736400293927882226230384231034213133558982480790373129218055329593503398604720488410551005086053088835544247162684776523767307086640161) (2470876943550303672553468089766423638094961300052038714711604530564357104596606780063643688540734200070450475249575118671594667573931988074723324961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2470876943550303672553468089766423638094961300052038714711604530564357104596606780063643688540734200070450475249575118671594667573931988074723324961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2470876943550303672553468089766423638094961300052038714711604530564357104596606780063643688540734200070450475249575118671594667573931988074723324961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (247736400293927882226230384231034213133558982480790373129218055329593503398604720488410551005086053088835544247162684776523767307086640161 : Int) * 2470876943550303672553468089766423638094961300052038714711604530564357104596606780063643688540734200070450475249575118671594667573931988074723324961 = (247736400293927882226230384231034213133558982480790373129218055329593503398604720488410551005086053088835544247162684776523767307086640161 : Int) * 2470876943550303672553468089766423638094961300052038714711604530564357104596606780063643688540734200070450475249575118671594667573931988074723324961 := rfl
  have hBridge19 : (q11EdgeS003G037082P03LogP5 * (q11EdgeS003G037082P03LogY ^ 2)) = q11EdgeS003G037082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P03LogY ^ 2) 5 q11EdgeS003G037082P03LogP5 q11EdgeS003G037082P03LogP6 q11EdgeS003G037082P03LogP5_exact hBridge19
def q11EdgeS003G037082P03LogPositive : QI := ⟨((1199053804595 : Rat) / 1099511627776), ((149881725583 : Rat) / 137438953472)⟩
theorem q11EdgeS003G037082P03LogPositive_exact : logPos q11EdgeS003G037082P03LogArgument q11EdgeS003G037082P03LogK = q11EdgeS003G037082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G037082P03LogArgument q11EdgeS003G037082P03LogK q11EdgeS003G037082P03LogDown q11EdgeS003G037082P03LogUp q11EdgeS003G037082P03LogY q11EdgeS003G037082P03LogH0 q11EdgeS003G037082P03LogP6 q11EdgeS003G037082P03LogPositive
    q11EdgeS003G037082P03LogDown_exact q11EdgeS003G037082P03LogUp_exact q11EdgeS003G037082P03LogY_exact q11EdgeS003G037082P03LogH0_exact q11EdgeS003G037082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082P03LogDown = N3.frac (817998176007) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G037082P03LogUp = N3.frac (102249772001) (137438953472) := rfl
  have hBridge6 : q11EdgeS003G037082P03LogY = N3.frac (-281513451769) (1917509803783) := rfl
  have hBridge7 : q11EdgeS003G037082P03LogH0 = N3.frac (30460582573947519375915590432375083934980714202986735813676889869565357686199286065601342445463290670666675867911624010649436) (30240463579170559719601532395232130919249107552620175274785500066101024007088186719619293517331086551382489249170116026650205) := rfl
  have hBridge8 : q11EdgeS003G037082P03LogP6 = N3.frac (247736400293927882226230384231034213133558982480790373129218055329593503398604720488410551005086053088835544247162684776523767307086640161) (2470876943550303672553468089766423638094961300052038714711604530564357104596606780063643688540734200070450475249575118671594667573931988074723324961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (817998176007 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 817998176006 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G037082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1917509803783 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1917509803782 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-281513451769 : Int) * 1 < (0 : Int) * 1917509803783 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 281513451768 rfl
  have hBridge16 : q11EdgeS003G037082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G037082P03LogY) = N3.frac (281513451769) (1917509803783) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-281513451769) (1917509803783))
  have hInt18 : (1917509803783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (30240463579170559719601532395232130919249107552620175274785500066101024007088186719619293517331086551382489249170116026650205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (57986385384002297853823417882127681363706323640922575638681012339162908073687041317914457948878615682987627107558296177849378188326725515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-281513451769 : Int) * (30460582573947519375915590432375083934980714202986735813676889869565357686199286065601342445463290670666675867911624010649436 : Int) * (57986385384002297853823417882127681363706323640922575638681012339162908073687041317914457948878615682987627107558296177849378188326725515 : Int) = (-8575063743286616871769006547399581047447520019727679728230274106845812021987096154750897286502582591076750920016895180676422343753052284 : Int) * 1917509803783 * 30240463579170559719601532395232130919249107552620175274785500066101024007088186719619293517331086551382489249170116026650205 := rfl
  have hBridge22 : (q11EdgeS003G037082P03LogY * q11EdgeS003G037082P03LogH0) = N3.frac (-8575063743286616871769006547399581047447520019727679728230274106845812021987096154750897286502582591076750920016895180676422343753052284) (57986385384002297853823417882127681363706323640922575638681012339162908073687041317914457948878615682987627107558296177849378188326725515) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (57986385384002297853823417882127681363706323640922575638681012339162908073687041317914457948878615682987627107558296177849378188326725515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57986385384002297853823417882127681363706323640922575638681012339162908073687041317914457948878615682987627107558296177849378188326725515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-8575063743286616871769006547399581047447520019727679728230274106845812021987096154750897286502582591076750920016895180676422343753052284 : Int) * (57986385384002297853823417882127681363706323640922575638681012339162908073687041317914457948878615682987627107558296177849378188326725515 : Int) = (-17150127486573233743538013094799162094895040039455359456460548213691624043974192309501794573005165182153501840033790361352844687506104568 : Int) * 1 * 57986385384002297853823417882127681363706323640922575638681012339162908073687041317914457948878615682987627107558296177849378188326725515 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G037082P03LogY * q11EdgeS003G037082P03LogH0)) = N3.frac (-17150127486573233743538013094799162094895040039455359456460548213691624043974192309501794573005165182153501840033790361352844687506104568) (57986385384002297853823417882127681363706323640922575638681012339162908073687041317914457948878615682987627107558296177849378188326725515) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1917509803783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2470876943550303672553468089766423638094961300052038714711604530564357104596606780063643688540734200070450475249575118671594667573931988074723324961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4737930763199081562548064879384166820585122246383763343535768318835554217888581474207444845465769601579846955572231883758088430635399439098949818787980456127463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (281513451769 : Int) * (247736400293927882226230384231034213133558982480790373129218055329593503398604720488410551005086053088835544247162684776523767307086640161 : Int) * (4737930763199081562548064879384166820585122246383763343535768318835554217888581474207444845465769601579846955572231883758088430635399439098949818787980456127463 : Int) = (69741129175570344296658219617905588111963022969922696674911640623711494117378847563109889773841007079918478457796497875932474111285713886867931894809 : Int) * 1917509803783 * 2470876943550303672553468089766423638094961300052038714711604530564357104596606780063643688540734200070450475249575118671594667573931988074723324961 := rfl
  have hBridge32 : ((-q11EdgeS003G037082P03LogY) * q11EdgeS003G037082P03LogP6) = N3.frac (69741129175570344296658219617905588111963022969922696674911640623711494117378847563109889773841007079918478457796497875932474111285713886867931894809) (4737930763199081562548064879384166820585122246383763343535768318835554217888581474207444845465769601579846955572231883758088430635399439098949818787980456127463) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1917509803783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1917509803783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3676843847603919161111089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-281513451769 : Int) * (-281513451769 : Int) * (3676843847603919161111089 : Int) = (79249823526897089229361 : Int) * 1917509803783 * 1917509803783 := rfl
  have hBridge37 : (q11EdgeS003G037082P03LogY * q11EdgeS003G037082P03LogY) = N3.frac (79249823526897089229361) (3676843847603919161111089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G037082P03LogY ^ 2) = (q11EdgeS003G037082P03LogY * q11EdgeS003G037082P03LogY) := pow_two q11EdgeS003G037082P03LogY
  have hBridge39 : (q11EdgeS003G037082P03LogY ^ 2) = N3.frac (79249823526897089229361) (3676843847603919161111089) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3676843847603919161111089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3676843847603919161111089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3676843847603919161111089 - (79249823526897089229361 : Int) * 1) * (3676843847603919161111089 : Int) = (3597594024077022071881728 : Int) * 1 * 3676843847603919161111089 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G037082P03LogY ^ 2)) = N3.frac (3597594024077022071881728) (3676843847603919161111089) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4737930763199081562548064879384166820585122246383763343535768318835554217888581474207444845465769601579846955572231883758088430635399439098949818787980456127463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3676843847603919161111089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4635810523006974300097585790784959908326265842867253810677443548694477317774214771679412604405539417816357511865728047048492407590726201748494473667795302219776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3597594024077022071881728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (69741129175570344296658219617905588111963022969922696674911640623711494117378847563109889773841007079918478457796497875932474111285713886867931894809 : Int) * 3676843847603919161111089 * (4635810523006974300097585790784959908326265842867253810677443548694477317774214771679412604405539417816357511865728047048492407590726201748494473667795302219776 : Int) = (69741129175570344296658219617905588111963022969922696674911640623711494117378847563109889773841007079918478457796497875932474111285713886867931894809 : Int) * 4737930763199081562548064879384166820585122246383763343535768318835554217888581474207444845465769601579846955572231883758088430635399439098949818787980456127463 * (3597594024077022071881728 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G037082P03LogY) * q11EdgeS003G037082P03LogP6) / ((1 : Rat) - (q11EdgeS003G037082P03LogY ^ 2))) = N3.frac (69741129175570344296658219617905588111963022969922696674911640623711494117378847563109889773841007079918478457796497875932474111285713886867931894809) (4635810523006974300097585790784959908326265842867253810677443548694477317774214771679412604405539417816357511865728047048492407590726201748494473667795302219776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4635810523006974300097585790784959908326265842867253810677443548694477317774214771679412604405539417816357511865728047048492407590726201748494473667795302219776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2317905261503487150048792895392479954163132921433626905338721774347238658887107385839706302202769708908178755932864023524246203795363100874247236833897651109888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (69741129175570344296658219617905588111963022969922696674911640623711494117378847563109889773841007079918478457796497875932474111285713886867931894809 : Int) * (2317905261503487150048792895392479954163132921433626905338721774347238658887107385839706302202769708908178755932864023524246203795363100874247236833897651109888 : Int) = (69741129175570344296658219617905588111963022969922696674911640623711494117378847563109889773841007079918478457796497875932474111285713886867931894809 : Int) * 1 * 4635810523006974300097585790784959908326265842867253810677443548694477317774214771679412604405539417816357511865728047048492407590726201748494473667795302219776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G037082P03LogY) * q11EdgeS003G037082P03LogP6) / ((1 : Rat) - (q11EdgeS003G037082P03LogY ^ 2)))) = N3.frac (69741129175570344296658219617905588111963022969922696674911640623711494117378847563109889773841007079918478457796497875932474111285713886867931894809) (2317905261503487150048792895392479954163132921433626905338721774347238658887107385839706302202769708908178755932864023524246203795363100874247236833897651109888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G037082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G037082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G037082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G037082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((102249772001 : Int) * 1099511627776 - (817998176007 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G037082P03LogUp - q11EdgeS003G037082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (817998176007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (817998176007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (817998176007 : Int) = (1 : Int) * 1099511627776 * (817998176007 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G037082P03LogUp - q11EdgeS003G037082P03LogDown) / q11EdgeS003G037082P03LogDown) = N3.frac (1) (817998176007) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (57986385384002297853823417882127681363706323640922575638681012339162908073687041317914457948878615682987627107558296177849378188326725515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2317905261503487150048792895392479954163132921433626905338721774347238658887107385839706302202769708908178755932864023524246203795363100874247236833897651109888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (11589526307517435750243964476962399770815664607168134526693608871736193294435536929198531511013848544540893779664320117621231018976815504371236184169488255549440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-17150127486573233743538013094799162094895040039455359456460548213691624043974192309501794573005165182153501840033790361352844687506104568 : Int) * 2317905261503487150048792895392479954163132921433626905338721774347238658887107385839706302202769708908178755932864023524246203795363100874247236833897651109888 - (69741129175570344296658219617905588111963022969922696674911640623711494117378847563109889773841007079918478457796497875932474111285713886867931894809 : Int) * 57986385384002297853823417882127681363706323640922575638681012339162908073687041317914457948878615682987627107558296177849378188326725515) * (11589526307517435750243964476962399770815664607168134526693608871736193294435536929198531511013848544540893779664320117621231018976815504371236184169488255549440 : Int) = (-3427733120229535885108915459886559759801225327051477087205654805965435012868345979335371472281904549610878730492471358923613084779254460815533606745189820392573 : Int) * 57986385384002297853823417882127681363706323640922575638681012339162908073687041317914457948878615682987627107558296177849378188326725515 * 2317905261503487150048792895392479954163132921433626905338721774347238658887107385839706302202769708908178755932864023524246203795363100874247236833897651109888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G037082P03LogY * q11EdgeS003G037082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G037082P03LogY) * q11EdgeS003G037082P03LogP6) / ((1 : Rat) - (q11EdgeS003G037082P03LogY ^ 2))))) = N3.frac (-3427733120229535885108915459886559759801225327051477087205654805965435012868345979335371472281904549610878730492471358923613084779254460815533606745189820392573) (11589526307517435750243964476962399770815664607168134526693608871736193294435536929198531511013848544540893779664320117621231018976815504371236184169488255549440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G037082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (11589526307517435750243964476962399770815664607168134526693608871736193294435536929198531511013848544540893779664320117621231018976815504371236184169488255549440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1105263357879394125961681792923202492791716061322034313840256583379382447665742581291058684445748190359200838056976329576609708688432264744876497666310144000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-3427733120229535885108915459886559759801225327051477087205654805965435012868345979335371472281904549610878730492471358923613084779254460815533606745189820392573 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 11589526307517435750243964476962399770815664607168134526693608871736193294435536929198531511013848544540893779664320117621231018976815504371236184169488255549440) * (1105263357879394125961681792923202492791716061322034313840256583379382447665742581291058684445748190359200838056976329576609708688432264744876497666310144000000000000000000000 : Int) = (1205326256554843205035713694300872175133205235806062487481448965869205521617780331581604643066413408955928710833083158559510497512633697272652509144386535141086136818576573971 : Int) * 11589526307517435750243964476962399770815664607168134526693608871736193294435536929198531511013848544540893779664320117621231018976815504371236184169488255549440 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G037082P03LogY * q11EdgeS003G037082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G037082P03LogY) * q11EdgeS003G037082P03LogP6) / ((1 : Rat) - (q11EdgeS003G037082P03LogY ^ 2))))) + ((q11EdgeS003G037082P03LogK : Rat) * L2.lo)) = N3.frac (1205326256554843205035713694300872175133205235806062487481448965869205521617780331581604643066413408955928710833083158559510497512633697272652509144386535141086136818576573971) (1105263357879394125961681792923202492791716061322034313840256583379382447665742581291058684445748190359200838056976329576609708688432264744876497666310144000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (57986385384002297853823417882127681363706323640922575638681012339162908073687041317914457948878615682987627107558296177849378188326725515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2317905261503487150048792895392479954163132921433626905338721774347238658887107385839706302202769708908178755932864023524246203795363100874247236833897651109888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (11589526307517435750243964476962399770815664607168134526693608871736193294435536929198531511013848544540893779664320117621231018976815504371236184169488255549440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-17150127486573233743538013094799162094895040039455359456460548213691624043974192309501794573005165182153501840033790361352844687506104568 : Int) * 2317905261503487150048792895392479954163132921433626905338721774347238658887107385839706302202769708908178755932864023524246203795363100874247236833897651109888 + (69741129175570344296658219617905588111963022969922696674911640623711494117378847563109889773841007079918478457796497875932474111285713886867931894809 : Int) * 57986385384002297853823417882127681363706323640922575638681012339162908073687041317914457948878615682987627107558296177849378188326725515) * (11589526307517435750243964476962399770815664607168134526693608871736193294435536929198531511013848544540893779664320117621231018976815504371236184169488255549440 : Int) = (-3427733119532124593353212016919977563622169445931846857506427839216318606631231038161582996650805651872468659693286574345648106019929719702676467876510501444483 : Int) * 57986385384002297853823417882127681363706323640922575638681012339162908073687041317914457948878615682987627107558296177849378188326725515 * 2317905261503487150048792895392479954163132921433626905338721774347238658887107385839706302202769708908178755932864023524246203795363100874247236833897651109888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G037082P03LogY * q11EdgeS003G037082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G037082P03LogY) * q11EdgeS003G037082P03LogP6) / ((1 : Rat) - (q11EdgeS003G037082P03LogY ^ 2))))) = N3.frac (-3427733119532124593353212016919977563622169445931846857506427839216318606631231038161582996650805651872468659693286574345648106019929719702676467876510501444483) (11589526307517435750243964476962399770815664607168134526693608871736193294435536929198531511013848544540893779664320117621231018976815504371236184169488255549440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (11589526307517435750243964476962399770815664607168134526693608871736193294435536929198531511013848544540893779664320117621231018976815504371236184169488255549440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (817998176007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (3863175435839145250081321492320799923605221535722711508897869623912064431478512309732843837004616181513631259888106705873743672992271834790412061389829418516480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-3427733119532124593353212016919977563622169445931846857506427839216318606631231038161582996650805651872468659693286574345648106019929719702676467876510501444483 : Int) * 817998176007 + (1 : Int) * 11589526307517435750243964476962399770815664607168134526693608871736193294435536929198531511013848544540893779664320117621231018976815504371236184169488255549440) * (3863175435839145250081321492320799923605221535722711508897869623912064431478512309732843837004616181513631259888106705873743672992271834790412061389829418516480 : Int) = (-1142577706505985478896818018873845722873993809871024700695116283289374895343250601576131999524086514033867610347877802717297581646397292567055374636413011451521 : Int) * 11589526307517435750243964476962399770815664607168134526693608871736193294435536929198531511013848544540893779664320117621231018976815504371236184169488255549440 * 817998176007 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G037082P03LogY * q11EdgeS003G037082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G037082P03LogY) * q11EdgeS003G037082P03LogP6) / ((1 : Rat) - (q11EdgeS003G037082P03LogY ^ 2))))) + ((q11EdgeS003G037082P03LogUp - q11EdgeS003G037082P03LogDown) / q11EdgeS003G037082P03LogDown)) = N3.frac (-1142577706505985478896818018873845722873993809871024700695116283289374895343250601576131999524086514033867610347877802717297581646397292567055374636413011451521) (3863175435839145250081321492320799923605221535722711508897869623912064431478512309732843837004616181513631259888106705873743672992271834790412061389829418516480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G037082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (3863175435839145250081321492320799923605221535722711508897869623912064431478512309732843837004616181513631259888106705873743672992271834790412061389829418516480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (368421119293131375320560597641067497597238687107344771280085527793127482555247527097019561481916063453066946018992109858869902896144088248292165888770048000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1142577706505985478896818018873845722873993809871024700695116283289374895343250601576131999524086514033867610347877802717297581646397292567055374636413011451521 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 3863175435839145250081321492320799923605221535722711508897869623912064431478512309732843837004616181513631259888106705873743672992271834790412061389829418516480) * (368421119293131375320560597641067497597238687107344771280085527793127482555247527097019561481916063453066946018992109858869902896144088248292165888770048000000000000000000000 : Int) = (401775418874234903147281827387249338843170482629079995899054705100514955083555783654390162225678480417295837446084839775014715887624904024229008965802096423077514723939783503 : Int) * 3863175435839145250081321492320799923605221535722711508897869623912064431478512309732843837004616181513631259888106705873743672992271834790412061389829418516480 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G037082P03LogY * q11EdgeS003G037082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G037082P03LogY) * q11EdgeS003G037082P03LogP6) / ((1 : Rat) - (q11EdgeS003G037082P03LogY ^ 2))))) + ((q11EdgeS003G037082P03LogUp - q11EdgeS003G037082P03LogDown) / q11EdgeS003G037082P03LogDown)) + ((q11EdgeS003G037082P03LogK : Rat) * L2.hi)) = N3.frac (401775418874234903147281827387249338843170482629079995899054705100514955083555783654390162225678480417295837446084839775014715887624904024229008965802096423077514723939783503) (368421119293131375320560597641067497597238687107344771280085527793127482555247527097019561481916063453066946018992109858869902896144088248292165888770048000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1105263357879394125961681792923202492791716061322034313840256583379382447665742581291058684445748190359200838056976329576609708688432264744876497666310144000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1199053804595 : Int) * 1105263357879394125961681792923202492791716061322034313840256583379382447665742581291058684445748190359200838056976329576609708688432264744876497666310144000000000000000000000 ≤ (1205326256554843205035713694300872175133205235806062487481448965869205521617780331581604643066413408955928710833083158559510497512633697272652509144386535141086136818576573971 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1035644297421267245339523943721032222256115544599653693877663630680690338347159035941762833750288957966533339846397761596141104786920458367347347469932430020574842155482218496 rfl
  have hInt115 : (1205326256554843205035713694300872175133205235806062487481448965869205521617780331581604643066413408955928710833083158559510497512633697272652509144386535141086136818576573971 : Int) * 1099511627776 < ((1199053804595 : Int)+1) * 1105263357879394125961681792923202492791716061322034313840256583379382447665742581291058684445748190359200838056976329576609708688432264744876497666310144000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69619060458126880622157849202170270535600516722380619962592952698692109318583545349295850695459232392667498210578567980468603901511806377529150196377713979425157844517781503 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G037082P03LogY * q11EdgeS003G037082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G037082P03LogY) * q11EdgeS003G037082P03LogP6) / ((1 : Rat) - (q11EdgeS003G037082P03LogY ^ 2))))) + ((q11EdgeS003G037082P03LogK : Rat) * L2.lo))) = N3.frac (1199053804595) 1099511627776 := root129_rdn_cert (1199053804595 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (368421119293131375320560597641067497597238687107344771280085527793127482555247527097019561481916063453066946018992109858869902896144088248292165888770048000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1199053804664 : Int)-1) * 368421119293131375320560597641067497597238687107344771280085527793127482555247527097019561481916063453066946018992109858869902896144088248292165888770048000000000000000000000 < (401775418874234903147281827387249338843170482629079995899054705100514955083555783654390162225678480417295837446084839775014715887624904024229008965802096423077514723939783503 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 164083044845541648811291807876503557178524429222958480344910018095237314534328354729150715019438814375306036366950834793695351825862070441888435694131561543638635188561379327 rfl
  have hInt119 : (401775418874234903147281827387249338843170482629079995899054705100514955083555783654390162225678480417295837446084839775014715887624904024229008965802096423077514723939783503 : Int) * 1099511627776 ≤ (1199053804664 : Int) * 368421119293131375320560597641067497597238687107344771280085527793127482555247527097019561481916063453066946018992109858869902896144088248292165888770048000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 204338074447589726509268789764563940418714257884386290935175509697890168020919172367868846462477249077760909652041275065174551070282017806403730194638486456361364811438620672 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G037082P03LogY * q11EdgeS003G037082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G037082P03LogY) * q11EdgeS003G037082P03LogP6) / ((1 : Rat) - (q11EdgeS003G037082P03LogY ^ 2))))) + ((q11EdgeS003G037082P03LogUp - q11EdgeS003G037082P03LogDown) / q11EdgeS003G037082P03LogDown)) + ((q11EdgeS003G037082P03LogK : Rat) * L2.hi))) = N3.frac (1199053804664) 1099511627776 := root129_rup_cert (1199053804664 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G037082P03LogPositive.lo = N3.frac (1199053804595) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G037082P03LogPositive.hi = N3.frac (149881725583) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1199053804595 : Int) * 1099511627776 = (1199053804595 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G037082P03LogY * q11EdgeS003G037082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G037082P03LogY) * q11EdgeS003G037082P03LogP6) / ((1 : Rat) - (q11EdgeS003G037082P03LogY ^ 2))))) + ((q11EdgeS003G037082P03LogK : Rat) * L2.lo))) = q11EdgeS003G037082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1199053804664 : Int) * 137438953472 = (149881725583 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G037082P03LogY * q11EdgeS003G037082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G037082P03LogY) * q11EdgeS003G037082P03LogP6) / ((1 : Rat) - (q11EdgeS003G037082P03LogY ^ 2))))) + ((q11EdgeS003G037082P03LogUp - q11EdgeS003G037082P03LogDown) / q11EdgeS003G037082P03LogDown)) + ((q11EdgeS003G037082P03LogK : Rat) * L2.hi))) = q11EdgeS003G037082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G037082P03LogValue : QI := ⟨((1199053804595 : Rat) / 1099511627776), ((149881725583 : Rat) / 137438953472)⟩
theorem q11EdgeS003G037082P03LogValue_exact : logI q11EdgeS003G037082P03LogArgument = q11EdgeS003G037082P03LogValue := by
  refine q11LogI082_exact q11EdgeS003G037082P03LogArgument q11EdgeS003G037082P03LogK q11EdgeS003G037082P03LogPositive q11EdgeS003G037082P03LogValue q11EdgeS003G037082P03LogK_exact q11EdgeS003G037082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082P03LogArgument = N3.frac (5174058241165253216475183621764705212338961) (1738676615000846892914230582667812501562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1738676615000846892914230582667812501562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1738676615000846892914230582667812501562499 rfl
  have hInt7 : (0 : Int) * 1738676615000846892914230582667812501562500 < (5174058241165253216475183621764705212338961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5174058241165253216475183621764705212338960 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G037082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G037082P03LogPositive.lo = N3.frac (1199053804595) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G037082P03LogPositive.hi = N3.frac (149881725583) (137438953472) := rfl
  have hBridge11 : q11EdgeS003G037082P03LogValue.lo = N3.frac (1199053804595) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G037082P03LogValue.hi = N3.frac (149881725583) (137438953472) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1199053804595 : Int) * 1099511627776 = (1199053804595 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G037082P03LogPositive.lo = q11EdgeS003G037082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (149881725583 : Int) * 137438953472 = (149881725583 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS003G037082P03LogPositive.hi = q11EdgeS003G037082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G037082P03AtanMagnitude : Rat := ((2173579905943928269719 : Rat) / 670528622537500000000)
def q11EdgeS003G037082P03AtanReduced : Rat := ((670528622537500000000 : Rat) / 2173579905943928269719)
def q11EdgeS003G037082P03AtanRatio : Rat := ((508534584206071730281 : Rat) / 9364848246313213078876)
def q11EdgeS003G037082P03AtanDown : Rat := ((59706219871 : Rat) / 1099511627776)
def q11EdgeS003G037082P03AtanUp : Rat := ((1865819371 : Rat) / 34359738368)
def q11EdgeS003G037082P03AtanIndex : Nat := 1
theorem q11EdgeS003G037082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G037082P03AtanArgument = q11EdgeS003G037082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS003G037082P03AtanArgument = N3.frac (2173579905943928269719) (670528622537500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (670528622537500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 670528622537499999999 rfl
  have hInt5 : (0 : Int) * 670528622537500000000 ≤ (2173579905943928269719 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2173579905943928269719 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G037082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G037082P03AtanMagnitude = N3.frac (2173579905943928269719) (670528622537500000000) := rfl
  have hInt8 : (670528622537500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (670528622537500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2173579905943928269719 : Int) * 670528622537500000000 = (2173579905943928269719 : Int) * 670528622537500000000 := rfl
  have hBridge11 : q11EdgeS003G037082P03AtanArgument = q11EdgeS003G037082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G037082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS003G037082P03AtanMagnitude = q11EdgeS003G037082P03AtanReduced := by
  have hBridge1 : q11EdgeS003G037082P03AtanMagnitude = N3.frac (2173579905943928269719) (670528622537500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (670528622537500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 670528622537499999999 rfl
  have hInt5 : (1 : Int) * 670528622537500000000 < (2173579905943928269719 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1503051283406428269718 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G037082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (670528622537500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2173579905943928269719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2173579905943928269719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 670528622537500000000 * (2173579905943928269719 : Int) = (670528622537500000000 : Int) * 1 * (2173579905943928269719 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G037082P03AtanMagnitude) = N3.frac (670528622537500000000) (2173579905943928269719) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G037082P03AtanReduced = N3.frac (670528622537500000000) (2173579905943928269719) := rfl
  have hInt14 : (2173579905943928269719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2173579905943928269719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (670528622537500000000 : Int) * 2173579905943928269719 = (670528622537500000000 : Int) * 2173579905943928269719 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G037082P03AtanMagnitude) = q11EdgeS003G037082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G037082P03AtanIndex_exact : atIdx q11EdgeS003G037082P03AtanReduced = q11EdgeS003G037082P03AtanIndex := by
  have hBridge1 : q11EdgeS003G037082P03AtanReduced = N3.frac (670528622537500000000) (2173579905943928269719) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (2173579905943928269719 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2173579905943928269718 rfl
  have hInt12 : (1 : Int) * 2173579905943928269719 ≤ (670528622537500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3190649074356071730281 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G037082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (2173579905943928269719 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2173579905943928269718 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (670528622537500000000 : Int) * 8 < (3 : Int) * 2173579905943928269719 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1156510737531784809156 rfl
  have hBridge25 : q11EdgeS003G037082P03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G037082P03AtanIndex]
theorem q11EdgeS003G037082P03AtanRatio_exact : (q11EdgeS003G037082P03AtanReduced - (q11EdgeS003G037082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS003G037082P03AtanReduced * ((q11EdgeS003G037082P03AtanIndex : Rat) / 4)) = q11EdgeS003G037082P03AtanRatio := by
  have hBridge1 : q11EdgeS003G037082P03AtanReduced = N3.frac (670528622537500000000) (2173579905943928269719) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G037082P03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G037082P03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G037082P03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G037082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2173579905943928269719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8694319623775713078876 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((670528622537500000000 : Int) * 4 - (1 : Int) * 2173579905943928269719) * (8694319623775713078876 : Int) = (508534584206071730281 : Int) * 2173579905943928269719 * 4 := rfl
  have hBridge16 : (q11EdgeS003G037082P03AtanReduced - ((q11EdgeS003G037082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (508534584206071730281) (8694319623775713078876) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2173579905943928269719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2173579905943928269719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (670528622537500000000 : Int) * (1 : Int) * (2173579905943928269719 : Int) = (167632155634375000000 : Int) * 2173579905943928269719 * 4 := rfl
  have hBridge22 : (q11EdgeS003G037082P03AtanReduced * ((q11EdgeS003G037082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (167632155634375000000) (2173579905943928269719) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2173579905943928269719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2173579905943928269719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 2173579905943928269719 + (167632155634375000000 : Int) * 1) * (2173579905943928269719 : Int) = (2341212061578303269719 : Int) * 1 * 2173579905943928269719 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G037082P03AtanReduced * ((q11EdgeS003G037082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2341212061578303269719) (2173579905943928269719) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8694319623775713078876 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2173579905943928269719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9364848246313213078876 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2341212061578303269719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (508534584206071730281 : Int) * 2173579905943928269719 * (9364848246313213078876 : Int) = (508534584206071730281 : Int) * 8694319623775713078876 * (2341212061578303269719 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G037082P03AtanReduced - ((q11EdgeS003G037082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G037082P03AtanReduced * ((q11EdgeS003G037082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (508534584206071730281) (9364848246313213078876) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G037082P03AtanRatio = N3.frac (508534584206071730281) (9364848246313213078876) := rfl
  have hInt35 : (9364848246313213078876 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9364848246313213078876 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (508534584206071730281 : Int) * 9364848246313213078876 = (508534584206071730281 : Int) * 9364848246313213078876 := rfl
  have hBridge38 : ((q11EdgeS003G037082P03AtanReduced - ((q11EdgeS003G037082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G037082P03AtanReduced * ((q11EdgeS003G037082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G037082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G037082P03AtanDown_exact : rdn q11EdgeS003G037082P03AtanRatio = q11EdgeS003G037082P03AtanDown := by
  have hBridge1 : q11EdgeS003G037082P03AtanRatio = N3.frac (508534584206071730281) (9364848246313213078876) := rfl
  have hInt2 : 0 < (9364848246313213078876 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (59706219871 : Int) * 9364848246313213078876 ≤ (508534584206071730281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7883803564035818340060 rfl
  have hInt4 : (508534584206071730281 : Int) * 1099511627776 < ((59706219871 : Int)+1) * 9364848246313213078876 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1481044682277394738815 rfl
  have hBridge5 : (rdn q11EdgeS003G037082P03AtanRatio) = N3.frac (59706219871) 1099511627776 := root129_rdn_cert (59706219871 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G037082P03AtanDown = N3.frac (59706219871) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (59706219871 : Int) * 1099511627776 = (59706219871 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G037082P03AtanRatio) = q11EdgeS003G037082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G037082P03AtanUp_exact : rup q11EdgeS003G037082P03AtanRatio = q11EdgeS003G037082P03AtanUp := by
  have hBridge1 : q11EdgeS003G037082P03AtanRatio = N3.frac (508534584206071730281) (9364848246313213078876) := rfl
  have hInt2 : 0 < (9364848246313213078876 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((59706219872 : Int)-1) * 9364848246313213078876 < (508534584206071730281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7883803564035818340059 rfl
  have hInt4 : (508534584206071730281 : Int) * 1099511627776 ≤ (59706219872 : Int) * 9364848246313213078876 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1481044682277394738816 rfl
  have hBridge5 : (rup q11EdgeS003G037082P03AtanRatio) = N3.frac (59706219872) 1099511627776 := root129_rup_cert (59706219872 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G037082P03AtanUp = N3.frac (1865819371) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (59706219872 : Int) * 34359738368 = (1865819371 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G037082P03AtanRatio) = q11EdgeS003G037082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G037082P03AtanH0 : Rat := ((8938716680847163236894724222447692795008499193882906887082958216599373940677490776365840637504485831802792053274243176191493 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G037082P03AtanH1 : Rat := ((2462709328670464650802884208063302183097552295436251773403642630636022187265705349006283649308305467 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G037082P03AtanH2 : Rat := ((1221851962039036920242624950535632928184018315613440518100887257951519484293 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G037082P03AtanH3 : Rat := ((144357622093984068062104517374906908932315407695295 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G037082P03AtanH4 : Rat := ((13266100521539363164458167 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G037082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G037082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G037082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G037082P03AtanP1 : Rat := ((3564832691284195256641 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G037082P03AtanP2 : Rat := ((12708032116848518564082710245759243854602881 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G037082P03AtanP3 : Rat := ((45302008332031093321012259145403335251373589500739738854932982721 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G037082P03AtanP4 : Rat := ((161494080282853439783490555520454431870264374703472869268800116561183930704250213500161 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G037082P03AtanP5 : Rat := ((575699376841190320493974885600125215807885920345929149186360782217746268978626195294403015858408298289819201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G037082P03AtanP6 : Rat := ((2052271958915414601999134795753021757512717905456047909073716785822773958837475751311439128776343580611991619454539140225684563841 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G037082P03AtanH6_exact : hsum (-q11EdgeS003G037082P03AtanDown ^ 2) 6 0 = q11EdgeS003G037082P03AtanH6 := by
  have hBridge1 : q11EdgeS003G037082P03AtanDown = N3.frac (59706219871) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59706219871 : Int) * (59706219871 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3564832691284195256641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G037082P03AtanDown * q11EdgeS003G037082P03AtanDown) = N3.frac (3564832691284195256641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P03AtanDown ^ 2) = (q11EdgeS003G037082P03AtanDown * q11EdgeS003G037082P03AtanDown) := pow_two q11EdgeS003G037082P03AtanDown
  have hBridge8 : (q11EdgeS003G037082P03AtanDown ^ 2) = N3.frac (3564832691284195256641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082P03AtanDown ^ 2)) = N3.frac (-3564832691284195256641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3564832691284195256641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G037082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G037082P03AtanH5_exact : hsum (-q11EdgeS003G037082P03AtanDown ^ 2) 5 1 = q11EdgeS003G037082P03AtanH5 := by
  have hBridge1 : q11EdgeS003G037082P03AtanDown = N3.frac (59706219871) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59706219871 : Int) * (59706219871 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3564832691284195256641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G037082P03AtanDown * q11EdgeS003G037082P03AtanDown) = N3.frac (3564832691284195256641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P03AtanDown ^ 2) = (q11EdgeS003G037082P03AtanDown * q11EdgeS003G037082P03AtanDown) := pow_two q11EdgeS003G037082P03AtanDown
  have hBridge8 : (q11EdgeS003G037082P03AtanDown ^ 2) = N3.frac (3564832691284195256641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082P03AtanDown ^ 2)) = N3.frac (-3564832691284195256641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3564832691284195256641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G037082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3564832691284195256641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G037082P03AtanDown ^ 2)) * q11EdgeS003G037082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G037082P03AtanDown ^ 2)) * q11EdgeS003G037082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G037082P03AtanDown ^ 2)) * q11EdgeS003G037082P03AtanH6)) = q11EdgeS003G037082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G037082P03AtanDown ^ 2) 5 0 q11EdgeS003G037082P03AtanH6 q11EdgeS003G037082P03AtanH5 q11EdgeS003G037082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_12765e7e17941183 : q11EdgeS003G037082P03AtanH4 = N3.frac (13266100521539363164458167) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G037082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P03AtanH4_exact : hsum (-q11EdgeS003G037082P03AtanDown ^ 2) 4 2 = q11EdgeS003G037082P03AtanH4 := by
  have hBridge1 : q11EdgeS003G037082P03AtanDown = N3.frac (59706219871) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59706219871 : Int) * (59706219871 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3564832691284195256641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G037082P03AtanDown * q11EdgeS003G037082P03AtanDown) = N3.frac (3564832691284195256641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P03AtanDown ^ 2) = (q11EdgeS003G037082P03AtanDown * q11EdgeS003G037082P03AtanDown) := pow_two q11EdgeS003G037082P03AtanDown
  have hBridge8 : (q11EdgeS003G037082P03AtanDown ^ 2) = N3.frac (3564832691284195256641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082P03AtanDown ^ 2)) = N3.frac (-3564832691284195256641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3564832691284195256641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082P03AtanH4 = N3.frac (13266100521539363164458167) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_12765e7e17941183
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G037082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3564832691284195256641 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3564832691284195256641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G037082P03AtanDown ^ 2)) * q11EdgeS003G037082P03AtanH5) = N3.frac (-3564832691284195256641) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3564832691284195256641 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13266100521539363164458167 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G037082P03AtanDown ^ 2)) * q11EdgeS003G037082P03AtanH5)) = N3.frac (13266100521539363164458167) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13266100521539363164458167 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13266100521539363164458167 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G037082P03AtanDown ^ 2)) * q11EdgeS003G037082P03AtanH5)) = q11EdgeS003G037082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G037082P03AtanDown ^ 2) 4 1 q11EdgeS003G037082P03AtanH5 q11EdgeS003G037082P03AtanH4 q11EdgeS003G037082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_bd92988f88479eae : q11EdgeS003G037082P03AtanH3 = N3.frac (144357622093984068062104517374906908932315407695295) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G037082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P03AtanH3_exact : hsum (-q11EdgeS003G037082P03AtanDown ^ 2) 3 3 = q11EdgeS003G037082P03AtanH3 := by
  have hBridge1 : q11EdgeS003G037082P03AtanDown = N3.frac (59706219871) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59706219871 : Int) * (59706219871 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3564832691284195256641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G037082P03AtanDown * q11EdgeS003G037082P03AtanDown) = N3.frac (3564832691284195256641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P03AtanDown ^ 2) = (q11EdgeS003G037082P03AtanDown * q11EdgeS003G037082P03AtanDown) := pow_two q11EdgeS003G037082P03AtanDown
  have hBridge8 : (q11EdgeS003G037082P03AtanDown ^ 2) = N3.frac (3564832691284195256641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082P03AtanDown ^ 2)) = N3.frac (-3564832691284195256641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3564832691284195256641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082P03AtanH3 = N3.frac (144357622093984068062104517374906908932315407695295) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bd92988f88479eae
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G037082P03AtanH4 = N3.frac (13266100521539363164458167) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_12765e7e17941183
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3564832691284195256641 : Int) * (13266100521539363164458167 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-47291428825045834294325866286444287660273437047 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G037082P03AtanDown ^ 2)) * q11EdgeS003G037082P03AtanH4) = N3.frac (-47291428825045834294325866286444287660273437047) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-47291428825045834294325866286444287660273437047 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144357622093984068062104517374906908932315407695295 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G037082P03AtanDown ^ 2)) * q11EdgeS003G037082P03AtanH4)) = N3.frac (144357622093984068062104517374906908932315407695295) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144357622093984068062104517374906908932315407695295 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144357622093984068062104517374906908932315407695295 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G037082P03AtanDown ^ 2)) * q11EdgeS003G037082P03AtanH4)) = q11EdgeS003G037082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G037082P03AtanDown ^ 2) 3 2 q11EdgeS003G037082P03AtanH4 q11EdgeS003G037082P03AtanH3 q11EdgeS003G037082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a566e737351019db : q11EdgeS003G037082P03AtanH2 = N3.frac (1221851962039036920242624950535632928184018315613440518100887257951519484293) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G037082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P03AtanH2_exact : hsum (-q11EdgeS003G037082P03AtanDown ^ 2) 2 4 = q11EdgeS003G037082P03AtanH2 := by
  have hBridge1 : q11EdgeS003G037082P03AtanDown = N3.frac (59706219871) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59706219871 : Int) * (59706219871 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3564832691284195256641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G037082P03AtanDown * q11EdgeS003G037082P03AtanDown) = N3.frac (3564832691284195256641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P03AtanDown ^ 2) = (q11EdgeS003G037082P03AtanDown * q11EdgeS003G037082P03AtanDown) := pow_two q11EdgeS003G037082P03AtanDown
  have hBridge8 : (q11EdgeS003G037082P03AtanDown ^ 2) = N3.frac (3564832691284195256641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082P03AtanDown ^ 2)) = N3.frac (-3564832691284195256641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3564832691284195256641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082P03AtanH2 = N3.frac (1221851962039036920242624950535632928184018315613440518100887257951519484293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a566e737351019db
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G037082P03AtanH3 = N3.frac (144357622093984068062104517374906908932315407695295) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bd92988f88479eae
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3564832691284195256641 : Int) * (144357622093984068062104517374906908932315407695295 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-514610770476684031720043495841920656885604984272683975477167908853204095 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G037082P03AtanDown ^ 2)) * q11EdgeS003G037082P03AtanH3) = N3.frac (-514610770476684031720043495841920656885604984272683975477167908853204095) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-514610770476684031720043495841920656885604984272683975477167908853204095 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1221851962039036920242624950535632928184018315613440518100887257951519484293 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G037082P03AtanDown ^ 2)) * q11EdgeS003G037082P03AtanH3)) = N3.frac (1221851962039036920242624950535632928184018315613440518100887257951519484293) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1221851962039036920242624950535632928184018315613440518100887257951519484293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1221851962039036920242624950535632928184018315613440518100887257951519484293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G037082P03AtanDown ^ 2)) * q11EdgeS003G037082P03AtanH3)) = q11EdgeS003G037082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G037082P03AtanDown ^ 2) 2 3 q11EdgeS003G037082P03AtanH3 q11EdgeS003G037082P03AtanH2 q11EdgeS003G037082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_dcd82e2a8ea5e315 : q11EdgeS003G037082P03AtanH1 = N3.frac (2462709328670464650802884208063302183097552295436251773403642630636022187265705349006283649308305467) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G037082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P03AtanH1_exact : hsum (-q11EdgeS003G037082P03AtanDown ^ 2) 1 5 = q11EdgeS003G037082P03AtanH1 := by
  have hBridge1 : q11EdgeS003G037082P03AtanDown = N3.frac (59706219871) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59706219871 : Int) * (59706219871 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3564832691284195256641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G037082P03AtanDown * q11EdgeS003G037082P03AtanDown) = N3.frac (3564832691284195256641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P03AtanDown ^ 2) = (q11EdgeS003G037082P03AtanDown * q11EdgeS003G037082P03AtanDown) := pow_two q11EdgeS003G037082P03AtanDown
  have hBridge8 : (q11EdgeS003G037082P03AtanDown ^ 2) = N3.frac (3564832691284195256641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082P03AtanDown ^ 2)) = N3.frac (-3564832691284195256641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3564832691284195256641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082P03AtanH1 = N3.frac (2462709328670464650802884208063302183097552295436251773403642630636022187265705349006283649308305467) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_dcd82e2a8ea5e315
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G037082P03AtanH2 = N3.frac (1221851962039036920242624950535632928184018315613440518100887257951519484293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a566e737351019db
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3564832691284195256641 : Int) * (1221851962039036920242624950535632928184018315613440518100887257951519484293 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-4355697818186494363365862562530509268571427885682175885190426398641596010934486270237561103439813 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G037082P03AtanDown ^ 2)) * q11EdgeS003G037082P03AtanH2) = N3.frac (-4355697818186494363365862562530509268571427885682175885190426398641596010934486270237561103439813) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-4355697818186494363365862562530509268571427885682175885190426398641596010934486270237561103439813 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2462709328670464650802884208063302183097552295436251773403642630636022187265705349006283649308305467 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G037082P03AtanDown ^ 2)) * q11EdgeS003G037082P03AtanH2)) = N3.frac (2462709328670464650802884208063302183097552295436251773403642630636022187265705349006283649308305467) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2462709328670464650802884208063302183097552295436251773403642630636022187265705349006283649308305467 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2462709328670464650802884208063302183097552295436251773403642630636022187265705349006283649308305467 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G037082P03AtanDown ^ 2)) * q11EdgeS003G037082P03AtanH2)) = q11EdgeS003G037082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G037082P03AtanDown ^ 2) 1 4 q11EdgeS003G037082P03AtanH2 q11EdgeS003G037082P03AtanH1 q11EdgeS003G037082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c5d8268d41fc1c22 : q11EdgeS003G037082P03AtanH0 = N3.frac (8938716680847163236894724222447692795008499193882906887082958216599373940677490776365840637504485831802792053274243176191493) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G037082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P03AtanH0_exact : hsum (-q11EdgeS003G037082P03AtanDown ^ 2) 0 6 = q11EdgeS003G037082P03AtanH0 := by
  have hBridge1 : q11EdgeS003G037082P03AtanDown = N3.frac (59706219871) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59706219871 : Int) * (59706219871 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3564832691284195256641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G037082P03AtanDown * q11EdgeS003G037082P03AtanDown) = N3.frac (3564832691284195256641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P03AtanDown ^ 2) = (q11EdgeS003G037082P03AtanDown * q11EdgeS003G037082P03AtanDown) := pow_two q11EdgeS003G037082P03AtanDown
  have hBridge8 : (q11EdgeS003G037082P03AtanDown ^ 2) = N3.frac (3564832691284195256641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082P03AtanDown ^ 2)) = N3.frac (-3564832691284195256641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3564832691284195256641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082P03AtanH0 = N3.frac (8938716680847163236894724222447692795008499193882906887082958216599373940677490776365840637504485831802792053274243176191493) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c5d8268d41fc1c22
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G037082P03AtanH1 = N3.frac (2462709328670464650802884208063302183097552295436251773403642630636022187265705349006283649308305467) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_dcd82e2a8ea5e315
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3564832691284195256641 : Int) * (2462709328670464650802884208063302183097552295436251773403642630636022187265705349006283649308305467 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-8779146723975026263035708542743349543931378270352584875276453813970069610863963025880511611191754122612437611326888356347 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G037082P03AtanDown ^ 2)) * q11EdgeS003G037082P03AtanH1) = N3.frac (-8779146723975026263035708542743349543931378270352584875276453813970069610863963025880511611191754122612437611326888356347) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-8779146723975026263035708542743349543931378270352584875276453813970069610863963025880511611191754122612437611326888356347 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8938716680847163236894724222447692795008499193882906887082958216599373940677490776365840637504485831802792053274243176191493 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G037082P03AtanDown ^ 2)) * q11EdgeS003G037082P03AtanH1)) = N3.frac (8938716680847163236894724222447692795008499193882906887082958216599373940677490776365840637504485831802792053274243176191493) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8938716680847163236894724222447692795008499193882906887082958216599373940677490776365840637504485831802792053274243176191493 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8938716680847163236894724222447692795008499193882906887082958216599373940677490776365840637504485831802792053274243176191493 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G037082P03AtanDown ^ 2)) * q11EdgeS003G037082P03AtanH1)) = q11EdgeS003G037082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G037082P03AtanDown ^ 2) 0 5 q11EdgeS003G037082P03AtanH1 q11EdgeS003G037082P03AtanH0 q11EdgeS003G037082P03AtanH1_exact hBridge33
theorem q11EdgeS003G037082P03AtanP0_exact : (q11EdgeS003G037082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G037082P03AtanP0 := by
  have hBridge1 : q11EdgeS003G037082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G037082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8908c1c2a5058d15 : q11EdgeS003G037082P03AtanP1 = N3.frac (3564832691284195256641) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G037082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P03AtanP1_exact : (q11EdgeS003G037082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G037082P03AtanP1 := by
  have hBridge1 : q11EdgeS003G037082P03AtanP1 = N3.frac (3564832691284195256641) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8908c1c2a5058d15
  have hBridge2 : q11EdgeS003G037082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G037082P03AtanDown = N3.frac (59706219871) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59706219871 : Int) * (59706219871 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3564832691284195256641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G037082P03AtanDown * q11EdgeS003G037082P03AtanDown) = N3.frac (3564832691284195256641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P03AtanDown ^ 2) = (q11EdgeS003G037082P03AtanDown * q11EdgeS003G037082P03AtanDown) := pow_two q11EdgeS003G037082P03AtanDown
  have hBridge10 : (q11EdgeS003G037082P03AtanDown ^ 2) = N3.frac (3564832691284195256641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3564832691284195256641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3564832691284195256641 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082P03AtanP0 * (q11EdgeS003G037082P03AtanDown ^ 2)) = N3.frac (3564832691284195256641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3564832691284195256641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3564832691284195256641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G037082P03AtanP0 * (q11EdgeS003G037082P03AtanDown ^ 2)) = q11EdgeS003G037082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P03AtanDown ^ 2) 0 q11EdgeS003G037082P03AtanP0 q11EdgeS003G037082P03AtanP1 q11EdgeS003G037082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_cef28931c5aed39a : q11EdgeS003G037082P03AtanP2 = N3.frac (12708032116848518564082710245759243854602881) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G037082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P03AtanP2_exact : (q11EdgeS003G037082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G037082P03AtanP2 := by
  have hBridge1 : q11EdgeS003G037082P03AtanP2 = N3.frac (12708032116848518564082710245759243854602881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cef28931c5aed39a
  have hBridge2 : q11EdgeS003G037082P03AtanP1 = N3.frac (3564832691284195256641) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8908c1c2a5058d15
  have hBridge3 : q11EdgeS003G037082P03AtanDown = N3.frac (59706219871) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59706219871 : Int) * (59706219871 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3564832691284195256641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G037082P03AtanDown * q11EdgeS003G037082P03AtanDown) = N3.frac (3564832691284195256641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P03AtanDown ^ 2) = (q11EdgeS003G037082P03AtanDown * q11EdgeS003G037082P03AtanDown) := pow_two q11EdgeS003G037082P03AtanDown
  have hBridge10 : (q11EdgeS003G037082P03AtanDown ^ 2) = N3.frac (3564832691284195256641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3564832691284195256641 : Int) * (3564832691284195256641 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (12708032116848518564082710245759243854602881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082P03AtanP1 * (q11EdgeS003G037082P03AtanDown ^ 2)) = N3.frac (12708032116848518564082710245759243854602881) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12708032116848518564082710245759243854602881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (12708032116848518564082710245759243854602881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G037082P03AtanP1 * (q11EdgeS003G037082P03AtanDown ^ 2)) = q11EdgeS003G037082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P03AtanDown ^ 2) 1 q11EdgeS003G037082P03AtanP1 q11EdgeS003G037082P03AtanP2 q11EdgeS003G037082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ad1d910a5bb8205c : q11EdgeS003G037082P03AtanP3 = N3.frac (45302008332031093321012259145403335251373589500739738854932982721) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G037082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P03AtanP3_exact : (q11EdgeS003G037082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G037082P03AtanP3 := by
  have hBridge1 : q11EdgeS003G037082P03AtanP3 = N3.frac (45302008332031093321012259145403335251373589500739738854932982721) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ad1d910a5bb8205c
  have hBridge2 : q11EdgeS003G037082P03AtanP2 = N3.frac (12708032116848518564082710245759243854602881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cef28931c5aed39a
  have hBridge3 : q11EdgeS003G037082P03AtanDown = N3.frac (59706219871) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59706219871 : Int) * (59706219871 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3564832691284195256641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G037082P03AtanDown * q11EdgeS003G037082P03AtanDown) = N3.frac (3564832691284195256641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P03AtanDown ^ 2) = (q11EdgeS003G037082P03AtanDown * q11EdgeS003G037082P03AtanDown) := pow_two q11EdgeS003G037082P03AtanDown
  have hBridge10 : (q11EdgeS003G037082P03AtanDown ^ 2) = N3.frac (3564832691284195256641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12708032116848518564082710245759243854602881 : Int) * (3564832691284195256641 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (45302008332031093321012259145403335251373589500739738854932982721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082P03AtanP2 * (q11EdgeS003G037082P03AtanDown ^ 2)) = N3.frac (45302008332031093321012259145403335251373589500739738854932982721) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (45302008332031093321012259145403335251373589500739738854932982721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (45302008332031093321012259145403335251373589500739738854932982721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G037082P03AtanP2 * (q11EdgeS003G037082P03AtanDown ^ 2)) = q11EdgeS003G037082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P03AtanDown ^ 2) 2 q11EdgeS003G037082P03AtanP2 q11EdgeS003G037082P03AtanP3 q11EdgeS003G037082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d10fa31cabca0666 : q11EdgeS003G037082P03AtanP4 = N3.frac (161494080282853439783490555520454431870264374703472869268800116561183930704250213500161) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G037082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P03AtanP4_exact : (q11EdgeS003G037082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G037082P03AtanP4 := by
  have hBridge1 : q11EdgeS003G037082P03AtanP4 = N3.frac (161494080282853439783490555520454431870264374703472869268800116561183930704250213500161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d10fa31cabca0666
  have hBridge2 : q11EdgeS003G037082P03AtanP3 = N3.frac (45302008332031093321012259145403335251373589500739738854932982721) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ad1d910a5bb8205c
  have hBridge3 : q11EdgeS003G037082P03AtanDown = N3.frac (59706219871) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59706219871 : Int) * (59706219871 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3564832691284195256641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G037082P03AtanDown * q11EdgeS003G037082P03AtanDown) = N3.frac (3564832691284195256641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P03AtanDown ^ 2) = (q11EdgeS003G037082P03AtanDown * q11EdgeS003G037082P03AtanDown) := pow_two q11EdgeS003G037082P03AtanDown
  have hBridge10 : (q11EdgeS003G037082P03AtanDown ^ 2) = N3.frac (3564832691284195256641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (45302008332031093321012259145403335251373589500739738854932982721 : Int) * (3564832691284195256641 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (161494080282853439783490555520454431870264374703472869268800116561183930704250213500161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082P03AtanP3 * (q11EdgeS003G037082P03AtanDown ^ 2)) = N3.frac (161494080282853439783490555520454431870264374703472869268800116561183930704250213500161) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (161494080282853439783490555520454431870264374703472869268800116561183930704250213500161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (161494080282853439783490555520454431870264374703472869268800116561183930704250213500161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G037082P03AtanP3 * (q11EdgeS003G037082P03AtanDown ^ 2)) = q11EdgeS003G037082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P03AtanDown ^ 2) 3 q11EdgeS003G037082P03AtanP3 q11EdgeS003G037082P03AtanP4 q11EdgeS003G037082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d0dcb604367e9662 : q11EdgeS003G037082P03AtanP5 = N3.frac (575699376841190320493974885600125215807885920345929149186360782217746268978626195294403015858408298289819201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G037082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P03AtanP5_exact : (q11EdgeS003G037082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G037082P03AtanP5 := by
  have hBridge1 : q11EdgeS003G037082P03AtanP5 = N3.frac (575699376841190320493974885600125215807885920345929149186360782217746268978626195294403015858408298289819201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d0dcb604367e9662
  have hBridge2 : q11EdgeS003G037082P03AtanP4 = N3.frac (161494080282853439783490555520454431870264374703472869268800116561183930704250213500161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d10fa31cabca0666
  have hBridge3 : q11EdgeS003G037082P03AtanDown = N3.frac (59706219871) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59706219871 : Int) * (59706219871 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3564832691284195256641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G037082P03AtanDown * q11EdgeS003G037082P03AtanDown) = N3.frac (3564832691284195256641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P03AtanDown ^ 2) = (q11EdgeS003G037082P03AtanDown * q11EdgeS003G037082P03AtanDown) := pow_two q11EdgeS003G037082P03AtanDown
  have hBridge10 : (q11EdgeS003G037082P03AtanDown ^ 2) = N3.frac (3564832691284195256641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (161494080282853439783490555520454431870264374703472869268800116561183930704250213500161 : Int) * (3564832691284195256641 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (575699376841190320493974885600125215807885920345929149186360782217746268978626195294403015858408298289819201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082P03AtanP4 * (q11EdgeS003G037082P03AtanDown ^ 2)) = N3.frac (575699376841190320493974885600125215807885920345929149186360782217746268978626195294403015858408298289819201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (575699376841190320493974885600125215807885920345929149186360782217746268978626195294403015858408298289819201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (575699376841190320493974885600125215807885920345929149186360782217746268978626195294403015858408298289819201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G037082P03AtanP4 * (q11EdgeS003G037082P03AtanDown ^ 2)) = q11EdgeS003G037082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P03AtanDown ^ 2) 4 q11EdgeS003G037082P03AtanP4 q11EdgeS003G037082P03AtanP5 q11EdgeS003G037082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_36ceb4ffa2915dbd : q11EdgeS003G037082P03AtanP6 = N3.frac (2052271958915414601999134795753021757512717905456047909073716785822773958837475751311439128776343580611991619454539140225684563841) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G037082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P03AtanP6_exact : (q11EdgeS003G037082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G037082P03AtanP6 := by
  have hBridge1 : q11EdgeS003G037082P03AtanP6 = N3.frac (2052271958915414601999134795753021757512717905456047909073716785822773958837475751311439128776343580611991619454539140225684563841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_36ceb4ffa2915dbd
  have hBridge2 : q11EdgeS003G037082P03AtanP5 = N3.frac (575699376841190320493974885600125215807885920345929149186360782217746268978626195294403015858408298289819201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d0dcb604367e9662
  have hBridge3 : q11EdgeS003G037082P03AtanDown = N3.frac (59706219871) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59706219871 : Int) * (59706219871 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3564832691284195256641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G037082P03AtanDown * q11EdgeS003G037082P03AtanDown) = N3.frac (3564832691284195256641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P03AtanDown ^ 2) = (q11EdgeS003G037082P03AtanDown * q11EdgeS003G037082P03AtanDown) := pow_two q11EdgeS003G037082P03AtanDown
  have hBridge10 : (q11EdgeS003G037082P03AtanDown ^ 2) = N3.frac (3564832691284195256641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (575699376841190320493974885600125215807885920345929149186360782217746268978626195294403015858408298289819201 : Int) * (3564832691284195256641 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2052271958915414601999134795753021757512717905456047909073716785822773958837475751311439128776343580611991619454539140225684563841 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082P03AtanP5 * (q11EdgeS003G037082P03AtanDown ^ 2)) = N3.frac (2052271958915414601999134795753021757512717905456047909073716785822773958837475751311439128776343580611991619454539140225684563841) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2052271958915414601999134795753021757512717905456047909073716785822773958837475751311439128776343580611991619454539140225684563841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2052271958915414601999134795753021757512717905456047909073716785822773958837475751311439128776343580611991619454539140225684563841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G037082P03AtanP5 * (q11EdgeS003G037082P03AtanDown ^ 2)) = q11EdgeS003G037082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P03AtanDown ^ 2) 5 q11EdgeS003G037082P03AtanP5 q11EdgeS003G037082P03AtanP6 q11EdgeS003G037082P03AtanP5_exact hBridge19
def q11EdgeS003G037082P03AtanSeries : QI := ⟨((8387600821823291337668952751433393550211217205681784818079824241632680698591714907232419949761010894329917038217259418511208986451839420389382789214909263841449 : Rat) / (45045 * 2 ^ 520)), ((8387600821963911350274404263150924419751437372210627303655354566887823235883531782527002636719505266394101489718811164314334434389344591813716622184203336480599 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G037082P03AtanShifted : QI := ⟨((4412111394416582782496312915070429273384981265824057948400794945172430729509691831183496621040431536865963478773645232720420114167630517266227157813111043100464700861372034649 : Rat) / (4295825958251953125 * 2 ^ 520)), ((4412111394429993351965257113899900306877220253558229228598647274269234178135064763790536595220142095655411754388874550026183145200587062778866775057711463943559278374530191783 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G037082P03AtanPositive : QI := ⟨((18749261584030503578007711513965498150052212560373697329289135052403382976049636888818069352479745255831265071608978544384046070259145032628236996920903480199925641357615820377 : Rat) / (4295825958251953125 * 2 ^ 520)), ((18749261584043914147550380652761310038811823613054668211392786701982191351396147251263054500088980097283071797878618038069239946635364549840181709826058604808063810633405698471 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G037082P03AtanValue : QI := ⟨((349526075119 : Rat) / 274877906944), ((699052150239 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_83a63192e37ad1a7 : q11EdgeS003G037082P03AtanSeries.lo = N3.frac (8387600821823291337668952751433393550211217205681784818079824241632680698591714907232419949761010894329917038217259418511208986451839420389382789214909263841449) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G037082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c107db3318a61fea : q11EdgeS003G037082P03AtanSeries.hi = N3.frac (8387600821963911350274404263150924419751437372210627303655354566887823235883531782527002636719505266394101489718811164314334434389344591813716622184203336480599) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G037082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P03AtanSeries_exact : atser q11EdgeS003G037082P03AtanRatio = q11EdgeS003G037082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G037082P03AtanRatio q11EdgeS003G037082P03AtanDown q11EdgeS003G037082P03AtanUp q11EdgeS003G037082P03AtanH0 q11EdgeS003G037082P03AtanP6 q11EdgeS003G037082P03AtanSeries
    q11EdgeS003G037082P03AtanDown_exact q11EdgeS003G037082P03AtanUp_exact q11EdgeS003G037082P03AtanH0_exact q11EdgeS003G037082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082P03AtanDown = N3.frac (59706219871) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G037082P03AtanUp = N3.frac (1865819371) (34359738368) := rfl
  have hBridge6 : q11EdgeS003G037082P03AtanH0 = N3.frac (8938716680847163236894724222447692795008499193882906887082958216599373940677490776365840637504485831802792053274243176191493) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c5d8268d41fc1c22
  have hBridge7 : q11EdgeS003G037082P03AtanP6 = N3.frac (2052271958915414601999134795753021757512717905456047909073716785822773958837475751311439128776343580611991619454539140225684563841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_36ceb4ffa2915dbd
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (59706219871 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59706219871 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G037082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (59706219871 : Int) * (8938716680847163236894724222447692795008499193882906887082958216599373940677490776365840637504485831802792053274243176191493 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (533696983511236062768664463705371459815439984183699096828795273097388262423037974994273371436589639822421826644483508538810673457757403 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G037082P03AtanDown * q11EdgeS003G037082P03AtanH0) = N3.frac (533696983511236062768664463705371459815439984183699096828795273097388262423037974994273371436589639822421826644483508538810673457757403) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (59706219871 : Int) * (2052271958915414601999134795753021757512717905456047909073716785822773958837475751311439128776343580611991619454539140225684563841 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (122533400814091622918084298266996594066701181341957386985865150361517957625483430762431701220153053007458984370362074995290023130181482284511 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G037082P03AtanDown * q11EdgeS003G037082P03AtanP6) = N3.frac (122533400814091622918084298266996594066701181341957386985865150361517957625483430762431701220153053007458984370362074995290023130181482284511) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (122533400814091622918084298266996594066701181341957386985865150361517957625483430762431701220153053007458984370362074995290023130181482284511 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (122533400814091622918084298266996594066701181341957386985865150361517957625483430762431701220153053007458984370362074995290023130181482284511 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G037082P03AtanDown * q11EdgeS003G037082P03AtanP6) / (13 : Rat)) = N3.frac (122533400814091622918084298266996594066701181341957386985865150361517957625483430762431701220153053007458984370362074995290023130181482284511) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((533696983511236062768664463705371459815439984183699096828795273097388262423037974994273371436589639822421826644483508538810673457757403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (122533400814091622918084298266996594066701181341957386985865150361517957625483430762431701220153053007458984370362074995290023130181482284511 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8387600821823291337668952751433393550211217205681784818079824241632680698591714907232419949761010894329917038217259418511208986451839420389382789214909263841449 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G037082P03AtanDown * q11EdgeS003G037082P03AtanH0) - ((q11EdgeS003G037082P03AtanDown * q11EdgeS003G037082P03AtanP6) / (13 : Rat))) = N3.frac (8387600821823291337668952751433393550211217205681784818079824241632680698591714907232419949761010894329917038217259418511208986451839420389382789214909263841449) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((533696983511236062768664463705371459815439984183699096828795273097388262423037974994273371436589639822421826644483508538810673457757403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (122533400814091622918084298266996594066701181341957386985865150361517957625483430762431701220153053007458984370362074995290023130181482284511 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8387600821823292186825420393088340372535404195968181700319010941397372510637206912551866294361186077981606493877916760201970673061019137749243081372581495502679 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G037082P03AtanDown * q11EdgeS003G037082P03AtanH0) + ((q11EdgeS003G037082P03AtanDown * q11EdgeS003G037082P03AtanP6) / (13 : Rat))) = N3.frac (8387600821823292186825420393088340372535404195968181700319010941397372510637206912551866294361186077981606493877916760201970673061019137749243081372581495502679) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1865819371 : Int) * 1099511627776 - (59706219871 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G037082P03AtanUp - q11EdgeS003G037082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((8387600821823292186825420393088340372535404195968181700319010941397372510637206912551866294361186077981606493877916760201970673061019137749243081372581495502679 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8387600821963911350274404263150924419751437372210627303655354566887823235883531782527002636719505266394101489718811164314334434389344591813716622184203336480599 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G037082P03AtanDown * q11EdgeS003G037082P03AtanH0) + ((q11EdgeS003G037082P03AtanDown * q11EdgeS003G037082P03AtanP6) / (13 : Rat))) + (q11EdgeS003G037082P03AtanUp - q11EdgeS003G037082P03AtanDown)) = N3.frac (8387600821963911350274404263150924419751437372210627303655354566887823235883531782527002636719505266394101489718811164314334434389344591813716622184203336480599) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G037082P03AtanSeries.lo = N3.frac (8387600821823291337668952751433393550211217205681784818079824241632680698591714907232419949761010894329917038217259418511208986451839420389382789214909263841449) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_83a63192e37ad1a7
  have hBridge52 : q11EdgeS003G037082P03AtanSeries.hi = N3.frac (8387600821963911350274404263150924419751437372210627303655354566887823235883531782527002636719505266394101489718811164314334434389344591813716622184203336480599) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c107db3318a61fea
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (8387600821823291337668952751433393550211217205681784818079824241632680698591714907232419949761010894329917038217259418511208986451839420389382789214909263841449 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (8387600821823291337668952751433393550211217205681784818079824241632680698591714907232419949761010894329917038217259418511208986451839420389382789214909263841449 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G037082P03AtanDown * q11EdgeS003G037082P03AtanH0) - ((q11EdgeS003G037082P03AtanDown * q11EdgeS003G037082P03AtanP6) / (13 : Rat))) = q11EdgeS003G037082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (8387600821963911350274404263150924419751437372210627303655354566887823235883531782527002636719505266394101489718811164314334434389344591813716622184203336480599 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (8387600821963911350274404263150924419751437372210627303655354566887823235883531782527002636719505266394101489718811164314334434389344591813716622184203336480599 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G037082P03AtanDown * q11EdgeS003G037082P03AtanH0) + ((q11EdgeS003G037082P03AtanDown * q11EdgeS003G037082P03AtanP6) / (13 : Rat))) + (q11EdgeS003G037082P03AtanUp - q11EdgeS003G037082P03AtanDown)) = q11EdgeS003G037082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ab3fbe7fcf2bb694 : q11EdgeS003G037082P03AtanShifted.lo = N3.frac (4412111394416582782496312915070429273384981265824057948400794945172430729509691831183496621040431536865963478773645232720420114167630517266227157813111043100464700861372034649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G037082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2f267ef0869ef8d9 : q11EdgeS003G037082P03AtanShifted.hi = N3.frac (4412111394429993351965257113899900306877220253558229228598647274269234178135064763790536595220142095655411754388874550026183145200587062778866775057711463943559278374530191783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G037082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P03AtanShifted_exact : atanS q11EdgeS003G037082P03AtanReduced = q11EdgeS003G037082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G037082P03AtanReduced q11EdgeS003G037082P03AtanRatio q11EdgeS003G037082P03AtanIndex q11EdgeS003G037082P03AtanSeries q11EdgeS003G037082P03AtanShifted
    q11EdgeS003G037082P03AtanIndex_exact q11EdgeS003G037082P03AtanRatio_exact q11EdgeS003G037082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G037082P03AtanSeries.lo = N3.frac (8387600821823291337668952751433393550211217205681784818079824241632680698591714907232419949761010894329917038217259418511208986451839420389382789214909263841449) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_83a63192e37ad1a7
  have hBridge9 : q11EdgeS003G037082P03AtanSeries.hi = N3.frac (8387600821963911350274404263150924419751437372210627303655354566887823235883531782527002636719505266394101489718811164314334434389344591813716622184203336480599) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c107db3318a61fea
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (8387600821823291337668952751433393550211217205681784818079824241632680698591714907232419949761010894329917038217259418511208986451839420389382789214909263841449 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4412111394416582782496312915070429273384981265824057948400794945172430729509691831183496621040431536865963478773645232720420114167630517266227157813111043100464700861372034649 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G037082P03AtanSeries.lo) = N3.frac (4412111394416582782496312915070429273384981265824057948400794945172430729509691831183496621040431536865963478773645232720420114167630517266227157813111043100464700861372034649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (8387600821963911350274404263150924419751437372210627303655354566887823235883531782527002636719505266394101489718811164314334434389344591813716622184203336480599 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4412111394429993351965257113899900306877220253558229228598647274269234178135064763790536595220142095655411754388874550026183145200587062778866775057711463943559278374530191783 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G037082P03AtanSeries.hi) = N3.frac (4412111394429993351965257113899900306877220253558229228598647274269234178135064763790536595220142095655411754388874550026183145200587062778866775057711463943559278374530191783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G037082P03AtanShifted.lo = N3.frac (4412111394416582782496312915070429273384981265824057948400794945172430729509691831183496621040431536865963478773645232720420114167630517266227157813111043100464700861372034649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ab3fbe7fcf2bb694
  have hBridge21 : q11EdgeS003G037082P03AtanShifted.hi = N3.frac (4412111394429993351965257113899900306877220253558229228598647274269234178135064763790536595220142095655411754388874550026183145200587062778866775057711463943559278374530191783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2f267ef0869ef8d9
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (4412111394416582782496312915070429273384981265824057948400794945172430729509691831183496621040431536865963478773645232720420114167630517266227157813111043100464700861372034649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4412111394416582782496312915070429273384981265824057948400794945172430729509691831183496621040431536865963478773645232720420114167630517266227157813111043100464700861372034649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G037082P03AtanSeries.lo) = q11EdgeS003G037082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (4412111394429993351965257113899900306877220253558229228598647274269234178135064763790536595220142095655411754388874550026183145200587062778866775057711463943559278374530191783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4412111394429993351965257113899900306877220253558229228598647274269234178135064763790536595220142095655411754388874550026183145200587062778866775057711463943559278374530191783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G037082P03AtanSeries.hi) = q11EdgeS003G037082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G037082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_2cfb57e494998f92 : q11EdgeS003G037082P03AtanPositive.lo = N3.frac (18749261584030503578007711513965498150052212560373697329289135052403382976049636888818069352479745255831265071608978544384046070259145032628236996920903480199925641357615820377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G037082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b3a704c99e13bdf6 : q11EdgeS003G037082P03AtanPositive.hi = N3.frac (18749261584043914147550380652761310038811823613054668211392786701982191351396147251263054500088980097283071797878618038069239946635364549840181709826058604808063810633405698471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G037082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P03AtanPositive_exact : atanP q11EdgeS003G037082P03AtanMagnitude = q11EdgeS003G037082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G037082P03AtanMagnitude q11EdgeS003G037082P03AtanReduced q11EdgeS003G037082P03AtanShifted q11EdgeS003G037082P03AtanPositive
    q11EdgeS003G037082P03AtanReduced_exact q11EdgeS003G037082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082P03AtanMagnitude = N3.frac (2173579905943928269719) (670528622537500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (670528622537500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 670528622537499999999 rfl
  have hInt7 : (1 : Int) * 670528622537500000000 < (2173579905943928269719 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1503051283406428269718 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G037082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G037082P03AtanShifted.lo = N3.frac (4412111394416582782496312915070429273384981265824057948400794945172430729509691831183496621040431536865963478773645232720420114167630517266227157813111043100464700861372034649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ab3fbe7fcf2bb694
  have hBridge24 : q11EdgeS003G037082P03AtanShifted.hi = N3.frac (4412111394429993351965257113899900306877220253558229228598647274269234178135064763790536595220142095655411754388874550026183145200587062778866775057711463943559278374530191783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2f267ef0869ef8d9
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (4412111394429993351965257113899900306877220253558229228598647274269234178135064763790536595220142095655411754388874550026183145200587062778866775057711463943559278374530191783 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (18749261584030503578007711513965498150052212560373697329289135052403382976049636888818069352479745255831265071608978544384046070259145032628236996920903480199925641357615820377 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G037082P03AtanShifted.hi) = N3.frac (18749261584030503578007711513965498150052212560373697329289135052403382976049636888818069352479745255831265071608978544384046070259145032628236996920903480199925641357615820377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (4412111394416582782496312915070429273384981265824057948400794945172430729509691831183496621040431536865963478773645232720420114167630517266227157813111043100464700861372034649 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (18749261584043914147550380652761310038811823613054668211392786701982191351396147251263054500088980097283071797878618038069239946635364549840181709826058604808063810633405698471 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G037082P03AtanShifted.lo) = N3.frac (18749261584043914147550380652761310038811823613054668211392786701982191351396147251263054500088980097283071797878618038069239946635364549840181709826058604808063810633405698471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G037082P03AtanPositive.lo = N3.frac (18749261584030503578007711513965498150052212560373697329289135052403382976049636888818069352479745255831265071608978544384046070259145032628236996920903480199925641357615820377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2cfb57e494998f92
  have hBridge46 : q11EdgeS003G037082P03AtanPositive.hi = N3.frac (18749261584043914147550380652761310038811823613054668211392786701982191351396147251263054500088980097283071797878618038069239946635364549840181709826058604808063810633405698471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b3a704c99e13bdf6
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (18749261584030503578007711513965498150052212560373697329289135052403382976049636888818069352479745255831265071608978544384046070259145032628236996920903480199925641357615820377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (18749261584030503578007711513965498150052212560373697329289135052403382976049636888818069352479745255831265071608978544384046070259145032628236996920903480199925641357615820377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G037082P03AtanShifted.hi) = q11EdgeS003G037082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (18749261584043914147550380652761310038811823613054668211392786701982191351396147251263054500088980097283071797878618038069239946635364549840181709826058604808063810633405698471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (18749261584043914147550380652761310038811823613054668211392786701982191351396147251263054500088980097283071797878618038069239946635364549840181709826058604808063810633405698471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G037082P03AtanShifted.lo) = q11EdgeS003G037082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G037082P03AtanValue_exact : atanI q11EdgeS003G037082P03AtanArgument = q11EdgeS003G037082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G037082P03AtanArgument q11EdgeS003G037082P03AtanMagnitude q11EdgeS003G037082P03AtanPositive q11EdgeS003G037082P03AtanValue
    q11EdgeS003G037082P03AtanMagnitude_exact q11EdgeS003G037082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082P03AtanArgument = N3.frac (2173579905943928269719) (670528622537500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (670528622537500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 670528622537499999999 rfl
  have hInt7 : (0 : Int) * 670528622537500000000 ≤ (2173579905943928269719 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2173579905943928269719 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G037082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G037082P03AtanPositive.lo = N3.frac (18749261584030503578007711513965498150052212560373697329289135052403382976049636888818069352479745255831265071608978544384046070259145032628236996920903480199925641357615820377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2cfb57e494998f92
  have hBridge10 : q11EdgeS003G037082P03AtanPositive.hi = N3.frac (18749261584043914147550380652761310038811823613054668211392786701982191351396147251263054500088980097283071797878618038069239946635364549840181709826058604808063810633405698471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b3a704c99e13bdf6
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1398104300476 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (18749261584030503578007711513965498150052212560373697329289135052403382976049636888818069352479745255831265071608978544384046070259145032628236996920903480199925641357615820377 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 187908098494919947042712174057849620909181493943429090969329180353658375620456756402194040859738146117373318374401235189166263602627357460871517438192451272957197164899991552 rfl
  have hInt13 : (18749261584030503578007711513965498150052212560373697329289135052403382976049636888818069352479745255831265071608978544384046070259145032628236996920903480199925641357615820377 : Int) * 1099511627776 < ((1398104300476 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 14557079894773251106431700815302070760250682602457556253258156787235376310284399776069496090022297129768795750278193104671852868508313395547846835088151740727042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS003G037082P03AtanPositive.lo) = N3.frac (1398104300476) 1099511627776 := root129_rdn_cert (1398104300476 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1398104300478 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (18749261584043914147550380652761310038811823613054668211392786701982191351396147251263054500088980097283071797878618038069239946635364549840181709826058604808063810633405698471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 187997252490141578751501486270915337644500799387056128804984784388220342852959119903939204506995527108184240225798819892580678297867081316258124593960896413317128443444330495 rfl
  have hInt17 : (18749261584043914147550380652761310038811823613054668211392786701982191351396147251263054500088980097283071797878618038069239946635364549840181709826058604808063810633405698471 : Int) * 1099511627776 ≤ (1398104300478 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 14556990740778029474722911503089005043515363297013929215422501183200814343051897412567750926375039748777984828426795519968438453813073671692460227932383295586682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS003G037082P03AtanPositive.hi) = N3.frac (1398104300478) 1099511627776 := root129_rup_cert (1398104300478 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G037082P03AtanValue.lo = N3.frac (349526075119) (274877906944) := rfl
  have hBridge20 : q11EdgeS003G037082P03AtanValue.hi = N3.frac (699052150239) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1398104300476 : Int) * 274877906944 = (349526075119 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G037082P03AtanPositive.lo) = q11EdgeS003G037082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1398104300478 : Int) * 549755813888 = (699052150239 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G037082P03AtanPositive.hi) = q11EdgeS003G037082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G037082P03 : EV := ⟨⟨((-28304463377 : Rat) / 274877906944), ((-113217853449 : Rat) / 1099511627776)⟩, ⟨((1199053804595 : Rat) / 2199023255552), ((149881725583 : Rat) / 274877906944)⟩, ⟨((349526075119 : Rat) / 274877906944), ((699052150239 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G037082P03AtU_exact : edge q11EdgeS003G037082P03U q11EdgeS003G037082Y = q11EdgeS003G037082P03 := by
  refine q11Edge082_exact q11EdgeS003G037082P03U q11EdgeS003G037082Y q11EdgeS003G037082P03LogArgument q11EdgeS003G037082P03AtanArgument q11EdgeS003G037082P03LogValue q11EdgeS003G037082P03AtanValue q11EdgeS003G037082P03
    q11EdgeS003G037082P03LogArgument_exact q11EdgeS003G037082P03AtanArgument_exact q11EdgeS003G037082P03LogValue_exact q11EdgeS003G037082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082P03U = N3.frac (2173579905943928269719) (1318588872621351561250) := rfl
  have hBridge5 : q11EdgeS003G037082Y = N3.frac (536422898030000000) (1054871098097081249) := rfl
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
  have hInt17 : 0 < (1318588872621351561250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1318588872621351561249 rfl
  have hInt18 : (0 : Int) * 1318588872621351561250 ≤ (2173579905943928269719 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2173579905943928269719 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G037082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1054871098097081249 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1054871098097081248 rfl
  have hInt22 : (0 : Int) * 1054871098097081249 ≤ (536422898030000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 536422898030000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G037082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G037082P03LogValue.lo = N3.frac (1199053804595) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G037082P03LogValue.hi = N3.frac (149881725583) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1199053804595 : Int) * (2199023255552 : Int) = (1199053804595 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P03LogValue.lo) = N3.frac (1199053804595) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (149881725583 : Int) * (274877906944 : Int) = (149881725583 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P03LogValue.hi) = N3.frac (149881725583) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G037082P03AtanValue.lo = N3.frac (349526075119) (274877906944) := rfl
  have hBridge37 : q11EdgeS003G037082P03AtanValue.hi = N3.frac (699052150239) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1199053804595 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-999969450957 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P03LogValue.lo) - (1 : Rat)) = N3.frac (-999969450957) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1318588872621351561250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2899607595406445950406292930560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2173579905943928269719 : Int) * (-999969450957 : Int) * (2899607595406445950406292930560000 : Int) = (-2173513505157917652698699438671083 : Int) * 1318588872621351561250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G037082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P03LogValue.lo) - (1 : Rat))) = N3.frac (-2173513505157917652698699438671083) (2899607595406445950406292930560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1054871098097081249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2265318433911285898754916352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (536422898030000000 : Int) * (349526075119 : Int) * (2265318433911285898754916352 : Int) = (1464795235565511383715390625 : Int) * 1054871098097081249 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS003G037082Y * q11EdgeS003G037082P03AtanValue.lo) = N3.frac (1464795235565511383715390625) (2265318433911285898754916352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2899607595406445950406292930560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2265318433911285898754916352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2899607595406445950406292930560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2173513505157917652698699438671083 : Int) * 2265318433911285898754916352 + (1464795235565511383715390625 : Int) * 2899607595406445950406292930560000) * (2899607595406445950406292930560000 : Int) = (-298575603634063081542999438671083 : Int) * 2899607595406445950406292930560000 * 2265318433911285898754916352 := rfl
  have hBridge57 : ((q11EdgeS003G037082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G037082Y * q11EdgeS003G037082P03AtanValue.lo)) = N3.frac (-298575603634063081542999438671083) (2899607595406445950406292930560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((149881725583 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-124996181361 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P03LogValue.hi) - (1 : Rat)) = N3.frac (-124996181361) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1318588872621351561250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (362450949425805743800786616320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2173579905943928269719 : Int) * (-124996181361 : Int) * (362450949425805743800786616320000 : Int) = (-271689188125992579898571048507559 : Int) * 1318588872621351561250 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS003G037082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P03LogValue.hi) - (1 : Rat))) = N3.frac (-271689188125992579898571048507559) (362450949425805743800786616320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1054871098097081249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4530636867822571797509832704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (536422898030000000 : Int) * (699052150239 : Int) * (4530636867822571797509832704 : Int) = (2929590471135213571321640625 : Int) * 1054871098097081249 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G037082Y * q11EdgeS003G037082P03AtanValue.hi) = N3.frac (2929590471135213571321640625) (4530636867822571797509832704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (362450949425805743800786616320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4530636867822571797509832704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (362450949425805743800786616320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-271689188125992579898571048507559 : Int) * 4530636867822571797509832704 + (2929590471135213571321640625 : Int) * 362450949425805743800786616320000) * (362450949425805743800786616320000 : Int) = (-37321950435175494192839798507559 : Int) * 362450949425805743800786616320000 * 4530636867822571797509832704 := rfl
  have hBridge77 : ((q11EdgeS003G037082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G037082Y * q11EdgeS003G037082P03AtanValue.hi)) = N3.frac (-37321950435175494192839798507559) (362450949425805743800786616320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2899607595406445950406292930560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-113217853508 : Int) * 2899607595406445950406292930560000 ≤ (-298575603634063081542999438671083 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1520651504009571542781344813678592 rfl
  have hInt80 : (-298575603634063081542999438671083 : Int) * 1099511627776 < ((-113217853508 : Int)+1) * 2899607595406445950406292930560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1378956091396874407624948116881407 rfl
  have hBridge81 : (rdn ((q11EdgeS003G037082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G037082Y * q11EdgeS003G037082P03AtanValue.lo))) = N3.frac (-113217853508) 1099511627776 := root129_rdn_cert (-113217853508 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (362450949425805743800786616320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-113217853449 : Int)-1) * 362450949425805743800786616320000 < (-37321950435175494192839798507559 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 149237161611183020197086773641215 rfl
  have hInt84 : (-37321950435175494192839798507559 : Int) * 1099511627776 ≤ (-113217853449 : Int) * 362450949425805743800786616320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 213213787814622723603699842678784 rfl
  have hBridge85 : (rup ((q11EdgeS003G037082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G037082Y * q11EdgeS003G037082P03AtanValue.hi))) = N3.frac (-113217853449) 1099511627776 := root129_rup_cert (-113217853449 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G037082P03.g.lo = N3.frac (-28304463377) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-113217853508 : Int) * 274877906944 = (-28304463377 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G037082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G037082Y * q11EdgeS003G037082P03AtanValue.lo))) = q11EdgeS003G037082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G037082P03.g.hi = N3.frac (-113217853449) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-113217853449 : Int) * 1099511627776 = (-113217853449 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G037082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G037082Y * q11EdgeS003G037082P03AtanValue.hi))) = q11EdgeS003G037082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G037082P03.l.lo = N3.frac (1199053804595) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1199053804595 : Int) * 2199023255552 = (1199053804595 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P03LogValue.lo) = q11EdgeS003G037082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G037082P03.l.hi = N3.frac (149881725583) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (149881725583 : Int) * 274877906944 = (149881725583 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P03LogValue.hi) = q11EdgeS003G037082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G037082P03.a.lo = N3.frac (349526075119) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (349526075119 : Int) * 274877906944 = (349526075119 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS003G037082P03AtanValue.lo = q11EdgeS003G037082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G037082P03.a.hi = N3.frac (699052150239) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (699052150239 : Int) * 549755813888 = (699052150239 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G037082P03AtanValue.hi = q11EdgeS003G037082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G037082P03_exact : edge (q11EdgeS003G037082X - pinnedEdge 3) q11EdgeS003G037082Y = q11EdgeS003G037082P03 := by
  rw [q11EdgeS003G037082P03U_exact]
  exact q11EdgeS003G037082P03AtU_exact

end Li2Lean.P0.Q11Data
end
