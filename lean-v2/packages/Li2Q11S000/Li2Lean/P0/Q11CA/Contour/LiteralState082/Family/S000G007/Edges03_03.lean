/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G007.Coordinates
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
def q11EdgeS000G007082P03U : Rat := ((2226717934673028776511 : Rat) / 1250041363940881351250)
def q11EdgeS000G007082P03LogArgument : Rat := ((4958543906397488717575867280559893585333121 : Rat) / 1562603411563178983360921224630025876562500)
def q11EdgeS000G007082P03AtanArgument : Rat := ((742239311557676258837 : Rat) / 5488835162500000000)
theorem q11EdgeS000G007082P03U_exact : q11EdgeS000G007082X - pinnedEdge 3 = q11EdgeS000G007082P03U := by
  have hBridge1 : q11EdgeS000G007082X = N3.frac (12031975148544318484169) (5000165455763525405000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250041363940881351250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031975148544318484169 : Int) * 32 - (20 : Int) * 5000165455763525405000) * (1250041363940881351250 : Int) = (2226717934673028776511 : Int) * 5000165455763525405000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G007082X - pinnedEdge 3) = N3.frac (2226717934673028776511) (1250041363940881351250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G007082P03U = N3.frac (2226717934673028776511) (1250041363940881351250) := rfl
  have hInt9 : (1250041363940881351250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250041363940881351250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2226717934673028776511 : Int) * 1250041363940881351250 = (2226717934673028776511 : Int) * 1250041363940881351250 := rfl
  have hBridge12 : (q11EdgeS000G007082X - pinnedEdge 3) = q11EdgeS000G007082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G007082P03LogArgument_exact : q11EdgeS000G007082P03U ^ 2 + q11EdgeS000G007082Y ^ 2 = q11EdgeS000G007082P03LogArgument := by
  have hBridge1 : q11EdgeS000G007082P03U = N3.frac (2226717934673028776511) (1250041363940881351250) := rfl
  have hInt2 : (1250041363940881351250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250041363940881351250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1562603411563178983360921224630025876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2226717934673028776511 : Int) * (2226717934673028776511 : Int) * (1562603411563178983360921224630025876562500 : Int) = (4958272760594518849963211030559893585333121 : Int) * 1250041363940881351250 * 1250041363940881351250 := rfl
  have hBridge6 : (q11EdgeS000G007082P03U * q11EdgeS000G007082P03U) = N3.frac (4958272760594518849963211030559893585333121) (1562603411563178983360921224630025876562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P03U ^ 2) = (q11EdgeS000G007082P03U * q11EdgeS000G007082P03U) := pow_two q11EdgeS000G007082P03U
  have hBridge8 : (q11EdgeS000G007082P03U ^ 2) = N3.frac (4958272760594518849963211030559893585333121) (1562603411563178983360921224630025876562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082Y = N3.frac (13173204390000000) (1000033091152705081) := rfl
  have hInt10 : (1000033091152705081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000033091152705081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000066183400434549350989583763216561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13173204390000000 : Int) * (13173204390000000 : Int) * (1000066183400434549350989583763216561 : Int) = (173533313900715272100000000000000 : Int) * 1000033091152705081 * 1000033091152705081 := rfl
  have hBridge14 : (q11EdgeS000G007082Y * q11EdgeS000G007082Y) = N3.frac (173533313900715272100000000000000) (1000066183400434549350989583763216561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G007082Y ^ 2) = (q11EdgeS000G007082Y * q11EdgeS000G007082Y) := pow_two q11EdgeS000G007082Y
  have hBridge16 : (q11EdgeS000G007082Y ^ 2) = N3.frac (173533313900715272100000000000000) (1000066183400434549350989583763216561) := hBridge15.trans hBridge14
  have hInt17 : (1562603411563178983360921224630025876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000066183400434549350989583763216561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1562603411563178983360921224630025876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4958272760594518849963211030559893585333121 : Int) * 1000066183400434549350989583763216561 + (173533313900715272100000000000000 : Int) * 1562603411563178983360921224630025876562500) * (1562603411563178983360921224630025876562500 : Int) = (4958543906397488717575867280559893585333121 : Int) * 1562603411563178983360921224630025876562500 * 1000066183400434549350989583763216561 := rfl
  have hBridge21 : ((q11EdgeS000G007082P03U ^ 2) + (q11EdgeS000G007082Y ^ 2)) = N3.frac (4958543906397488717575867280559893585333121) (1562603411563178983360921224630025876562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G007082P03LogArgument = N3.frac (4958543906397488717575867280559893585333121) (1562603411563178983360921224630025876562500) := rfl
  have hInt23 : (1562603411563178983360921224630025876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1562603411563178983360921224630025876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4958543906397488717575867280559893585333121 : Int) * 1562603411563178983360921224630025876562500 = (4958543906397488717575867280559893585333121 : Int) * 1562603411563178983360921224630025876562500 := rfl
  have hBridge26 : ((q11EdgeS000G007082P03U ^ 2) + (q11EdgeS000G007082Y ^ 2)) = q11EdgeS000G007082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G007082P03AtanArgument_exact : q11EdgeS000G007082P03U / q11EdgeS000G007082Y = q11EdgeS000G007082P03AtanArgument := by
  have hBridge1 : q11EdgeS000G007082P03U = N3.frac (2226717934673028776511) (1250041363940881351250) := rfl
  have hBridge2 : q11EdgeS000G007082Y = N3.frac (13173204390000000) (1000033091152705081) := rfl
  have hInt3 : (1250041363940881351250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000033091152705081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5488835162500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13173204390000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2226717934673028776511 : Int) * 1000033091152705081 * (5488835162500000000 : Int) = (742239311557676258837 : Int) * 1250041363940881351250 * (13173204390000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G007082P03U / q11EdgeS000G007082Y) = N3.frac (742239311557676258837) (5488835162500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G007082P03AtanArgument = N3.frac (742239311557676258837) (5488835162500000000) := rfl
  have hInt10 : (5488835162500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5488835162500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (742239311557676258837 : Int) * 5488835162500000000 = (742239311557676258837 : Int) * 5488835162500000000 := rfl
  have hBridge13 : (q11EdgeS000G007082P03U / q11EdgeS000G007082Y) = q11EdgeS000G007082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G007082P03LogK : Int := 2
def q11EdgeS000G007082P03LogDown : Rat := ((872258540071 : Rat) / 1099511627776)
def q11EdgeS000G007082P03LogUp : Rat := ((109032317509 : Rat) / 137438953472)
def q11EdgeS000G007082P03LogY : Rat := ((-227253087705 : Rat) / 1971770167847)
theorem q11EdgeS000G007082P03LogK_exact : logRed q11EdgeS000G007082P03LogArgument = q11EdgeS000G007082P03LogK := by
  have hBridge1 : q11EdgeS000G007082P03LogArgument = N3.frac (4958543906397488717575867280559893585333121) (1562603411563178983360921224630025876562500) := rfl
  have hInt2 : (1562603411563178983360921224630025876562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-110728204673374502655869675357307761754219 : Int) * 4958543906397488717575867280559893585333121 + (351369170505164947733287775520711002467723 : Int) * 1562603411563178983360921224630025876562500 = 1 := rfl
  have hBridge4 : q11EdgeS000G007082P03LogArgument.num = (4958543906397488717575867280559893585333121 : Int) ∧ q11EdgeS000G007082P03LogArgument.den = (1562603411563178983360921224630025876562500 : Nat) := N3.canonical hInt2 (-110728204673374502655869675357307761754219) (351369170505164947733287775520711002467723) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4958543906397488717575867280559893585333121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4958543906397488717575867280559893585333121 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4958543906397488717575867280559893585333121 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1562603411563178983360921224630025876562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1562603411563178983360921224630025876562500 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1562603411563178983360921224630025876562500 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1562603411563178983360921224630025876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3125206823126357966721842449260051753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4958543906397488717575867280559893585333121 : Int) * 1 * (3125206823126357966721842449260051753125000 : Int) = (4958543906397488717575867280559893585333121 : Int) * 1562603411563178983360921224630025876562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G007082P03LogArgument / pow2z (1 : Int)) = N3.frac (4958543906397488717575867280559893585333121) (3125206823126357966721842449260051753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3125206823126357966721842449260051753125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3125206823126357966721842449260051753124999 rfl
  have hInt41 : (4 : Int) * 3125206823126357966721842449260051753125000 < (4958543906397488717575867280559893585333121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2374804426687034285840232044639473743499362 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G007082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G007082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G007082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4958543906397488717575867280559893585333121 : Int) - (Nat.log2 1562603411563178983360921224630025876562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G007082P03LogArgument (1) he hBridge42
theorem q11EdgeS000G007082P03LogDown_exact : rdn (q11EdgeS000G007082P03LogArgument / pow2z q11EdgeS000G007082P03LogK) = q11EdgeS000G007082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G007082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G007082P03LogK]
  have hBridge8 : pow2z q11EdgeS000G007082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082P03LogArgument = N3.frac (4958543906397488717575867280559893585333121) (1562603411563178983360921224630025876562500) := rfl
  have hInt10 : (1562603411563178983360921224630025876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6250413646252715933443684898520103506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4958543906397488717575867280559893585333121 : Int) * 1 * (6250413646252715933443684898520103506250000 : Int) = (4958543906397488717575867280559893585333121 : Int) * 1562603411563178983360921224630025876562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082P03LogArgument / pow2z q11EdgeS000G007082P03LogK) = N3.frac (4958543906397488717575867280559893585333121) (6250413646252715933443684898520103506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6250413646252715933443684898520103506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (872258540071 : Int) * 6250413646252715933443684898520103506250000 ≤ (4958543906397488717575867280559893585333121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1618759916167981345651803865527405972618896 rfl
  have hInt18 : (4958543906397488717575867280559893585333121 : Int) * 1099511627776 < ((872258540071 : Int)+1) * 6250413646252715933443684898520103506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4631653730084734587791881032992697533631103 rfl
  have hBridge19 : (rdn (q11EdgeS000G007082P03LogArgument / pow2z q11EdgeS000G007082P03LogK)) = N3.frac (872258540071) 1099511627776 := root129_rdn_cert (872258540071 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G007082P03LogDown = N3.frac (872258540071) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (872258540071 : Int) * 1099511627776 = (872258540071 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G007082P03LogArgument / pow2z q11EdgeS000G007082P03LogK)) = q11EdgeS000G007082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G007082P03LogUp_exact : rup (q11EdgeS000G007082P03LogArgument / pow2z q11EdgeS000G007082P03LogK) = q11EdgeS000G007082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G007082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G007082P03LogK]
  have hBridge8 : pow2z q11EdgeS000G007082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082P03LogArgument = N3.frac (4958543906397488717575867280559893585333121) (1562603411563178983360921224630025876562500) := rfl
  have hInt10 : (1562603411563178983360921224630025876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6250413646252715933443684898520103506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4958543906397488717575867280559893585333121 : Int) * 1 * (6250413646252715933443684898520103506250000 : Int) = (4958543906397488717575867280559893585333121 : Int) * 1562603411563178983360921224630025876562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082P03LogArgument / pow2z q11EdgeS000G007082P03LogK) = N3.frac (4958543906397488717575867280559893585333121) (6250413646252715933443684898520103506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6250413646252715933443684898520103506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((872258540072 : Int)-1) * 6250413646252715933443684898520103506250000 < (4958543906397488717575867280559893585333121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1618759916167981345651803865527405972618895 rfl
  have hInt18 : (4958543906397488717575867280559893585333121 : Int) * 1099511627776 ≤ (872258540072 : Int) * 6250413646252715933443684898520103506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4631653730084734587791881032992697533631104 rfl
  have hBridge19 : (rup (q11EdgeS000G007082P03LogArgument / pow2z q11EdgeS000G007082P03LogK)) = N3.frac (872258540072) 1099511627776 := root129_rup_cert (872258540072 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G007082P03LogUp = N3.frac (109032317509) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (872258540072 : Int) * 137438953472 = (109032317509 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G007082P03LogArgument / pow2z q11EdgeS000G007082P03LogK)) = q11EdgeS000G007082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G007082P03LogY_exact : logCoordinate q11EdgeS000G007082P03LogDown = q11EdgeS000G007082P03LogY := by
  have hBridge1 : q11EdgeS000G007082P03LogDown = N3.frac (872258540071) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((872258540071 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-227253087705 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G007082P03LogDown - (1 : Rat)) = N3.frac (-227253087705) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((872258540071 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1971770167847 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G007082P03LogDown + (1 : Rat)) = N3.frac (1971770167847) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1971770167847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1971770167847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-227253087705 : Int) * 1099511627776 * (1971770167847 : Int) = (-227253087705 : Int) * 1099511627776 * (1971770167847 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G007082P03LogDown - (1 : Rat)) / (q11EdgeS000G007082P03LogDown + (1 : Rat))) = N3.frac (-227253087705) (1971770167847) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G007082P03LogDown = ((q11EdgeS000G007082P03LogDown - (1 : Rat)) / (q11EdgeS000G007082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G007082P03LogDown = N3.frac (-227253087705) (1971770167847) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G007082P03LogY = N3.frac (-227253087705) (1971770167847) := rfl
  have hInt23 : (1971770167847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1971770167847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-227253087705 : Int) * 1971770167847 = (-227253087705 : Int) * 1971770167847 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G007082P03LogDown = q11EdgeS000G007082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G007082P03LogH0 : Rat := ((9814986807184083220097055202712682464507145006626859237627494485467699462111209694738415119028523853590165698307422298704964 : Rat) / 9771373213276845941317138519552337956174258994957612759393863480873327110492172625233354669793550419994340423570541331216539)
def q11EdgeS000G007082P03LogH1 : Rat := ((2533515378105914010096488199047763988588093128913672383231478778889142819073088786168818723857391531 : Rat) / 7539877201625906655069617933848671899450289251968332432447342867349074104326436886054319990119007713)
def q11EdgeS000G007082P03LogH2 : Rat := ((652640865933263150288321822884797209501762590944686651295448696725970461344 : Rat) / 3232216471907594589941245651789243143567034006183466712265575735561207461095)
def q11EdgeS000G007082P03LogH3 : Rat := ((168008014605971131693642977202327043913066929730391 : Rat) / 1163900598802200646512590822145789760570446346270637)
def q11EdgeS000G007082P03LogH4 : Rat := ((43231449235768359878272724 : Rat) / 384899881886327268708925491)
def q11EdgeS000G007082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G007082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G007082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G007082P03LogP1 : Rat := ((51643965871456422167025 : Rat) / 3887877594811386552615409)
def q11EdgeS000G007082P03LogP2 : Rat := ((2667099210932155690274422244402101796997350625 : Rat) / 15115592192236372032631049638257009877538264237281)
def q11EdgeS000G007082P03LogP3 : Rat := ((137739580625168601766515031084555102522518817432570696785446238140625 : Rat) / 58767572216501719817113557305258966246673345566972122041192286101112862929)
def q11EdgeS000G007082P03LogP4 : Rat := ((7113418200954927511124746733413529863461715692344309991096189196283103572103153269187890625 : Rat) / 228481127321997171365745997995414299983342098544494922195374026283305275888679905638009696670272961)
def q11EdgeS000G007082P03LogP5 : Rat := ((367365126799513217744040318062906418297425028406270429805640146899568002059840362333193338875939309575951181640625 : Rat) / 888306655752440540119739865413848905106750817723419341763078498261211555499288420475759515435777310908576402142776484656049)
def q11EdgeS000G007082P03LogP6 : Rat := ((18972192070797321663849857525246589461368310091903727441721643041458784788437293534580212725255224495625777704319597259259398457275390625 : Rat) / 3453627544221744861825090305993805772355604589366073226665527473200538003224147747806914452296670053422218793700792356936466622324142437698742459041)
theorem q11EdgeS000G007082P03LogH6_exact : hsum (q11EdgeS000G007082P03LogY ^ 2) 6 0 = q11EdgeS000G007082P03LogH6 := by
  have hBridge1 : q11EdgeS000G007082P03LogY = N3.frac (-227253087705) (1971770167847) := rfl
  have hInt2 : (1971770167847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971770167847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3887877594811386552615409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227253087705 : Int) * (-227253087705 : Int) * (3887877594811386552615409 : Int) = (51643965871456422167025 : Int) * 1971770167847 * 1971770167847 := rfl
  have hBridge6 : (q11EdgeS000G007082P03LogY * q11EdgeS000G007082P03LogY) = N3.frac (51643965871456422167025) (3887877594811386552615409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P03LogY ^ 2) = (q11EdgeS000G007082P03LogY * q11EdgeS000G007082P03LogY) := pow_two q11EdgeS000G007082P03LogY
  have hBridge8 : (q11EdgeS000G007082P03LogY ^ 2) = N3.frac (51643965871456422167025) (3887877594811386552615409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G007082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G007082P03LogH5_exact : hsum (q11EdgeS000G007082P03LogY ^ 2) 5 1 = q11EdgeS000G007082P03LogH5 := by
  have hBridge1 : q11EdgeS000G007082P03LogY = N3.frac (-227253087705) (1971770167847) := rfl
  have hInt2 : (1971770167847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971770167847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3887877594811386552615409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227253087705 : Int) * (-227253087705 : Int) * (3887877594811386552615409 : Int) = (51643965871456422167025 : Int) * 1971770167847 * 1971770167847 := rfl
  have hBridge6 : (q11EdgeS000G007082P03LogY * q11EdgeS000G007082P03LogY) = N3.frac (51643965871456422167025) (3887877594811386552615409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P03LogY ^ 2) = (q11EdgeS000G007082P03LogY * q11EdgeS000G007082P03LogY) := pow_two q11EdgeS000G007082P03LogY
  have hBridge8 : (q11EdgeS000G007082P03LogY ^ 2) = N3.frac (51643965871456422167025) (3887877594811386552615409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G007082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3887877594811386552615409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51643965871456422167025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3887877594811386552615409 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G007082P03LogY ^ 2) * q11EdgeS000G007082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G007082P03LogY ^ 2) * q11EdgeS000G007082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G007082P03LogY ^ 2) * q11EdgeS000G007082P03LogH6)) = q11EdgeS000G007082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G007082P03LogY ^ 2) 5 0 q11EdgeS000G007082P03LogH6 q11EdgeS000G007082P03LogH5 q11EdgeS000G007082P03LogH6_exact hBridge32
theorem q11EdgeS000G007082P03LogH4_exact : hsum (q11EdgeS000G007082P03LogY ^ 2) 4 2 = q11EdgeS000G007082P03LogH4 := by
  have hBridge1 : q11EdgeS000G007082P03LogY = N3.frac (-227253087705) (1971770167847) := rfl
  have hInt2 : (1971770167847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971770167847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3887877594811386552615409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227253087705 : Int) * (-227253087705 : Int) * (3887877594811386552615409 : Int) = (51643965871456422167025 : Int) * 1971770167847 * 1971770167847 := rfl
  have hBridge6 : (q11EdgeS000G007082P03LogY * q11EdgeS000G007082P03LogY) = N3.frac (51643965871456422167025) (3887877594811386552615409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P03LogY ^ 2) = (q11EdgeS000G007082P03LogY * q11EdgeS000G007082P03LogY) := pow_two q11EdgeS000G007082P03LogY
  have hBridge8 : (q11EdgeS000G007082P03LogY ^ 2) = N3.frac (51643965871456422167025) (3887877594811386552615409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082P03LogH4 = N3.frac (43231449235768359878272724) (384899881886327268708925491) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G007082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3887877594811386552615409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42766653542925252078769499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51643965871456422167025 : Int) * (1 : Int) * (42766653542925252078769499 : Int) = (51643965871456422167025 : Int) * 3887877594811386552615409 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G007082P03LogY ^ 2) * q11EdgeS000G007082P03LogH5) = N3.frac (51643965871456422167025) (42766653542925252078769499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42766653542925252078769499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (384899881886327268708925491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42766653542925252078769499 + (51643965871456422167025 : Int) * 9) * (384899881886327268708925491 : Int) = (43231449235768359878272724 : Int) * 9 * 42766653542925252078769499 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G007082P03LogY ^ 2) * q11EdgeS000G007082P03LogH5)) = N3.frac (43231449235768359878272724) (384899881886327268708925491) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (384899881886327268708925491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (384899881886327268708925491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (43231449235768359878272724 : Int) * 384899881886327268708925491 = (43231449235768359878272724 : Int) * 384899881886327268708925491 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G007082P03LogY ^ 2) * q11EdgeS000G007082P03LogH5)) = q11EdgeS000G007082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G007082P03LogY ^ 2) 4 1 q11EdgeS000G007082P03LogH5 q11EdgeS000G007082P03LogH4 q11EdgeS000G007082P03LogH5_exact hBridge32
theorem q11EdgeS000G007082P03LogH3_exact : hsum (q11EdgeS000G007082P03LogY ^ 2) 3 3 = q11EdgeS000G007082P03LogH3 := by
  have hBridge1 : q11EdgeS000G007082P03LogY = N3.frac (-227253087705) (1971770167847) := rfl
  have hInt2 : (1971770167847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971770167847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3887877594811386552615409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227253087705 : Int) * (-227253087705 : Int) * (3887877594811386552615409 : Int) = (51643965871456422167025 : Int) * 1971770167847 * 1971770167847 := rfl
  have hBridge6 : (q11EdgeS000G007082P03LogY * q11EdgeS000G007082P03LogY) = N3.frac (51643965871456422167025) (3887877594811386552615409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P03LogY ^ 2) = (q11EdgeS000G007082P03LogY * q11EdgeS000G007082P03LogY) := pow_two q11EdgeS000G007082P03LogY
  have hBridge8 : (q11EdgeS000G007082P03LogY ^ 2) = N3.frac (51643965871456422167025) (3887877594811386552615409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082P03LogH3 = N3.frac (168008014605971131693642977202327043913066929730391) (1163900598802200646512590822145789760570446346270637) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G007082P03LogH4 = N3.frac (43231449235768359878272724) (384899881886327268708925491) := rfl
  have hInt19 : (3887877594811386552615409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (384899881886327268708925491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (166271514114600092358941546020827108652920906610091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51643965871456422167025 : Int) * (43231449235768359878272724 : Int) * (166271514114600092358941546020827108652920906610091 : Int) = (248071498767291333528775883071419322878003302900 : Int) * 3887877594811386552615409 * 384899881886327268708925491 := rfl
  have hBridge23 : ((q11EdgeS000G007082P03LogY ^ 2) * q11EdgeS000G007082P03LogH4) = N3.frac (248071498767291333528775883071419322878003302900) (166271514114600092358941546020827108652920906610091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (166271514114600092358941546020827108652920906610091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1163900598802200646512590822145789760570446346270637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 166271514114600092358941546020827108652920906610091 + (248071498767291333528775883071419322878003302900 : Int) * 7) * (1163900598802200646512590822145789760570446346270637 : Int) = (168008014605971131693642977202327043913066929730391 : Int) * 7 * 166271514114600092358941546020827108652920906610091 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G007082P03LogY ^ 2) * q11EdgeS000G007082P03LogH4)) = N3.frac (168008014605971131693642977202327043913066929730391) (1163900598802200646512590822145789760570446346270637) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1163900598802200646512590822145789760570446346270637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1163900598802200646512590822145789760570446346270637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (168008014605971131693642977202327043913066929730391 : Int) * 1163900598802200646512590822145789760570446346270637 = (168008014605971131693642977202327043913066929730391 : Int) * 1163900598802200646512590822145789760570446346270637 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G007082P03LogY ^ 2) * q11EdgeS000G007082P03LogH4)) = q11EdgeS000G007082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G007082P03LogY ^ 2) 3 2 q11EdgeS000G007082P03LogH4 q11EdgeS000G007082P03LogH3 q11EdgeS000G007082P03LogH4_exact hBridge32
theorem q11EdgeS000G007082P03LogH2_exact : hsum (q11EdgeS000G007082P03LogY ^ 2) 2 4 = q11EdgeS000G007082P03LogH2 := by
  have hBridge1 : q11EdgeS000G007082P03LogY = N3.frac (-227253087705) (1971770167847) := rfl
  have hInt2 : (1971770167847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971770167847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3887877594811386552615409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227253087705 : Int) * (-227253087705 : Int) * (3887877594811386552615409 : Int) = (51643965871456422167025 : Int) * 1971770167847 * 1971770167847 := rfl
  have hBridge6 : (q11EdgeS000G007082P03LogY * q11EdgeS000G007082P03LogY) = N3.frac (51643965871456422167025) (3887877594811386552615409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P03LogY ^ 2) = (q11EdgeS000G007082P03LogY * q11EdgeS000G007082P03LogY) := pow_two q11EdgeS000G007082P03LogY
  have hBridge8 : (q11EdgeS000G007082P03LogY ^ 2) = N3.frac (51643965871456422167025) (3887877594811386552615409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082P03LogH2 = N3.frac (652640865933263150288321822884797209501762590944686651295448696725970461344) (3232216471907594589941245651789243143567034006183466712265575735561207461095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G007082P03LogH3 = N3.frac (168008014605971131693642977202327043913066929730391) (1163900598802200646512590822145789760570446346270637) := rfl
  have hInt19 : (3887877594811386552615409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1163900598802200646512590822145789760570446346270637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (646443294381518917988249130357848628713406801236693342453115147112241492219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51643965871456422167025 : Int) * (168008014605971131693642977202327043913066929730391 : Int) * (646443294381518917988249130357848628713406801236693342453115147112241492219 : Int) = (1239514310348846460014538505389716157671157941598661768466709922745793825 : Int) * 3887877594811386552615409 * 1163900598802200646512590822145789760570446346270637 := rfl
  have hBridge23 : ((q11EdgeS000G007082P03LogY ^ 2) * q11EdgeS000G007082P03LogH3) = N3.frac (1239514310348846460014538505389716157671157941598661768466709922745793825) (646443294381518917988249130357848628713406801236693342453115147112241492219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (646443294381518917988249130357848628713406801236693342453115147112241492219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3232216471907594589941245651789243143567034006183466712265575735561207461095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 646443294381518917988249130357848628713406801236693342453115147112241492219 + (1239514310348846460014538505389716157671157941598661768466709922745793825 : Int) * 5) * (3232216471907594589941245651789243143567034006183466712265575735561207461095 : Int) = (652640865933263150288321822884797209501762590944686651295448696725970461344 : Int) * 5 * 646443294381518917988249130357848628713406801236693342453115147112241492219 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G007082P03LogY ^ 2) * q11EdgeS000G007082P03LogH3)) = N3.frac (652640865933263150288321822884797209501762590944686651295448696725970461344) (3232216471907594589941245651789243143567034006183466712265575735561207461095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3232216471907594589941245651789243143567034006183466712265575735561207461095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3232216471907594589941245651789243143567034006183466712265575735561207461095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (652640865933263150288321822884797209501762590944686651295448696725970461344 : Int) * 3232216471907594589941245651789243143567034006183466712265575735561207461095 = (652640865933263150288321822884797209501762590944686651295448696725970461344 : Int) * 3232216471907594589941245651789243143567034006183466712265575735561207461095 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G007082P03LogY ^ 2) * q11EdgeS000G007082P03LogH3)) = q11EdgeS000G007082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G007082P03LogY ^ 2) 2 3 q11EdgeS000G007082P03LogH3 q11EdgeS000G007082P03LogH2 q11EdgeS000G007082P03LogH3_exact hBridge32
theorem q11EdgeS000G007082P03LogH1_exact : hsum (q11EdgeS000G007082P03LogY ^ 2) 1 5 = q11EdgeS000G007082P03LogH1 := by
  have hBridge1 : q11EdgeS000G007082P03LogY = N3.frac (-227253087705) (1971770167847) := rfl
  have hInt2 : (1971770167847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971770167847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3887877594811386552615409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227253087705 : Int) * (-227253087705 : Int) * (3887877594811386552615409 : Int) = (51643965871456422167025 : Int) * 1971770167847 * 1971770167847 := rfl
  have hBridge6 : (q11EdgeS000G007082P03LogY * q11EdgeS000G007082P03LogY) = N3.frac (51643965871456422167025) (3887877594811386552615409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P03LogY ^ 2) = (q11EdgeS000G007082P03LogY * q11EdgeS000G007082P03LogY) := pow_two q11EdgeS000G007082P03LogY
  have hBridge8 : (q11EdgeS000G007082P03LogY ^ 2) = N3.frac (51643965871456422167025) (3887877594811386552615409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082P03LogH1 = N3.frac (2533515378105914010096488199047763988588093128913672383231478778889142819073088786168818723857391531) (7539877201625906655069617933848671899450289251968332432447342867349074104326436886054319990119007713) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G007082P03LogH2 = N3.frac (652640865933263150288321822884797209501762590944686651295448696725970461344) (3232216471907594589941245651789243143567034006183466712265575735561207461095) := rfl
  have hInt19 : (3887877594811386552615409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3232216471907594589941245651789243143567034006183466712265575735561207461095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2513292400541968885023205977949557299816763083989444144149114289116358034775478962018106663373002571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51643965871456422167025 : Int) * (652640865933263150288321822884797209501762590944686651295448696725970461344 : Int) * (2513292400541968885023205977949557299816763083989444144149114289116358034775478962018106663373002571 : Int) = (6740992521315041691094073699402229590443348308076079694121496590928261432536608050237353494796320 : Int) * 3887877594811386552615409 * 3232216471907594589941245651789243143567034006183466712265575735561207461095 := rfl
  have hBridge23 : ((q11EdgeS000G007082P03LogY ^ 2) * q11EdgeS000G007082P03LogH2) = N3.frac (6740992521315041691094073699402229590443348308076079694121496590928261432536608050237353494796320) (2513292400541968885023205977949557299816763083989444144149114289116358034775478962018106663373002571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2513292400541968885023205977949557299816763083989444144149114289116358034775478962018106663373002571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7539877201625906655069617933848671899450289251968332432447342867349074104326436886054319990119007713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2513292400541968885023205977949557299816763083989444144149114289116358034775478962018106663373002571 + (6740992521315041691094073699402229590443348308076079694121496590928261432536608050237353494796320 : Int) * 3) * (7539877201625906655069617933848671899450289251968332432447342867349074104326436886054319990119007713 : Int) = (2533515378105914010096488199047763988588093128913672383231478778889142819073088786168818723857391531 : Int) * 3 * 2513292400541968885023205977949557299816763083989444144149114289116358034775478962018106663373002571 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G007082P03LogY ^ 2) * q11EdgeS000G007082P03LogH2)) = N3.frac (2533515378105914010096488199047763988588093128913672383231478778889142819073088786168818723857391531) (7539877201625906655069617933848671899450289251968332432447342867349074104326436886054319990119007713) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7539877201625906655069617933848671899450289251968332432447342867349074104326436886054319990119007713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7539877201625906655069617933848671899450289251968332432447342867349074104326436886054319990119007713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2533515378105914010096488199047763988588093128913672383231478778889142819073088786168818723857391531 : Int) * 7539877201625906655069617933848671899450289251968332432447342867349074104326436886054319990119007713 = (2533515378105914010096488199047763988588093128913672383231478778889142819073088786168818723857391531 : Int) * 7539877201625906655069617933848671899450289251968332432447342867349074104326436886054319990119007713 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G007082P03LogY ^ 2) * q11EdgeS000G007082P03LogH2)) = q11EdgeS000G007082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G007082P03LogY ^ 2) 1 4 q11EdgeS000G007082P03LogH2 q11EdgeS000G007082P03LogH1 q11EdgeS000G007082P03LogH2_exact hBridge32
theorem q11EdgeS000G007082P03LogH0_exact : hsum (q11EdgeS000G007082P03LogY ^ 2) 0 6 = q11EdgeS000G007082P03LogH0 := by
  have hBridge1 : q11EdgeS000G007082P03LogY = N3.frac (-227253087705) (1971770167847) := rfl
  have hInt2 : (1971770167847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971770167847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3887877594811386552615409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227253087705 : Int) * (-227253087705 : Int) * (3887877594811386552615409 : Int) = (51643965871456422167025 : Int) * 1971770167847 * 1971770167847 := rfl
  have hBridge6 : (q11EdgeS000G007082P03LogY * q11EdgeS000G007082P03LogY) = N3.frac (51643965871456422167025) (3887877594811386552615409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P03LogY ^ 2) = (q11EdgeS000G007082P03LogY * q11EdgeS000G007082P03LogY) := pow_two q11EdgeS000G007082P03LogY
  have hBridge8 : (q11EdgeS000G007082P03LogY ^ 2) = N3.frac (51643965871456422167025) (3887877594811386552615409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082P03LogH0 = N3.frac (9814986807184083220097055202712682464507145006626859237627494485467699462111209694738415119028523853590165698307422298704964) (9771373213276845941317138519552337956174258994957612759393863480873327110492172625233354669793550419994340423570541331216539) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G007082P03LogH1 = N3.frac (2533515378105914010096488199047763988588093128913672383231478778889142819073088786168818723857391531) (7539877201625906655069617933848671899450289251968332432447342867349074104326436886054319990119007713) := rfl
  have hInt19 : (3887877594811386552615409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7539877201625906655069617933848671899450289251968332432447342867349074104326436886054319990119007713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9771373213276845941317138519552337956174258994957612759393863480873327110492172625233354669793550419994340423570541331216539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51643965871456422167025 : Int) * (2533515378105914010096488199047763988588093128913672383231478778889142819073088786168818723857391531 : Int) * (9771373213276845941317138519552337956174258994957612759393863480873327110492172625233354669793550419994340423570541331216539 : Int) = (43613593907237278779916683160344508332886011669246478233631004594372351619037069505060449234973433595825274736880967488425 : Int) * 3887877594811386552615409 * 7539877201625906655069617933848671899450289251968332432447342867349074104326436886054319990119007713 := rfl
  have hBridge23 : ((q11EdgeS000G007082P03LogY ^ 2) * q11EdgeS000G007082P03LogH1) = N3.frac (43613593907237278779916683160344508332886011669246478233631004594372351619037069505060449234973433595825274736880967488425) (9771373213276845941317138519552337956174258994957612759393863480873327110492172625233354669793550419994340423570541331216539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9771373213276845941317138519552337956174258994957612759393863480873327110492172625233354669793550419994340423570541331216539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9771373213276845941317138519552337956174258994957612759393863480873327110492172625233354669793550419994340423570541331216539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9771373213276845941317138519552337956174258994957612759393863480873327110492172625233354669793550419994340423570541331216539 + (43613593907237278779916683160344508332886011669246478233631004594372351619037069505060449234973433595825274736880967488425 : Int) * 1) * (9771373213276845941317138519552337956174258994957612759393863480873327110492172625233354669793550419994340423570541331216539 : Int) = (9814986807184083220097055202712682464507145006626859237627494485467699462111209694738415119028523853590165698307422298704964 : Int) * 1 * 9771373213276845941317138519552337956174258994957612759393863480873327110492172625233354669793550419994340423570541331216539 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G007082P03LogY ^ 2) * q11EdgeS000G007082P03LogH1)) = N3.frac (9814986807184083220097055202712682464507145006626859237627494485467699462111209694738415119028523853590165698307422298704964) (9771373213276845941317138519552337956174258994957612759393863480873327110492172625233354669793550419994340423570541331216539) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9771373213276845941317138519552337956174258994957612759393863480873327110492172625233354669793550419994340423570541331216539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9771373213276845941317138519552337956174258994957612759393863480873327110492172625233354669793550419994340423570541331216539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9814986807184083220097055202712682464507145006626859237627494485467699462111209694738415119028523853590165698307422298704964 : Int) * 9771373213276845941317138519552337956174258994957612759393863480873327110492172625233354669793550419994340423570541331216539 = (9814986807184083220097055202712682464507145006626859237627494485467699462111209694738415119028523853590165698307422298704964 : Int) * 9771373213276845941317138519552337956174258994957612759393863480873327110492172625233354669793550419994340423570541331216539 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G007082P03LogY ^ 2) * q11EdgeS000G007082P03LogH1)) = q11EdgeS000G007082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G007082P03LogY ^ 2) 0 5 q11EdgeS000G007082P03LogH1 q11EdgeS000G007082P03LogH0 q11EdgeS000G007082P03LogH1_exact hBridge32
theorem q11EdgeS000G007082P03LogP0_exact : (q11EdgeS000G007082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G007082P03LogP0 := by
  have hBridge1 : q11EdgeS000G007082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G007082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G007082P03LogP1_exact : (q11EdgeS000G007082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G007082P03LogP1 := by
  have hBridge1 : q11EdgeS000G007082P03LogP1 = N3.frac (51643965871456422167025) (3887877594811386552615409) := rfl
  have hBridge2 : q11EdgeS000G007082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G007082P03LogY = N3.frac (-227253087705) (1971770167847) := rfl
  have hInt4 : (1971770167847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971770167847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3887877594811386552615409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227253087705 : Int) * (-227253087705 : Int) * (3887877594811386552615409 : Int) = (51643965871456422167025 : Int) * 1971770167847 * 1971770167847 := rfl
  have hBridge8 : (q11EdgeS000G007082P03LogY * q11EdgeS000G007082P03LogY) = N3.frac (51643965871456422167025) (3887877594811386552615409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P03LogY ^ 2) = (q11EdgeS000G007082P03LogY * q11EdgeS000G007082P03LogY) := pow_two q11EdgeS000G007082P03LogY
  have hBridge10 : (q11EdgeS000G007082P03LogY ^ 2) = N3.frac (51643965871456422167025) (3887877594811386552615409) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3887877594811386552615409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3887877594811386552615409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (51643965871456422167025 : Int) * (3887877594811386552615409 : Int) = (51643965871456422167025 : Int) * 1 * 3887877594811386552615409 := rfl
  have hBridge15 : (q11EdgeS000G007082P03LogP0 * (q11EdgeS000G007082P03LogY ^ 2)) = N3.frac (51643965871456422167025) (3887877594811386552615409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3887877594811386552615409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3887877594811386552615409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (51643965871456422167025 : Int) * 3887877594811386552615409 = (51643965871456422167025 : Int) * 3887877594811386552615409 := rfl
  have hBridge19 : (q11EdgeS000G007082P03LogP0 * (q11EdgeS000G007082P03LogY ^ 2)) = q11EdgeS000G007082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P03LogY ^ 2) 0 q11EdgeS000G007082P03LogP0 q11EdgeS000G007082P03LogP1 q11EdgeS000G007082P03LogP0_exact hBridge19
theorem q11EdgeS000G007082P03LogP2_exact : (q11EdgeS000G007082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G007082P03LogP2 := by
  have hBridge1 : q11EdgeS000G007082P03LogP2 = N3.frac (2667099210932155690274422244402101796997350625) (15115592192236372032631049638257009877538264237281) := rfl
  have hBridge2 : q11EdgeS000G007082P03LogP1 = N3.frac (51643965871456422167025) (3887877594811386552615409) := rfl
  have hBridge3 : q11EdgeS000G007082P03LogY = N3.frac (-227253087705) (1971770167847) := rfl
  have hInt4 : (1971770167847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971770167847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3887877594811386552615409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227253087705 : Int) * (-227253087705 : Int) * (3887877594811386552615409 : Int) = (51643965871456422167025 : Int) * 1971770167847 * 1971770167847 := rfl
  have hBridge8 : (q11EdgeS000G007082P03LogY * q11EdgeS000G007082P03LogY) = N3.frac (51643965871456422167025) (3887877594811386552615409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P03LogY ^ 2) = (q11EdgeS000G007082P03LogY * q11EdgeS000G007082P03LogY) := pow_two q11EdgeS000G007082P03LogY
  have hBridge10 : (q11EdgeS000G007082P03LogY ^ 2) = N3.frac (51643965871456422167025) (3887877594811386552615409) := hBridge9.trans hBridge8
  have hInt11 : (3887877594811386552615409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3887877594811386552615409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15115592192236372032631049638257009877538264237281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (51643965871456422167025 : Int) * (51643965871456422167025 : Int) * (15115592192236372032631049638257009877538264237281 : Int) = (2667099210932155690274422244402101796997350625 : Int) * 3887877594811386552615409 * 3887877594811386552615409 := rfl
  have hBridge15 : (q11EdgeS000G007082P03LogP1 * (q11EdgeS000G007082P03LogY ^ 2)) = N3.frac (2667099210932155690274422244402101796997350625) (15115592192236372032631049638257009877538264237281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15115592192236372032631049638257009877538264237281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15115592192236372032631049638257009877538264237281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2667099210932155690274422244402101796997350625 : Int) * 15115592192236372032631049638257009877538264237281 = (2667099210932155690274422244402101796997350625 : Int) * 15115592192236372032631049638257009877538264237281 := rfl
  have hBridge19 : (q11EdgeS000G007082P03LogP1 * (q11EdgeS000G007082P03LogY ^ 2)) = q11EdgeS000G007082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P03LogY ^ 2) 1 q11EdgeS000G007082P03LogP1 q11EdgeS000G007082P03LogP2 q11EdgeS000G007082P03LogP1_exact hBridge19
theorem q11EdgeS000G007082P03LogP3_exact : (q11EdgeS000G007082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G007082P03LogP3 := by
  have hBridge1 : q11EdgeS000G007082P03LogP3 = N3.frac (137739580625168601766515031084555102522518817432570696785446238140625) (58767572216501719817113557305258966246673345566972122041192286101112862929) := rfl
  have hBridge2 : q11EdgeS000G007082P03LogP2 = N3.frac (2667099210932155690274422244402101796997350625) (15115592192236372032631049638257009877538264237281) := rfl
  have hBridge3 : q11EdgeS000G007082P03LogY = N3.frac (-227253087705) (1971770167847) := rfl
  have hInt4 : (1971770167847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971770167847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3887877594811386552615409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227253087705 : Int) * (-227253087705 : Int) * (3887877594811386552615409 : Int) = (51643965871456422167025 : Int) * 1971770167847 * 1971770167847 := rfl
  have hBridge8 : (q11EdgeS000G007082P03LogY * q11EdgeS000G007082P03LogY) = N3.frac (51643965871456422167025) (3887877594811386552615409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P03LogY ^ 2) = (q11EdgeS000G007082P03LogY * q11EdgeS000G007082P03LogY) := pow_two q11EdgeS000G007082P03LogY
  have hBridge10 : (q11EdgeS000G007082P03LogY ^ 2) = N3.frac (51643965871456422167025) (3887877594811386552615409) := hBridge9.trans hBridge8
  have hInt11 : (15115592192236372032631049638257009877538264237281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3887877594811386552615409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (58767572216501719817113557305258966246673345566972122041192286101112862929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2667099210932155690274422244402101796997350625 : Int) * (51643965871456422167025 : Int) * (58767572216501719817113557305258966246673345566972122041192286101112862929 : Int) = (137739580625168601766515031084555102522518817432570696785446238140625 : Int) * 15115592192236372032631049638257009877538264237281 * 3887877594811386552615409 := rfl
  have hBridge15 : (q11EdgeS000G007082P03LogP2 * (q11EdgeS000G007082P03LogY ^ 2)) = N3.frac (137739580625168601766515031084555102522518817432570696785446238140625) (58767572216501719817113557305258966246673345566972122041192286101112862929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (58767572216501719817113557305258966246673345566972122041192286101112862929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (58767572216501719817113557305258966246673345566972122041192286101112862929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137739580625168601766515031084555102522518817432570696785446238140625 : Int) * 58767572216501719817113557305258966246673345566972122041192286101112862929 = (137739580625168601766515031084555102522518817432570696785446238140625 : Int) * 58767572216501719817113557305258966246673345566972122041192286101112862929 := rfl
  have hBridge19 : (q11EdgeS000G007082P03LogP2 * (q11EdgeS000G007082P03LogY ^ 2)) = q11EdgeS000G007082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P03LogY ^ 2) 2 q11EdgeS000G007082P03LogP2 q11EdgeS000G007082P03LogP3 q11EdgeS000G007082P03LogP2_exact hBridge19
theorem q11EdgeS000G007082P03LogP4_exact : (q11EdgeS000G007082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G007082P03LogP4 := by
  have hBridge1 : q11EdgeS000G007082P03LogP4 = N3.frac (7113418200954927511124746733413529863461715692344309991096189196283103572103153269187890625) (228481127321997171365745997995414299983342098544494922195374026283305275888679905638009696670272961) := rfl
  have hBridge2 : q11EdgeS000G007082P03LogP3 = N3.frac (137739580625168601766515031084555102522518817432570696785446238140625) (58767572216501719817113557305258966246673345566972122041192286101112862929) := rfl
  have hBridge3 : q11EdgeS000G007082P03LogY = N3.frac (-227253087705) (1971770167847) := rfl
  have hInt4 : (1971770167847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971770167847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3887877594811386552615409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227253087705 : Int) * (-227253087705 : Int) * (3887877594811386552615409 : Int) = (51643965871456422167025 : Int) * 1971770167847 * 1971770167847 := rfl
  have hBridge8 : (q11EdgeS000G007082P03LogY * q11EdgeS000G007082P03LogY) = N3.frac (51643965871456422167025) (3887877594811386552615409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P03LogY ^ 2) = (q11EdgeS000G007082P03LogY * q11EdgeS000G007082P03LogY) := pow_two q11EdgeS000G007082P03LogY
  have hBridge10 : (q11EdgeS000G007082P03LogY ^ 2) = N3.frac (51643965871456422167025) (3887877594811386552615409) := hBridge9.trans hBridge8
  have hInt11 : (58767572216501719817113557305258966246673345566972122041192286101112862929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3887877594811386552615409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (228481127321997171365745997995414299983342098544494922195374026283305275888679905638009696670272961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137739580625168601766515031084555102522518817432570696785446238140625 : Int) * (51643965871456422167025 : Int) * (228481127321997171365745997995414299983342098544494922195374026283305275888679905638009696670272961 : Int) = (7113418200954927511124746733413529863461715692344309991096189196283103572103153269187890625 : Int) * 58767572216501719817113557305258966246673345566972122041192286101112862929 * 3887877594811386552615409 := rfl
  have hBridge15 : (q11EdgeS000G007082P03LogP3 * (q11EdgeS000G007082P03LogY ^ 2)) = N3.frac (7113418200954927511124746733413529863461715692344309991096189196283103572103153269187890625) (228481127321997171365745997995414299983342098544494922195374026283305275888679905638009696670272961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (228481127321997171365745997995414299983342098544494922195374026283305275888679905638009696670272961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (228481127321997171365745997995414299983342098544494922195374026283305275888679905638009696670272961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7113418200954927511124746733413529863461715692344309991096189196283103572103153269187890625 : Int) * 228481127321997171365745997995414299983342098544494922195374026283305275888679905638009696670272961 = (7113418200954927511124746733413529863461715692344309991096189196283103572103153269187890625 : Int) * 228481127321997171365745997995414299983342098544494922195374026283305275888679905638009696670272961 := rfl
  have hBridge19 : (q11EdgeS000G007082P03LogP3 * (q11EdgeS000G007082P03LogY ^ 2)) = q11EdgeS000G007082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P03LogY ^ 2) 3 q11EdgeS000G007082P03LogP3 q11EdgeS000G007082P03LogP4 q11EdgeS000G007082P03LogP3_exact hBridge19
theorem q11EdgeS000G007082P03LogP5_exact : (q11EdgeS000G007082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G007082P03LogP5 := by
  have hBridge1 : q11EdgeS000G007082P03LogP5 = N3.frac (367365126799513217744040318062906418297425028406270429805640146899568002059840362333193338875939309575951181640625) (888306655752440540119739865413848905106750817723419341763078498261211555499288420475759515435777310908576402142776484656049) := rfl
  have hBridge2 : q11EdgeS000G007082P03LogP4 = N3.frac (7113418200954927511124746733413529863461715692344309991096189196283103572103153269187890625) (228481127321997171365745997995414299983342098544494922195374026283305275888679905638009696670272961) := rfl
  have hBridge3 : q11EdgeS000G007082P03LogY = N3.frac (-227253087705) (1971770167847) := rfl
  have hInt4 : (1971770167847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971770167847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3887877594811386552615409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227253087705 : Int) * (-227253087705 : Int) * (3887877594811386552615409 : Int) = (51643965871456422167025 : Int) * 1971770167847 * 1971770167847 := rfl
  have hBridge8 : (q11EdgeS000G007082P03LogY * q11EdgeS000G007082P03LogY) = N3.frac (51643965871456422167025) (3887877594811386552615409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P03LogY ^ 2) = (q11EdgeS000G007082P03LogY * q11EdgeS000G007082P03LogY) := pow_two q11EdgeS000G007082P03LogY
  have hBridge10 : (q11EdgeS000G007082P03LogY ^ 2) = N3.frac (51643965871456422167025) (3887877594811386552615409) := hBridge9.trans hBridge8
  have hInt11 : (228481127321997171365745997995414299983342098544494922195374026283305275888679905638009696670272961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3887877594811386552615409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (888306655752440540119739865413848905106750817723419341763078498261211555499288420475759515435777310908576402142776484656049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7113418200954927511124746733413529863461715692344309991096189196283103572103153269187890625 : Int) * (51643965871456422167025 : Int) * (888306655752440540119739865413848905106750817723419341763078498261211555499288420475759515435777310908576402142776484656049 : Int) = (367365126799513217744040318062906418297425028406270429805640146899568002059840362333193338875939309575951181640625 : Int) * 228481127321997171365745997995414299983342098544494922195374026283305275888679905638009696670272961 * 3887877594811386552615409 := rfl
  have hBridge15 : (q11EdgeS000G007082P03LogP4 * (q11EdgeS000G007082P03LogY ^ 2)) = N3.frac (367365126799513217744040318062906418297425028406270429805640146899568002059840362333193338875939309575951181640625) (888306655752440540119739865413848905106750817723419341763078498261211555499288420475759515435777310908576402142776484656049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (888306655752440540119739865413848905106750817723419341763078498261211555499288420475759515435777310908576402142776484656049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (888306655752440540119739865413848905106750817723419341763078498261211555499288420475759515435777310908576402142776484656049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (367365126799513217744040318062906418297425028406270429805640146899568002059840362333193338875939309575951181640625 : Int) * 888306655752440540119739865413848905106750817723419341763078498261211555499288420475759515435777310908576402142776484656049 = (367365126799513217744040318062906418297425028406270429805640146899568002059840362333193338875939309575951181640625 : Int) * 888306655752440540119739865413848905106750817723419341763078498261211555499288420475759515435777310908576402142776484656049 := rfl
  have hBridge19 : (q11EdgeS000G007082P03LogP4 * (q11EdgeS000G007082P03LogY ^ 2)) = q11EdgeS000G007082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P03LogY ^ 2) 4 q11EdgeS000G007082P03LogP4 q11EdgeS000G007082P03LogP5 q11EdgeS000G007082P03LogP4_exact hBridge19
theorem q11EdgeS000G007082P03LogP6_exact : (q11EdgeS000G007082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G007082P03LogP6 := by
  have hBridge1 : q11EdgeS000G007082P03LogP6 = N3.frac (18972192070797321663849857525246589461368310091903727441721643041458784788437293534580212725255224495625777704319597259259398457275390625) (3453627544221744861825090305993805772355604589366073226665527473200538003224147747806914452296670053422218793700792356936466622324142437698742459041) := rfl
  have hBridge2 : q11EdgeS000G007082P03LogP5 = N3.frac (367365126799513217744040318062906418297425028406270429805640146899568002059840362333193338875939309575951181640625) (888306655752440540119739865413848905106750817723419341763078498261211555499288420475759515435777310908576402142776484656049) := rfl
  have hBridge3 : q11EdgeS000G007082P03LogY = N3.frac (-227253087705) (1971770167847) := rfl
  have hInt4 : (1971770167847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971770167847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3887877594811386552615409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227253087705 : Int) * (-227253087705 : Int) * (3887877594811386552615409 : Int) = (51643965871456422167025 : Int) * 1971770167847 * 1971770167847 := rfl
  have hBridge8 : (q11EdgeS000G007082P03LogY * q11EdgeS000G007082P03LogY) = N3.frac (51643965871456422167025) (3887877594811386552615409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P03LogY ^ 2) = (q11EdgeS000G007082P03LogY * q11EdgeS000G007082P03LogY) := pow_two q11EdgeS000G007082P03LogY
  have hBridge10 : (q11EdgeS000G007082P03LogY ^ 2) = N3.frac (51643965871456422167025) (3887877594811386552615409) := hBridge9.trans hBridge8
  have hInt11 : (888306655752440540119739865413848905106750817723419341763078498261211555499288420475759515435777310908576402142776484656049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3887877594811386552615409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3453627544221744861825090305993805772355604589366073226665527473200538003224147747806914452296670053422218793700792356936466622324142437698742459041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (367365126799513217744040318062906418297425028406270429805640146899568002059840362333193338875939309575951181640625 : Int) * (51643965871456422167025 : Int) * (3453627544221744861825090305993805772355604589366073226665527473200538003224147747806914452296670053422218793700792356936466622324142437698742459041 : Int) = (18972192070797321663849857525246589461368310091903727441721643041458784788437293534580212725255224495625777704319597259259398457275390625 : Int) * 888306655752440540119739865413848905106750817723419341763078498261211555499288420475759515435777310908576402142776484656049 * 3887877594811386552615409 := rfl
  have hBridge15 : (q11EdgeS000G007082P03LogP5 * (q11EdgeS000G007082P03LogY ^ 2)) = N3.frac (18972192070797321663849857525246589461368310091903727441721643041458784788437293534580212725255224495625777704319597259259398457275390625) (3453627544221744861825090305993805772355604589366073226665527473200538003224147747806914452296670053422218793700792356936466622324142437698742459041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3453627544221744861825090305993805772355604589366073226665527473200538003224147747806914452296670053422218793700792356936466622324142437698742459041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3453627544221744861825090305993805772355604589366073226665527473200538003224147747806914452296670053422218793700792356936466622324142437698742459041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18972192070797321663849857525246589461368310091903727441721643041458784788437293534580212725255224495625777704319597259259398457275390625 : Int) * 3453627544221744861825090305993805772355604589366073226665527473200538003224147747806914452296670053422218793700792356936466622324142437698742459041 = (18972192070797321663849857525246589461368310091903727441721643041458784788437293534580212725255224495625777704319597259259398457275390625 : Int) * 3453627544221744861825090305993805772355604589366073226665527473200538003224147747806914452296670053422218793700792356936466622324142437698742459041 := rfl
  have hBridge19 : (q11EdgeS000G007082P03LogP5 * (q11EdgeS000G007082P03LogY ^ 2)) = q11EdgeS000G007082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P03LogY ^ 2) 5 q11EdgeS000G007082P03LogP5 q11EdgeS000G007082P03LogP6 q11EdgeS000G007082P03LogP5_exact hBridge19
def q11EdgeS000G007082P03LogPositive : QI := ⟨((634835389523 : Rat) / 549755813888), ((1269670779051 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G007082P03LogPositive_exact : logPos q11EdgeS000G007082P03LogArgument q11EdgeS000G007082P03LogK = q11EdgeS000G007082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G007082P03LogArgument q11EdgeS000G007082P03LogK q11EdgeS000G007082P03LogDown q11EdgeS000G007082P03LogUp q11EdgeS000G007082P03LogY q11EdgeS000G007082P03LogH0 q11EdgeS000G007082P03LogP6 q11EdgeS000G007082P03LogPositive
    q11EdgeS000G007082P03LogDown_exact q11EdgeS000G007082P03LogUp_exact q11EdgeS000G007082P03LogY_exact q11EdgeS000G007082P03LogH0_exact q11EdgeS000G007082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082P03LogDown = N3.frac (872258540071) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G007082P03LogUp = N3.frac (109032317509) (137438953472) := rfl
  have hBridge6 : q11EdgeS000G007082P03LogY = N3.frac (-227253087705) (1971770167847) := rfl
  have hBridge7 : q11EdgeS000G007082P03LogH0 = N3.frac (9814986807184083220097055202712682464507145006626859237627494485467699462111209694738415119028523853590165698307422298704964) (9771373213276845941317138519552337956174258994957612759393863480873327110492172625233354669793550419994340423570541331216539) := rfl
  have hBridge8 : q11EdgeS000G007082P03LogP6 = N3.frac (18972192070797321663849857525246589461368310091903727441721643041458784788437293534580212725255224495625777704319597259259398457275390625) (3453627544221744861825090305993805772355604589366073226665527473200538003224147747806914452296670053422218793700792356936466622324142437698742459041) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (872258540071 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 872258540070 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G007082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1971770167847 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1971770167846 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-227253087705 : Int) * 1 < (0 : Int) * 1971770167847 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 227253087704 rfl
  have hBridge16 : q11EdgeS000G007082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G007082P03LogY) = N3.frac (227253087705) (1971770167847) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-227253087705) (1971770167847))
  have hInt18 : (1971770167847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (9771373213276845941317138519552337956174258994957612759393863480873327110492172625233354669793550419994340423570541331216539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19266902200838566250589654930955462503146987588468421637240467021663403870800486732036070364801710172470297961773743355697485924732421533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-227253087705 : Int) * (9814986807184083220097055202712682464507145006626859237627494485467699462111209694738415119028523853590165698307422298704964 : Int) * (19266902200838566250589654930955462503146987588468421637240467021663403870800486732036070364801710172470297961773743355697485924732421533 : Int) = (-2230486057716422388096734904594291782022457773790126448537250440425394953807740061222035328077287145696610504562939209700071891810867620 : Int) * 1971770167847 * 9771373213276845941317138519552337956174258994957612759393863480873327110492172625233354669793550419994340423570541331216539 := rfl
  have hBridge22 : (q11EdgeS000G007082P03LogY * q11EdgeS000G007082P03LogH0) = N3.frac (-2230486057716422388096734904594291782022457773790126448537250440425394953807740061222035328077287145696610504562939209700071891810867620) (19266902200838566250589654930955462503146987588468421637240467021663403870800486732036070364801710172470297961773743355697485924732421533) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (19266902200838566250589654930955462503146987588468421637240467021663403870800486732036070364801710172470297961773743355697485924732421533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19266902200838566250589654930955462503146987588468421637240467021663403870800486732036070364801710172470297961773743355697485924732421533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2230486057716422388096734904594291782022457773790126448537250440425394953807740061222035328077287145696610504562939209700071891810867620 : Int) * (19266902200838566250589654930955462503146987588468421637240467021663403870800486732036070364801710172470297961773743355697485924732421533 : Int) = (-4460972115432844776193469809188583564044915547580252897074500880850789907615480122444070656154574291393221009125878419400143783621735240 : Int) * 1 * 19266902200838566250589654930955462503146987588468421637240467021663403870800486732036070364801710172470297961773743355697485924732421533 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G007082P03LogY * q11EdgeS000G007082P03LogH0)) = N3.frac (-4460972115432844776193469809188583564044915547580252897074500880850789907615480122444070656154574291393221009125878419400143783621735240) (19266902200838566250589654930955462503146987588468421637240467021663403870800486732036070364801710172470297961773743355697485924732421533) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1971770167847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3453627544221744861825090305993805772355604589366073226665527473200538003224147747806914452296670053422218793700792356936466622324142437698742459041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6809759762551132281188068135405338997899927933745505717469579981961414612907980031856766735752175185875506807614569211933511526615187491621585158884098092654727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (227253087705 : Int) * (18972192070797321663849857525246589461368310091903727441721643041458784788437293534580212725255224495625777704319597259259398457275390625 : Int) * (6809759762551132281188068135405338997899927933745505717469579981961414612907980031856766735752175185875506807614569211933511526615187491621585158884098092654727 : Int) = (4311489228621009309353968200136617446616461282623034382729983822297336170669460137506786532809982600813909249498574993308753700956746041041259765625 : Int) * 1971770167847 * 3453627544221744861825090305993805772355604589366073226665527473200538003224147747806914452296670053422218793700792356936466622324142437698742459041 := rfl
  have hBridge32 : ((-q11EdgeS000G007082P03LogY) * q11EdgeS000G007082P03LogP6) = N3.frac (4311489228621009309353968200136617446616461282623034382729983822297336170669460137506786532809982600813909249498574993308753700956746041041259765625) (6809759762551132281188068135405338997899927933745505717469579981961414612907980031856766735752175185875506807614569211933511526615187491621585158884098092654727) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1971770167847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1971770167847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3887877594811386552615409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-227253087705 : Int) * (-227253087705 : Int) * (3887877594811386552615409 : Int) = (51643965871456422167025 : Int) * 1971770167847 * 1971770167847 := rfl
  have hBridge37 : (q11EdgeS000G007082P03LogY * q11EdgeS000G007082P03LogY) = N3.frac (51643965871456422167025) (3887877594811386552615409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G007082P03LogY ^ 2) = (q11EdgeS000G007082P03LogY * q11EdgeS000G007082P03LogY) := pow_two q11EdgeS000G007082P03LogY
  have hBridge39 : (q11EdgeS000G007082P03LogY ^ 2) = N3.frac (51643965871456422167025) (3887877594811386552615409) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3887877594811386552615409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3887877594811386552615409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3887877594811386552615409 - (51643965871456422167025 : Int) * 1) * (3887877594811386552615409 : Int) = (3836233628939930130448384 : Int) * 1 * 3887877594811386552615409 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G007082P03LogY ^ 2)) = N3.frac (3836233628939930130448384) (3887877594811386552615409) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6809759762551132281188068135405338997899927933745505717469579981961414612907980031856766735752175185875506807614569211933511526615187491621585158884098092654727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3887877594811386552615409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6719303468032150868071669039672591822770730031375981059364842331289474927494129096524556947430681121915883373929079307899082963974047701224898949054791944241152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3836233628939930130448384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (4311489228621009309353968200136617446616461282623034382729983822297336170669460137506786532809982600813909249498574993308753700956746041041259765625 : Int) * 3887877594811386552615409 * (6719303468032150868071669039672591822770730031375981059364842331289474927494129096524556947430681121915883373929079307899082963974047701224898949054791944241152 : Int) = (4311489228621009309353968200136617446616461282623034382729983822297336170669460137506786532809982600813909249498574993308753700956746041041259765625 : Int) * 6809759762551132281188068135405338997899927933745505717469579981961414612907980031856766735752175185875506807614569211933511526615187491621585158884098092654727 * (3836233628939930130448384 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G007082P03LogY) * q11EdgeS000G007082P03LogP6) / ((1 : Rat) - (q11EdgeS000G007082P03LogY ^ 2))) = N3.frac (4311489228621009309353968200136617446616461282623034382729983822297336170669460137506786532809982600813909249498574993308753700956746041041259765625) (6719303468032150868071669039672591822770730031375981059364842331289474927494129096524556947430681121915883373929079307899082963974047701224898949054791944241152) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (6719303468032150868071669039672591822770730031375981059364842331289474927494129096524556947430681121915883373929079307899082963974047701224898949054791944241152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3359651734016075434035834519836295911385365015687990529682421165644737463747064548262278473715340560957941686964539653949541481987023850612449474527395972120576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (4311489228621009309353968200136617446616461282623034382729983822297336170669460137506786532809982600813909249498574993308753700956746041041259765625 : Int) * (3359651734016075434035834519836295911385365015687990529682421165644737463747064548262278473715340560957941686964539653949541481987023850612449474527395972120576 : Int) = (4311489228621009309353968200136617446616461282623034382729983822297336170669460137506786532809982600813909249498574993308753700956746041041259765625 : Int) * 1 * 6719303468032150868071669039672591822770730031375981059364842331289474927494129096524556947430681121915883373929079307899082963974047701224898949054791944241152 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G007082P03LogY) * q11EdgeS000G007082P03LogP6) / ((1 : Rat) - (q11EdgeS000G007082P03LogY ^ 2)))) = N3.frac (4311489228621009309353968200136617446616461282623034382729983822297336170669460137506786532809982600813909249498574993308753700956746041041259765625) (3359651734016075434035834519836295911385365015687990529682421165644737463747064548262278473715340560957941686964539653949541481987023850612449474527395972120576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G007082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G007082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G007082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G007082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((109032317509 : Int) * 1099511627776 - (872258540071 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G007082P03LogUp - q11EdgeS000G007082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (872258540071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (872258540071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (872258540071 : Int) = (1 : Int) * 1099511627776 * (872258540071 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G007082P03LogUp - q11EdgeS000G007082P03LogDown) / q11EdgeS000G007082P03LogDown) = N3.frac (1) (872258540071) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (19266902200838566250589654930955462503146987588468421637240467021663403870800486732036070364801710172470297961773743355697485924732421533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3359651734016075434035834519836295911385365015687990529682421165644737463747064548262278473715340560957941686964539653949541481987023850612449474527395972120576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (36956169074176829774394179718199255025239015172567895826506632822092112101217710030885063210868746170537358556609936193444956301857262356736944219801355693326336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-4460972115432844776193469809188583564044915547580252897074500880850789907615480122444070656154574291393221009125878419400143783621735240 : Int) * 3359651734016075434035834519836295911385365015687990529682421165644737463747064548262278473715340560957941686964539653949541481987023850612449474527395972120576 - (4311489228621009309353968200136617446616461282623034382729983822297336170669460137506786532809982600813909249498574993308753700956746041041259765625 : Int) * 19266902200838566250589654930955462503146987588468421637240467021663403870800486732036070364801710172470297961773743355697485924732421533) * (36956169074176829774394179718199255025239015172567895826506632822092112101217710030885063210868746170537358556609936193444956301857262356736944219801355693326336 : Int) = (-8556665623540815885776291119290682308755317810332388494988086780360908742836555003133668163405441527589640757277898212164881959342259239292141339068568524347955 : Int) * 19266902200838566250589654930955462503146987588468421637240467021663403870800486732036070364801710172470297961773743355697485924732421533 * 3359651734016075434035834519836295911385365015687990529682421165644737463747064548262278473715340560957941686964539653949541481987023850612449474527395972120576 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G007082P03LogY * q11EdgeS000G007082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G007082P03LogY) * q11EdgeS000G007082P03LogP6) / ((1 : Rat) - (q11EdgeS000G007082P03LogY ^ 2))))) = N3.frac (-8556665623540815885776291119290682308755317810332388494988086780360908742836555003133668163405441527589640757277898212164881959342259239292141339068568524347955) (36956169074176829774394179718199255025239015172567895826506632822092112101217710030885063210868746170537358556609936193444956301857262356736944219801355693326336) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G007082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (36956169074176829774394179718199255025239015172567895826506632822092112101217710030885063210868746170537358556609936193444956301857262356736944219801355693326336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (17622074639404692542264070376491191399211413942607829964879337702795082140549521460955173116144536099690131452851265045855024481705313852661583051586797568000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-8556665623540815885776291119290682308755317810332388494988086780360908742836555003133668163405441527589640757277898212164881959342259239292141339068568524347955 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 36956169074176829774394179718199255025239015172567895826506632822092112101217710030885063210868746170537358556609936193444956301857262356736944219801355693326336) * (17622074639404692542264070376491191399211413942607829964879337702795082140549521460955173116144536099690131452851265045855024481705313852661583051586797568000000000000000000000 : Int) = (20349246584216981853180053418190912638186055191843803976408659439813627526811436077299367001301591244146778470383142101786316107368110436485104599332752668823105707271737836337 : Int) * 36956169074176829774394179718199255025239015172567895826506632822092112101217710030885063210868746170537358556609936193444956301857262356736944219801355693326336 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G007082P03LogY * q11EdgeS000G007082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G007082P03LogY) * q11EdgeS000G007082P03LogP6) / ((1 : Rat) - (q11EdgeS000G007082P03LogY ^ 2))))) + ((q11EdgeS000G007082P03LogK : Rat) * L2.lo)) = N3.frac (20349246584216981853180053418190912638186055191843803976408659439813627526811436077299367001301591244146778470383142101786316107368110436485104599332752668823105707271737836337) (17622074639404692542264070376491191399211413942607829964879337702795082140549521460955173116144536099690131452851265045855024481705313852661583051586797568000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (19266902200838566250589654930955462503146987588468421637240467021663403870800486732036070364801710172470297961773743355697485924732421533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3359651734016075434035834519836295911385365015687990529682421165644737463747064548262278473715340560957941686964539653949541481987023850612449474527395972120576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (36956169074176829774394179718199255025239015172567895826506632822092112101217710030885063210868746170537358556609936193444956301857262356736944219801355693326336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-4460972115432844776193469809188583564044915547580252897074500880850789907615480122444070656154574291393221009125878419400143783621735240 : Int) * 3359651734016075434035834519836295911385365015687990529682421165644737463747064548262278473715340560957941686964539653949541481987023850612449474527395972120576 + (4311489228621009309353968200136617446616461282623034382729983822297336170669460137506786532809982600813909249498574993308753700956746041041259765625 : Int) * 19266902200838566250589654930955462503146987588468421637240467021663403870800486732036070364801710172470297961773743355697485924732421533) * (36956169074176829774394179718199255025239015172567895826506632822092112101217710030885063210868746170537358556609936193444956301857262356736944219801355693326336 : Int) = (-8556665623445963122746628914484895008352312226506826346770380023940849098746013607378940040380292223867821140059992208675913309489466657871092926165660809504205 : Int) * 19266902200838566250589654930955462503146987588468421637240467021663403870800486732036070364801710172470297961773743355697485924732421533 * 3359651734016075434035834519836295911385365015687990529682421165644737463747064548262278473715340560957941686964539653949541481987023850612449474527395972120576 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G007082P03LogY * q11EdgeS000G007082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G007082P03LogY) * q11EdgeS000G007082P03LogP6) / ((1 : Rat) - (q11EdgeS000G007082P03LogY ^ 2))))) = N3.frac (-8556665623445963122746628914484895008352312226506826346770380023940849098746013607378940040380292223867821140059992208675913309489466657871092926165660809504205) (36956169074176829774394179718199255025239015172567895826506632822092112101217710030885063210868746170537358556609936193444956301857262356736944219801355693326336) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (36956169074176829774394179718199255025239015172567895826506632822092112101217710030885063210868746170537358556609936193444956301857262356736944219801355693326336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (872258540071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (36956169074176829774394179718199255025239015172567895826506632822092112101217710030885063210868746170537358556609936193444956301857262356736944219801355693326336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-8556665623445963122746628914484895008352312226506826346770380023940849098746013607378940040380292223867821140059992208675913309489466657871092926165660809504205 : Int) * 872258540071 + (1 : Int) * 36956169074176829774394179718199255025239015172567895826506632822092112101217710030885063210868746170537358556609936193444956301857262356736944219801355693326336) * (36956169074176829774394179718199255025239015172567895826506632822092112101217710030885063210868746170537358556609936193444956301857262356736944219801355693326336 : Int) = (-8556665623403594756744538896784127311126390255571238195078404457778577568994558455688634555654544082960721935085589418645990142326987043245226139331678762902989 : Int) * 36956169074176829774394179718199255025239015172567895826506632822092112101217710030885063210868746170537358556609936193444956301857262356736944219801355693326336 * 872258540071 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G007082P03LogY * q11EdgeS000G007082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G007082P03LogY) * q11EdgeS000G007082P03LogP6) / ((1 : Rat) - (q11EdgeS000G007082P03LogY ^ 2))))) + ((q11EdgeS000G007082P03LogUp - q11EdgeS000G007082P03LogDown) / q11EdgeS000G007082P03LogDown)) = N3.frac (-8556665623403594756744538896784127311126390255571238195078404457778577568994558455688634555654544082960721935085589418645990142326987043245226139331678762902989) (36956169074176829774394179718199255025239015172567895826506632822092112101217710030885063210868746170537358556609936193444956301857262356736944219801355693326336) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G007082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (36956169074176829774394179718199255025239015172567895826506632822092112101217710030885063210868746170537358556609936193444956301857262356736944219801355693326336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (17622074639404692542264070376491191399211413942607829964879337702795082140549521460955173116144536099690131452851265045855024481705313852661583051586797568000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-8556665623403594756744538896784127311126390255571238195078404457778577568994558455688634555654544082960721935085589418645990142326987043245226139331678762902989 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 36956169074176829774394179718199255025239015172567895826506632822092112101217710030885063210868746170537358556609936193444956301857262356736944219801355693326336) * (17622074639404692542264070376491191399211413942607829964879337702795082140549521460955173116144536099690131452851265045855024481705313852661583051586797568000000000000000000000 : Int) = (20349246584282413986428222630844506014907301870290358546587721497750995426465352347121114701016887448089405875842568164303466287292356303467471691627733808081700167015048150223 : Int) * 36956169074176829774394179718199255025239015172567895826506632822092112101217710030885063210868746170537358556609936193444956301857262356736944219801355693326336 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G007082P03LogY * q11EdgeS000G007082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G007082P03LogY) * q11EdgeS000G007082P03LogP6) / ((1 : Rat) - (q11EdgeS000G007082P03LogY ^ 2))))) + ((q11EdgeS000G007082P03LogUp - q11EdgeS000G007082P03LogDown) / q11EdgeS000G007082P03LogDown)) + ((q11EdgeS000G007082P03LogK : Rat) * L2.hi)) = N3.frac (20349246584282413986428222630844506014907301870290358546587721497750995426465352347121114701016887448089405875842568164303466287292356303467471691627733808081700167015048150223) (17622074639404692542264070376491191399211413942607829964879337702795082140549521460955173116144536099690131452851265045855024481705313852661583051586797568000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (17622074639404692542264070376491191399211413942607829964879337702795082140549521460955173116144536099690131452851265045855024481705313852661583051586797568000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1269670779046 : Int) * 17622074639404692542264070376491191399211413942607829964879337702795082140549521460955173116144536099690131452851265045855024481705313852661583051586797568000000000000000000000 ≤ (20349246584216981853180053418190912638186055191843803976408659439813627526811436077299367001301591244146778470383142101786316107368110436485104599332752668823105707271737836337 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7906077967325060275181696149509349362287064473095122755157950982730984490148451996503909920973907297626469987212453674610879346303404286139895717643042274064228391223151296512 rfl
  have hInt115 : (20349246584216981853180053418190912638186055191843803976408659439813627526811436077299367001301591244146778470383142101786316107368110436485104599332752668823105707271737836337 : Int) * 1099511627776 < ((1269670779046 : Int)+1) * 17622074639404692542264070376491191399211413942607829964879337702795082140549521460955173116144536099690131452851265045855024481705313852661583051586797568000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9715996672079632267082374226981842036924349469512707209721386720064097650401069464451263195170628802063661465638811371244145135401909566521687333943755293935771608776848703487 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G007082P03LogY * q11EdgeS000G007082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G007082P03LogY) * q11EdgeS000G007082P03LogP6) / ((1 : Rat) - (q11EdgeS000G007082P03LogY ^ 2))))) + ((q11EdgeS000G007082P03LogK : Rat) * L2.lo))) = N3.frac (1269670779046) 1099511627776 := root129_rdn_cert (1269670779046 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (17622074639404692542264070376491191399211413942607829964879337702795082140549521460955173116144536099690131452851265045855024481705313852661583051586797568000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1269670779051 : Int)-1) * 17622074639404692542264070376491191399211413942607829964879337702795082140549521460955173116144536099690131452851265045855024481705313852661583051586797568000000000000000000000 < (20349246584282413986428222630844506014907301870290358546587721497750995426465352347121114701016887448089405875842568164303466287292356303467471691627733808081700167015048150223 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9361170746256951282766164697934904988245879179056354011276400576998360812870204831832198419347690389827043296757527736349630994504963614324303492731984232286654738708507394047 rfl
  have hInt119 : (20349246584282413986428222630844506014907301870290358546587721497750995426465352347121114701016887448089405875842568164303466287292356303467471691627733808081700167015048150223 : Int) * 1099511627776 ≤ (1269670779051 : Int) * 17622074639404692542264070376491191399211413942607829964879337702795082140549521460955173116144536099690131452851265045855024481705313852661583051586797568000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8260903893147741259497905678556286410965534763551475953602937125796721327679316629122974696796845709863088156093737309505393487200350238337279558854813335713345261291492605952 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G007082P03LogY * q11EdgeS000G007082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G007082P03LogY) * q11EdgeS000G007082P03LogP6) / ((1 : Rat) - (q11EdgeS000G007082P03LogY ^ 2))))) + ((q11EdgeS000G007082P03LogUp - q11EdgeS000G007082P03LogDown) / q11EdgeS000G007082P03LogDown)) + ((q11EdgeS000G007082P03LogK : Rat) * L2.hi))) = N3.frac (1269670779051) 1099511627776 := root129_rup_cert (1269670779051 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G007082P03LogPositive.lo = N3.frac (634835389523) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G007082P03LogPositive.hi = N3.frac (1269670779051) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1269670779046 : Int) * 549755813888 = (634835389523 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G007082P03LogY * q11EdgeS000G007082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G007082P03LogY) * q11EdgeS000G007082P03LogP6) / ((1 : Rat) - (q11EdgeS000G007082P03LogY ^ 2))))) + ((q11EdgeS000G007082P03LogK : Rat) * L2.lo))) = q11EdgeS000G007082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1269670779051 : Int) * 1099511627776 = (1269670779051 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G007082P03LogY * q11EdgeS000G007082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G007082P03LogY) * q11EdgeS000G007082P03LogP6) / ((1 : Rat) - (q11EdgeS000G007082P03LogY ^ 2))))) + ((q11EdgeS000G007082P03LogUp - q11EdgeS000G007082P03LogDown) / q11EdgeS000G007082P03LogDown)) + ((q11EdgeS000G007082P03LogK : Rat) * L2.hi))) = q11EdgeS000G007082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G007082P03LogValue : QI := ⟨((634835389523 : Rat) / 549755813888), ((1269670779051 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G007082P03LogValue_exact : logI q11EdgeS000G007082P03LogArgument = q11EdgeS000G007082P03LogValue := by
  refine q11LogI082_exact q11EdgeS000G007082P03LogArgument q11EdgeS000G007082P03LogK q11EdgeS000G007082P03LogPositive q11EdgeS000G007082P03LogValue q11EdgeS000G007082P03LogK_exact q11EdgeS000G007082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082P03LogArgument = N3.frac (4958543906397488717575867280559893585333121) (1562603411563178983360921224630025876562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1562603411563178983360921224630025876562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1562603411563178983360921224630025876562499 rfl
  have hInt7 : (0 : Int) * 1562603411563178983360921224630025876562500 < (4958543906397488717575867280559893585333121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4958543906397488717575867280559893585333120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G007082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G007082P03LogPositive.lo = N3.frac (634835389523) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G007082P03LogPositive.hi = N3.frac (1269670779051) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G007082P03LogValue.lo = N3.frac (634835389523) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G007082P03LogValue.hi = N3.frac (1269670779051) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (634835389523 : Int) * 549755813888 = (634835389523 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G007082P03LogPositive.lo = q11EdgeS000G007082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1269670779051 : Int) * 1099511627776 = (1269670779051 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G007082P03LogPositive.hi = q11EdgeS000G007082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G007082P03AtanMagnitude : Rat := ((742239311557676258837 : Rat) / 5488835162500000000)
def q11EdgeS000G007082P03AtanReduced : Rat := ((5488835162500000000 : Rat) / 742239311557676258837)
def q11EdgeS000G007082P03AtanRatio : Rat := ((5488835162500000000 : Rat) / 742239311557676258837)
def q11EdgeS000G007082P03AtanDown : Rat := ((8130852125 : Rat) / 1099511627776)
def q11EdgeS000G007082P03AtanUp : Rat := ((4065426063 : Rat) / 549755813888)
def q11EdgeS000G007082P03AtanIndex : Nat := 0
theorem q11EdgeS000G007082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G007082P03AtanArgument = q11EdgeS000G007082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS000G007082P03AtanArgument = N3.frac (742239311557676258837) (5488835162500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5488835162500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5488835162499999999 rfl
  have hInt5 : (0 : Int) * 5488835162500000000 ≤ (742239311557676258837 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 742239311557676258837 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G007082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G007082P03AtanMagnitude = N3.frac (742239311557676258837) (5488835162500000000) := rfl
  have hInt8 : (5488835162500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5488835162500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (742239311557676258837 : Int) * 5488835162500000000 = (742239311557676258837 : Int) * 5488835162500000000 := rfl
  have hBridge11 : q11EdgeS000G007082P03AtanArgument = q11EdgeS000G007082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G007082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS000G007082P03AtanMagnitude = q11EdgeS000G007082P03AtanReduced := by
  have hBridge1 : q11EdgeS000G007082P03AtanMagnitude = N3.frac (742239311557676258837) (5488835162500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5488835162500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5488835162499999999 rfl
  have hInt5 : (1 : Int) * 5488835162500000000 < (742239311557676258837 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 736750476395176258836 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G007082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (5488835162500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (742239311557676258837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (742239311557676258837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 5488835162500000000 * (742239311557676258837 : Int) = (5488835162500000000 : Int) * 1 * (742239311557676258837 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G007082P03AtanMagnitude) = N3.frac (5488835162500000000) (742239311557676258837) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G007082P03AtanReduced = N3.frac (5488835162500000000) (742239311557676258837) := rfl
  have hInt14 : (742239311557676258837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (742239311557676258837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5488835162500000000 : Int) * 742239311557676258837 = (5488835162500000000 : Int) * 742239311557676258837 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G007082P03AtanMagnitude) = q11EdgeS000G007082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G007082P03AtanIndex_exact : atIdx q11EdgeS000G007082P03AtanReduced = q11EdgeS000G007082P03AtanIndex := by
  have hBridge1 : q11EdgeS000G007082P03AtanReduced = N3.frac (5488835162500000000) (742239311557676258837) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (742239311557676258837 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 742239311557676258836 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (5488835162500000000 : Int) * 8 < (1 : Int) * 742239311557676258837 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 698328630257676258836 rfl
  have hBridge13 : q11EdgeS000G007082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G007082P03AtanIndex]
theorem q11EdgeS000G007082P03AtanRatio_exact : (q11EdgeS000G007082P03AtanReduced - (q11EdgeS000G007082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS000G007082P03AtanReduced * ((q11EdgeS000G007082P03AtanIndex : Rat) / 4)) = q11EdgeS000G007082P03AtanRatio := by
  have hBridge1 : q11EdgeS000G007082P03AtanReduced = N3.frac (5488835162500000000) (742239311557676258837) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G007082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G007082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G007082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G007082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (742239311557676258837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (742239311557676258837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((5488835162500000000 : Int) * 1 - (0 : Int) * 742239311557676258837) * (742239311557676258837 : Int) = (5488835162500000000 : Int) * 742239311557676258837 * 1 := rfl
  have hBridge16 : (q11EdgeS000G007082P03AtanReduced - ((q11EdgeS000G007082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (5488835162500000000) (742239311557676258837) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (742239311557676258837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5488835162500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 742239311557676258837 * 1 := rfl
  have hBridge22 : (q11EdgeS000G007082P03AtanReduced * ((q11EdgeS000G007082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G007082P03AtanReduced * ((q11EdgeS000G007082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (742239311557676258837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (742239311557676258837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5488835162500000000 : Int) * 1 * (742239311557676258837 : Int) = (5488835162500000000 : Int) * 742239311557676258837 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G007082P03AtanReduced - ((q11EdgeS000G007082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G007082P03AtanReduced * ((q11EdgeS000G007082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (5488835162500000000) (742239311557676258837) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G007082P03AtanRatio = N3.frac (5488835162500000000) (742239311557676258837) := rfl
  have hInt35 : (742239311557676258837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (742239311557676258837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (5488835162500000000 : Int) * 742239311557676258837 = (5488835162500000000 : Int) * 742239311557676258837 := rfl
  have hBridge38 : ((q11EdgeS000G007082P03AtanReduced - ((q11EdgeS000G007082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G007082P03AtanReduced * ((q11EdgeS000G007082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G007082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G007082P03AtanDown_exact : rdn q11EdgeS000G007082P03AtanRatio = q11EdgeS000G007082P03AtanDown := by
  have hBridge1 : q11EdgeS000G007082P03AtanRatio = N3.frac (5488835162500000000) (742239311557676258837) := rfl
  have hInt2 : 0 < (742239311557676258837 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (8130852125 : Int) * 742239311557676258837 ≤ (5488835162500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 477251404373128521375 rfl
  have hInt4 : (5488835162500000000 : Int) * 1099511627776 < ((8130852125 : Int)+1) * 742239311557676258837 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 264987907184547737461 rfl
  have hBridge5 : (rdn q11EdgeS000G007082P03AtanRatio) = N3.frac (8130852125) 1099511627776 := root129_rdn_cert (8130852125 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G007082P03AtanDown = N3.frac (8130852125) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8130852125 : Int) * 1099511627776 = (8130852125 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G007082P03AtanRatio) = q11EdgeS000G007082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G007082P03AtanUp_exact : rup q11EdgeS000G007082P03AtanRatio = q11EdgeS000G007082P03AtanUp := by
  have hBridge1 : q11EdgeS000G007082P03AtanRatio = N3.frac (5488835162500000000) (742239311557676258837) := rfl
  have hInt2 : 0 < (742239311557676258837 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((8130852126 : Int)-1) * 742239311557676258837 < (5488835162500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 477251404373128521374 rfl
  have hInt4 : (5488835162500000000 : Int) * 1099511627776 ≤ (8130852126 : Int) * 742239311557676258837 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 264987907184547737462 rfl
  have hBridge5 : (rup q11EdgeS000G007082P03AtanRatio) = N3.frac (8130852126) 1099511627776 := root129_rup_cert (8130852126 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G007082P03AtanUp = N3.frac (4065426063) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8130852126 : Int) * 549755813888 = (4065426063 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G007082P03AtanRatio) = q11EdgeS000G007082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G007082P03AtanH0 : Rat := ((162678776970686378515819118334172855375750893890610698266076160986527429080476643359164017851511311309492299498026794129563 : Rat) / (63 * 2 ^ 400))
def q11EdgeS000G007082P03AtanH1 : Rat := ((44854256036120257782652396077340524267291453635130229663240173601679591258115809473322907414396221 : Rat) / (63 * 2 ^ 320))
def q11EdgeS000G007082P03AtanH2 : Rat := ((111307017321927300769986606817886999566102649163463479621534133633036530263 : Rat) / (315 * 2 ^ 240))
def q11EdgeS000G007082P03AtanH3 : Rat := ((13152955300008391976182832843631817483925590964909 : Rat) / (63 * 2 ^ 160))
def q11EdgeS000G007082P03AtanH4 : Rat := ((1208871728995855760784301 : Rat) / (9 * 2 ^ 80))
def q11EdgeS000G007082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G007082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G007082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G007082P03AtanP1 : Rat := ((66110756278617015625 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G007082P03AtanP2 : Rat := ((4370632095730699152492566395781494140625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G007082P03AtanP3 : Rat := ((288945793264353364287169550367505417636091549564361572265625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G007082P03AtanP4 : Rat := ((19102424916231323360880541128095496595785226664698484028733291685581207275390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G007082P03AtanP5 : Rat := ((1262875757967550079629285336620367361387825849954602097975947796249684390888036228716373443603515625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G007082P03AtanP6 : Rat := ((83489671445166434022230872122729558099814653957873206897956256899023027864890218773198955496787675656378269195556640625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G007082P03AtanH6_exact : hsum (-q11EdgeS000G007082P03AtanDown ^ 2) 6 0 = q11EdgeS000G007082P03AtanH6 := by
  have hBridge1 : q11EdgeS000G007082P03AtanDown = N3.frac (8130852125) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8130852125 : Int) * (8130852125 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (66110756278617015625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G007082P03AtanDown * q11EdgeS000G007082P03AtanDown) = N3.frac (66110756278617015625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P03AtanDown ^ 2) = (q11EdgeS000G007082P03AtanDown * q11EdgeS000G007082P03AtanDown) := pow_two q11EdgeS000G007082P03AtanDown
  have hBridge8 : (q11EdgeS000G007082P03AtanDown ^ 2) = N3.frac (66110756278617015625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082P03AtanDown ^ 2)) = N3.frac (-66110756278617015625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (66110756278617015625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G007082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G007082P03AtanH5_exact : hsum (-q11EdgeS000G007082P03AtanDown ^ 2) 5 1 = q11EdgeS000G007082P03AtanH5 := by
  have hBridge1 : q11EdgeS000G007082P03AtanDown = N3.frac (8130852125) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8130852125 : Int) * (8130852125 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (66110756278617015625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G007082P03AtanDown * q11EdgeS000G007082P03AtanDown) = N3.frac (66110756278617015625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P03AtanDown ^ 2) = (q11EdgeS000G007082P03AtanDown * q11EdgeS000G007082P03AtanDown) := pow_two q11EdgeS000G007082P03AtanDown
  have hBridge8 : (q11EdgeS000G007082P03AtanDown ^ 2) = N3.frac (66110756278617015625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082P03AtanDown ^ 2)) = N3.frac (-66110756278617015625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (66110756278617015625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G007082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-66110756278617015625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G007082P03AtanDown ^ 2)) * q11EdgeS000G007082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G007082P03AtanDown ^ 2)) * q11EdgeS000G007082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G007082P03AtanDown ^ 2)) * q11EdgeS000G007082P03AtanH6)) = q11EdgeS000G007082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G007082P03AtanDown ^ 2) 5 0 q11EdgeS000G007082P03AtanH6 q11EdgeS000G007082P03AtanH5 q11EdgeS000G007082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4b5bce841a1f3093 : q11EdgeS000G007082P03AtanH4 = N3.frac (1208871728995855760784301) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G007082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P03AtanH4_exact : hsum (-q11EdgeS000G007082P03AtanDown ^ 2) 4 2 = q11EdgeS000G007082P03AtanH4 := by
  have hBridge1 : q11EdgeS000G007082P03AtanDown = N3.frac (8130852125) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8130852125 : Int) * (8130852125 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (66110756278617015625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G007082P03AtanDown * q11EdgeS000G007082P03AtanDown) = N3.frac (66110756278617015625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P03AtanDown ^ 2) = (q11EdgeS000G007082P03AtanDown * q11EdgeS000G007082P03AtanDown) := pow_two q11EdgeS000G007082P03AtanDown
  have hBridge8 : (q11EdgeS000G007082P03AtanDown ^ 2) = N3.frac (66110756278617015625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082P03AtanDown ^ 2)) = N3.frac (-66110756278617015625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (66110756278617015625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082P03AtanH4 = N3.frac (1208871728995855760784301) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4b5bce841a1f3093
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G007082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-66110756278617015625 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-6010068752601546875 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G007082P03AtanDown ^ 2)) * q11EdgeS000G007082P03AtanH5) = N3.frac (-6010068752601546875) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-6010068752601546875 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1208871728995855760784301 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G007082P03AtanDown ^ 2)) * q11EdgeS000G007082P03AtanH5)) = N3.frac (1208871728995855760784301) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1208871728995855760784301 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1208871728995855760784301 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G007082P03AtanDown ^ 2)) * q11EdgeS000G007082P03AtanH5)) = q11EdgeS000G007082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G007082P03AtanDown ^ 2) 4 1 q11EdgeS000G007082P03AtanH5 q11EdgeS000G007082P03AtanH4 q11EdgeS000G007082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_528e8d69a592fe31 : q11EdgeS000G007082P03AtanH3 = N3.frac (13152955300008391976182832843631817483925590964909) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G007082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P03AtanH3_exact : hsum (-q11EdgeS000G007082P03AtanDown ^ 2) 3 3 = q11EdgeS000G007082P03AtanH3 := by
  have hBridge1 : q11EdgeS000G007082P03AtanDown = N3.frac (8130852125) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8130852125 : Int) * (8130852125 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (66110756278617015625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G007082P03AtanDown * q11EdgeS000G007082P03AtanDown) = N3.frac (66110756278617015625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P03AtanDown ^ 2) = (q11EdgeS000G007082P03AtanDown * q11EdgeS000G007082P03AtanDown) := pow_two q11EdgeS000G007082P03AtanDown
  have hBridge8 : (q11EdgeS000G007082P03AtanDown ^ 2) = N3.frac (66110756278617015625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082P03AtanDown ^ 2)) = N3.frac (-66110756278617015625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (66110756278617015625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082P03AtanH3 = N3.frac (13152955300008391976182832843631817483925590964909) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_528e8d69a592fe31
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G007082P03AtanH4 = N3.frac (1208871728995855760784301) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4b5bce841a1f3093
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-66110756278617015625 : Int) * (1208871728995855760784301 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-79919424247755378618664402104241853971703125 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G007082P03AtanDown ^ 2)) * q11EdgeS000G007082P03AtanH4) = N3.frac (-79919424247755378618664402104241853971703125) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-79919424247755378618664402104241853971703125 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13152955300008391976182832843631817483925590964909 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G007082P03AtanDown ^ 2)) * q11EdgeS000G007082P03AtanH4)) = N3.frac (13152955300008391976182832843631817483925590964909) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13152955300008391976182832843631817483925590964909 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13152955300008391976182832843631817483925590964909 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G007082P03AtanDown ^ 2)) * q11EdgeS000G007082P03AtanH4)) = q11EdgeS000G007082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G007082P03AtanDown ^ 2) 3 2 q11EdgeS000G007082P03AtanH4 q11EdgeS000G007082P03AtanH3 q11EdgeS000G007082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0468e0ea6bce4321 : q11EdgeS000G007082P03AtanH2 = N3.frac (111307017321927300769986606817886999566102649163463479621534133633036530263) (((315 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G007082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P03AtanH2_exact : hsum (-q11EdgeS000G007082P03AtanDown ^ 2) 2 4 = q11EdgeS000G007082P03AtanH2 := by
  have hBridge1 : q11EdgeS000G007082P03AtanDown = N3.frac (8130852125) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8130852125 : Int) * (8130852125 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (66110756278617015625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G007082P03AtanDown * q11EdgeS000G007082P03AtanDown) = N3.frac (66110756278617015625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P03AtanDown ^ 2) = (q11EdgeS000G007082P03AtanDown * q11EdgeS000G007082P03AtanDown) := pow_two q11EdgeS000G007082P03AtanDown
  have hBridge8 : (q11EdgeS000G007082P03AtanDown ^ 2) = N3.frac (66110756278617015625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082P03AtanDown ^ 2)) = N3.frac (-66110756278617015625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (66110756278617015625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082P03AtanH2 = N3.frac (111307017321927300769986606817886999566102649163463479621534133633036530263) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0468e0ea6bce4321
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G007082P03AtanH3 = N3.frac (13152955300008391976182832843631817483925590964909) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_528e8d69a592fe31
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-66110756278617015625 : Int) * (13152955300008391976182832843631817483925590964909 : Int) * (((63 * 2 ^ 240 : Nat) : Int) : Int) = (-869551822182398752227145783373386205767267940102948025411409679703125 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G007082P03AtanDown ^ 2)) * q11EdgeS000G007082P03AtanH3) = N3.frac (-869551822182398752227145783373386205767267940102948025411409679703125) (((63 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 240 : Nat) : Int) + (-869551822182398752227145783373386205767267940102948025411409679703125 : Int) * 5) * (((315 * 2 ^ 240 : Nat) : Int) : Int) = (111307017321927300769986606817886999566102649163463479621534133633036530263 : Int) * 5 * ((63 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G007082P03AtanDown ^ 2)) * q11EdgeS000G007082P03AtanH3)) = N3.frac (111307017321927300769986606817886999566102649163463479621534133633036530263) (((315 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (111307017321927300769986606817886999566102649163463479621534133633036530263 : Int) * ((315 * 2 ^ 240 : Nat) : Int) = (111307017321927300769986606817886999566102649163463479621534133633036530263 : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G007082P03AtanDown ^ 2)) * q11EdgeS000G007082P03AtanH3)) = q11EdgeS000G007082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G007082P03AtanDown ^ 2) 2 3 q11EdgeS000G007082P03AtanH3 q11EdgeS000G007082P03AtanH2 q11EdgeS000G007082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5bdc35ceabb9c033 : q11EdgeS000G007082P03AtanH1 = N3.frac (44854256036120257782652396077340524267291453635130229663240173601679591258115809473322907414396221) (((63 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G007082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P03AtanH1_exact : hsum (-q11EdgeS000G007082P03AtanDown ^ 2) 1 5 = q11EdgeS000G007082P03AtanH1 := by
  have hBridge1 : q11EdgeS000G007082P03AtanDown = N3.frac (8130852125) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8130852125 : Int) * (8130852125 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (66110756278617015625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G007082P03AtanDown * q11EdgeS000G007082P03AtanDown) = N3.frac (66110756278617015625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P03AtanDown ^ 2) = (q11EdgeS000G007082P03AtanDown * q11EdgeS000G007082P03AtanDown) := pow_two q11EdgeS000G007082P03AtanDown
  have hBridge8 : (q11EdgeS000G007082P03AtanDown ^ 2) = N3.frac (66110756278617015625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082P03AtanDown ^ 2)) = N3.frac (-66110756278617015625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (66110756278617015625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082P03AtanH1 = N3.frac (44854256036120257782652396077340524267291453635130229663240173601679591258115809473322907414396221) (((63 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5bdc35ceabb9c033
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G007082P03AtanH2 = N3.frac (111307017321927300769986606817886999566102649163463479621534133633036530263) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0468e0ea6bce4321
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-66110756278617015625 : Int) * (111307017321927300769986606817886999566102649163463479621534133633036530263 : Int) * (((63 * 2 ^ 320 : Nat) : Int) : Int) = (-1471718218853947643059752220070139365341334359478505647700162587022983277642077159296411271875 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G007082P03AtanDown ^ 2)) * q11EdgeS000G007082P03AtanH2) = N3.frac (-1471718218853947643059752220070139365341334359478505647700162587022983277642077159296411271875) (((63 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 320 : Nat) : Int) + (-1471718218853947643059752220070139365341334359478505647700162587022983277642077159296411271875 : Int) * 3) * (((63 * 2 ^ 320 : Nat) : Int) : Int) = (44854256036120257782652396077340524267291453635130229663240173601679591258115809473322907414396221 : Int) * 3 * ((63 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G007082P03AtanDown ^ 2)) * q11EdgeS000G007082P03AtanH2)) = N3.frac (44854256036120257782652396077340524267291453635130229663240173601679591258115809473322907414396221) (((63 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (44854256036120257782652396077340524267291453635130229663240173601679591258115809473322907414396221 : Int) * ((63 * 2 ^ 320 : Nat) : Int) = (44854256036120257782652396077340524267291453635130229663240173601679591258115809473322907414396221 : Int) * ((63 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G007082P03AtanDown ^ 2)) * q11EdgeS000G007082P03AtanH2)) = q11EdgeS000G007082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G007082P03AtanDown ^ 2) 1 4 q11EdgeS000G007082P03AtanH2 q11EdgeS000G007082P03AtanH1 q11EdgeS000G007082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7c7920853d4c25fe : q11EdgeS000G007082P03AtanH0 = N3.frac (162678776970686378515819118334172855375750893890610698266076160986527429080476643359164017851511311309492299498026794129563) (((63 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G007082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P03AtanH0_exact : hsum (-q11EdgeS000G007082P03AtanDown ^ 2) 0 6 = q11EdgeS000G007082P03AtanH0 := by
  have hBridge1 : q11EdgeS000G007082P03AtanDown = N3.frac (8130852125) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8130852125 : Int) * (8130852125 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (66110756278617015625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G007082P03AtanDown * q11EdgeS000G007082P03AtanDown) = N3.frac (66110756278617015625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P03AtanDown ^ 2) = (q11EdgeS000G007082P03AtanDown * q11EdgeS000G007082P03AtanDown) := pow_two q11EdgeS000G007082P03AtanDown
  have hBridge8 : (q11EdgeS000G007082P03AtanDown ^ 2) = N3.frac (66110756278617015625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082P03AtanDown ^ 2)) = N3.frac (-66110756278617015625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (66110756278617015625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082P03AtanH0 = N3.frac (162678776970686378515819118334172855375750893890610698266076160986527429080476643359164017851511311309492299498026794129563) (((63 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7c7920853d4c25fe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G007082P03AtanH1 = N3.frac (44854256036120257782652396077340524267291453635130229663240173601679591258115809473322907414396221) (((63 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5bdc35ceabb9c033
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-66110756278617015625 : Int) * (44854256036120257782652396077340524267291453635130229663240173601679591258115809473322907414396221 : Int) * (((63 * 2 ^ 400 : Nat) : Int) : Int) = (-2965348788862632503789502016892707020571057630383042255378475533371106584351902503639405137372070969600336256297953125 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G007082P03AtanDown ^ 2)) * q11EdgeS000G007082P03AtanH1) = N3.frac (-2965348788862632503789502016892707020571057630383042255378475533371106584351902503639405137372070969600336256297953125) (((63 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 400 : Nat) : Int) + (-2965348788862632503789502016892707020571057630383042255378475533371106584351902503639405137372070969600336256297953125 : Int) * 1) * (((63 * 2 ^ 400 : Nat) : Int) : Int) = (162678776970686378515819118334172855375750893890610698266076160986527429080476643359164017851511311309492299498026794129563 : Int) * 1 * ((63 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G007082P03AtanDown ^ 2)) * q11EdgeS000G007082P03AtanH1)) = N3.frac (162678776970686378515819118334172855375750893890610698266076160986527429080476643359164017851511311309492299498026794129563) (((63 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (162678776970686378515819118334172855375750893890610698266076160986527429080476643359164017851511311309492299498026794129563 : Int) * ((63 * 2 ^ 400 : Nat) : Int) = (162678776970686378515819118334172855375750893890610698266076160986527429080476643359164017851511311309492299498026794129563 : Int) * ((63 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G007082P03AtanDown ^ 2)) * q11EdgeS000G007082P03AtanH1)) = q11EdgeS000G007082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G007082P03AtanDown ^ 2) 0 5 q11EdgeS000G007082P03AtanH1 q11EdgeS000G007082P03AtanH0 q11EdgeS000G007082P03AtanH1_exact hBridge33
theorem q11EdgeS000G007082P03AtanP0_exact : (q11EdgeS000G007082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G007082P03AtanP0 := by
  have hBridge1 : q11EdgeS000G007082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G007082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_662b7b8bbaebb320 : q11EdgeS000G007082P03AtanP1 = N3.frac (66110756278617015625) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G007082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P03AtanP1_exact : (q11EdgeS000G007082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G007082P03AtanP1 := by
  have hBridge1 : q11EdgeS000G007082P03AtanP1 = N3.frac (66110756278617015625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_662b7b8bbaebb320
  have hBridge2 : q11EdgeS000G007082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G007082P03AtanDown = N3.frac (8130852125) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8130852125 : Int) * (8130852125 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (66110756278617015625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G007082P03AtanDown * q11EdgeS000G007082P03AtanDown) = N3.frac (66110756278617015625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P03AtanDown ^ 2) = (q11EdgeS000G007082P03AtanDown * q11EdgeS000G007082P03AtanDown) := pow_two q11EdgeS000G007082P03AtanDown
  have hBridge10 : (q11EdgeS000G007082P03AtanDown ^ 2) = N3.frac (66110756278617015625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (66110756278617015625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (66110756278617015625 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082P03AtanP0 * (q11EdgeS000G007082P03AtanDown ^ 2)) = N3.frac (66110756278617015625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (66110756278617015625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (66110756278617015625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G007082P03AtanP0 * (q11EdgeS000G007082P03AtanDown ^ 2)) = q11EdgeS000G007082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P03AtanDown ^ 2) 0 q11EdgeS000G007082P03AtanP0 q11EdgeS000G007082P03AtanP1 q11EdgeS000G007082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d098ae6b1ace452b : q11EdgeS000G007082P03AtanP2 = N3.frac (4370632095730699152492566395781494140625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G007082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P03AtanP2_exact : (q11EdgeS000G007082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G007082P03AtanP2 := by
  have hBridge1 : q11EdgeS000G007082P03AtanP2 = N3.frac (4370632095730699152492566395781494140625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d098ae6b1ace452b
  have hBridge2 : q11EdgeS000G007082P03AtanP1 = N3.frac (66110756278617015625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_662b7b8bbaebb320
  have hBridge3 : q11EdgeS000G007082P03AtanDown = N3.frac (8130852125) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8130852125 : Int) * (8130852125 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (66110756278617015625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G007082P03AtanDown * q11EdgeS000G007082P03AtanDown) = N3.frac (66110756278617015625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P03AtanDown ^ 2) = (q11EdgeS000G007082P03AtanDown * q11EdgeS000G007082P03AtanDown) := pow_two q11EdgeS000G007082P03AtanDown
  have hBridge10 : (q11EdgeS000G007082P03AtanDown ^ 2) = N3.frac (66110756278617015625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (66110756278617015625 : Int) * (66110756278617015625 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (4370632095730699152492566395781494140625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082P03AtanP1 * (q11EdgeS000G007082P03AtanDown ^ 2)) = N3.frac (4370632095730699152492566395781494140625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4370632095730699152492566395781494140625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (4370632095730699152492566395781494140625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G007082P03AtanP1 * (q11EdgeS000G007082P03AtanDown ^ 2)) = q11EdgeS000G007082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P03AtanDown ^ 2) 1 q11EdgeS000G007082P03AtanP1 q11EdgeS000G007082P03AtanP2 q11EdgeS000G007082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e4dbc9ffef7ebf71 : q11EdgeS000G007082P03AtanP3 = N3.frac (288945793264353364287169550367505417636091549564361572265625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G007082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P03AtanP3_exact : (q11EdgeS000G007082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G007082P03AtanP3 := by
  have hBridge1 : q11EdgeS000G007082P03AtanP3 = N3.frac (288945793264353364287169550367505417636091549564361572265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e4dbc9ffef7ebf71
  have hBridge2 : q11EdgeS000G007082P03AtanP2 = N3.frac (4370632095730699152492566395781494140625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d098ae6b1ace452b
  have hBridge3 : q11EdgeS000G007082P03AtanDown = N3.frac (8130852125) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8130852125 : Int) * (8130852125 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (66110756278617015625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G007082P03AtanDown * q11EdgeS000G007082P03AtanDown) = N3.frac (66110756278617015625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P03AtanDown ^ 2) = (q11EdgeS000G007082P03AtanDown * q11EdgeS000G007082P03AtanDown) := pow_two q11EdgeS000G007082P03AtanDown
  have hBridge10 : (q11EdgeS000G007082P03AtanDown ^ 2) = N3.frac (66110756278617015625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4370632095730699152492566395781494140625 : Int) * (66110756278617015625 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (288945793264353364287169550367505417636091549564361572265625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082P03AtanP2 * (q11EdgeS000G007082P03AtanDown ^ 2)) = N3.frac (288945793264353364287169550367505417636091549564361572265625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (288945793264353364287169550367505417636091549564361572265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (288945793264353364287169550367505417636091549564361572265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G007082P03AtanP2 * (q11EdgeS000G007082P03AtanDown ^ 2)) = q11EdgeS000G007082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P03AtanDown ^ 2) 2 q11EdgeS000G007082P03AtanP2 q11EdgeS000G007082P03AtanP3 q11EdgeS000G007082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9868c4a5dd2db085 : q11EdgeS000G007082P03AtanP4 = N3.frac (19102424916231323360880541128095496595785226664698484028733291685581207275390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G007082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P03AtanP4_exact : (q11EdgeS000G007082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G007082P03AtanP4 := by
  have hBridge1 : q11EdgeS000G007082P03AtanP4 = N3.frac (19102424916231323360880541128095496595785226664698484028733291685581207275390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9868c4a5dd2db085
  have hBridge2 : q11EdgeS000G007082P03AtanP3 = N3.frac (288945793264353364287169550367505417636091549564361572265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e4dbc9ffef7ebf71
  have hBridge3 : q11EdgeS000G007082P03AtanDown = N3.frac (8130852125) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8130852125 : Int) * (8130852125 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (66110756278617015625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G007082P03AtanDown * q11EdgeS000G007082P03AtanDown) = N3.frac (66110756278617015625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P03AtanDown ^ 2) = (q11EdgeS000G007082P03AtanDown * q11EdgeS000G007082P03AtanDown) := pow_two q11EdgeS000G007082P03AtanDown
  have hBridge10 : (q11EdgeS000G007082P03AtanDown ^ 2) = N3.frac (66110756278617015625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (288945793264353364287169550367505417636091549564361572265625 : Int) * (66110756278617015625 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (19102424916231323360880541128095496595785226664698484028733291685581207275390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082P03AtanP3 * (q11EdgeS000G007082P03AtanDown ^ 2)) = N3.frac (19102424916231323360880541128095496595785226664698484028733291685581207275390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19102424916231323360880541128095496595785226664698484028733291685581207275390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (19102424916231323360880541128095496595785226664698484028733291685581207275390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G007082P03AtanP3 * (q11EdgeS000G007082P03AtanDown ^ 2)) = q11EdgeS000G007082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P03AtanDown ^ 2) 3 q11EdgeS000G007082P03AtanP3 q11EdgeS000G007082P03AtanP4 q11EdgeS000G007082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_40ed1eac9d95c255 : q11EdgeS000G007082P03AtanP5 = N3.frac (1262875757967550079629285336620367361387825849954602097975947796249684390888036228716373443603515625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G007082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P03AtanP5_exact : (q11EdgeS000G007082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G007082P03AtanP5 := by
  have hBridge1 : q11EdgeS000G007082P03AtanP5 = N3.frac (1262875757967550079629285336620367361387825849954602097975947796249684390888036228716373443603515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_40ed1eac9d95c255
  have hBridge2 : q11EdgeS000G007082P03AtanP4 = N3.frac (19102424916231323360880541128095496595785226664698484028733291685581207275390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9868c4a5dd2db085
  have hBridge3 : q11EdgeS000G007082P03AtanDown = N3.frac (8130852125) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8130852125 : Int) * (8130852125 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (66110756278617015625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G007082P03AtanDown * q11EdgeS000G007082P03AtanDown) = N3.frac (66110756278617015625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P03AtanDown ^ 2) = (q11EdgeS000G007082P03AtanDown * q11EdgeS000G007082P03AtanDown) := pow_two q11EdgeS000G007082P03AtanDown
  have hBridge10 : (q11EdgeS000G007082P03AtanDown ^ 2) = N3.frac (66110756278617015625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19102424916231323360880541128095496595785226664698484028733291685581207275390625 : Int) * (66110756278617015625 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1262875757967550079629285336620367361387825849954602097975947796249684390888036228716373443603515625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082P03AtanP4 * (q11EdgeS000G007082P03AtanDown ^ 2)) = N3.frac (1262875757967550079629285336620367361387825849954602097975947796249684390888036228716373443603515625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1262875757967550079629285336620367361387825849954602097975947796249684390888036228716373443603515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1262875757967550079629285336620367361387825849954602097975947796249684390888036228716373443603515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G007082P03AtanP4 * (q11EdgeS000G007082P03AtanDown ^ 2)) = q11EdgeS000G007082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P03AtanDown ^ 2) 4 q11EdgeS000G007082P03AtanP4 q11EdgeS000G007082P03AtanP5 q11EdgeS000G007082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_84aea6f60828c3e7 : q11EdgeS000G007082P03AtanP6 = N3.frac (83489671445166434022230872122729558099814653957873206897956256899023027864890218773198955496787675656378269195556640625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G007082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P03AtanP6_exact : (q11EdgeS000G007082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G007082P03AtanP6 := by
  have hBridge1 : q11EdgeS000G007082P03AtanP6 = N3.frac (83489671445166434022230872122729558099814653957873206897956256899023027864890218773198955496787675656378269195556640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_84aea6f60828c3e7
  have hBridge2 : q11EdgeS000G007082P03AtanP5 = N3.frac (1262875757967550079629285336620367361387825849954602097975947796249684390888036228716373443603515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_40ed1eac9d95c255
  have hBridge3 : q11EdgeS000G007082P03AtanDown = N3.frac (8130852125) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8130852125 : Int) * (8130852125 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (66110756278617015625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G007082P03AtanDown * q11EdgeS000G007082P03AtanDown) = N3.frac (66110756278617015625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P03AtanDown ^ 2) = (q11EdgeS000G007082P03AtanDown * q11EdgeS000G007082P03AtanDown) := pow_two q11EdgeS000G007082P03AtanDown
  have hBridge10 : (q11EdgeS000G007082P03AtanDown ^ 2) = N3.frac (66110756278617015625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1262875757967550079629285336620367361387825849954602097975947796249684390888036228716373443603515625 : Int) * (66110756278617015625 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (83489671445166434022230872122729558099814653957873206897956256899023027864890218773198955496787675656378269195556640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082P03AtanP5 * (q11EdgeS000G007082P03AtanDown ^ 2)) = N3.frac (83489671445166434022230872122729558099814653957873206897956256899023027864890218773198955496787675656378269195556640625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (83489671445166434022230872122729558099814653957873206897956256899023027864890218773198955496787675656378269195556640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (83489671445166434022230872122729558099814653957873206897956256899023027864890218773198955496787675656378269195556640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G007082P03AtanP5 * (q11EdgeS000G007082P03AtanDown ^ 2)) = q11EdgeS000G007082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P03AtanDown ^ 2) 5 q11EdgeS000G007082P03AtanP5 q11EdgeS000G007082P03AtanP6 q11EdgeS000G007082P03AtanP5_exact hBridge19
def q11EdgeS000G007082P03AtanSeries : QI := ⟨((20787868781700019471872273285167287668948986189276324335933965477868087884502749132319661473190672498381226843186279787852090123101621689161051937110025034125 : Rat) / (819 * 2 ^ 520)), ((20787868784256731534581071008202929533320487845773777378578636773221544030614569709551398001192082560726509641242410208393921561096720087699121792714841532019 : Rat) / (819 * 2 ^ 520))⟩
def q11EdgeS000G007082P03AtanShifted : QI := ⟨((20787868781700019471872273285167287668948986189276324335933965477868087884502749132319661473190672498381226843186279787852090123101621689161051937110025034125 : Rat) / (819 * 2 ^ 520)), ((20787868784256731534581071008202929533320487845773777378578636773221544030614569709551398001192082560726509641242410208393921561096720087699121792714841532019 : Rat) / (819 * 2 ^ 520))⟩
def q11EdgeS000G007082P03AtanPositive : QI := ⟨((419133386680408512555957094736748989104183791059142512352363529876715013554278245174810043702711636376614966591413524804169636487854560179125249601647056497124660547309437437 : Rat) / (78105926513671875 * 2 ^ 520)), ((419133386680652339620162690795799841427315060851948814008610081397291192483783305800831823353972785862113988470830034301035657227941035118029923857593619867457401838634630659 : Rat) / (78105926513671875 * 2 ^ 520))⟩
def q11EdgeS000G007082P03AtanValue : QI := ⟨((1718978122261 : Rat) / 1099511627776), ((1718978122263 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_51145d2a97afe362 : q11EdgeS000G007082P03AtanSeries.lo = N3.frac (20787868781700019471872273285167287668948986189276324335933965477868087884502749132319661473190672498381226843186279787852090123101621689161051937110025034125) (((819 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G007082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_679c8c3f6983c7f3 : q11EdgeS000G007082P03AtanSeries.hi = N3.frac (20787868784256731534581071008202929533320487845773777378578636773221544030614569709551398001192082560726509641242410208393921561096720087699121792714841532019) (((819 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G007082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P03AtanSeries_exact : atser q11EdgeS000G007082P03AtanRatio = q11EdgeS000G007082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G007082P03AtanRatio q11EdgeS000G007082P03AtanDown q11EdgeS000G007082P03AtanUp q11EdgeS000G007082P03AtanH0 q11EdgeS000G007082P03AtanP6 q11EdgeS000G007082P03AtanSeries
    q11EdgeS000G007082P03AtanDown_exact q11EdgeS000G007082P03AtanUp_exact q11EdgeS000G007082P03AtanH0_exact q11EdgeS000G007082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082P03AtanDown = N3.frac (8130852125) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G007082P03AtanUp = N3.frac (4065426063) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G007082P03AtanH0 = N3.frac (162678776970686378515819118334172855375750893890610698266076160986527429080476643359164017851511311309492299498026794129563) (((63 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7c7920853d4c25fe
  have hBridge7 : q11EdgeS000G007082P03AtanP6 = N3.frac (83489671445166434022230872122729558099814653957873206897956256899023027864890218773198955496787675656378269195556640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_84aea6f60828c3e7
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (8130852125 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8130852125 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G007082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt14 : (((63 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt15 : (8130852125 : Int) * (162678776970686378515819118334172855375750893890610698266076160986527429080476643359164017851511311309492299498026794129563 : Int) * (((63 * 2 ^ 440 : Nat) : Int) : Int) = (1322717079424506403463902224423035821249241829061121513544459168969148643109780311669725892771498680022321996044667592355294843871375 : Int) * 1099511627776 * ((63 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G007082P03AtanDown * q11EdgeS000G007082P03AtanH0) = N3.frac (1322717079424506403463902224423035821249241829061121513544459168969148643109780311669725892771498680022321996044667592355294843871375) (((63 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (8130852125 : Int) * (83489671445166434022230872122729558099814653957873206897956256899023027864890218773198955496787675656378269195556640625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (678842172485483321048328183839698888276188941239513024786812289564467296539176848203779620348836503284474019892513751983642578125 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G007082P03AtanDown * q11EdgeS000G007082P03AtanP6) = N3.frac (678842172485483321048328183839698888276188941239513024786812289564467296539176848203779620348836503284474019892513751983642578125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (678842172485483321048328183839698888276188941239513024786812289564467296539176848203779620348836503284474019892513751983642578125 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (678842172485483321048328183839698888276188941239513024786812289564467296539176848203779620348836503284474019892513751983642578125 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G007082P03AtanDown * q11EdgeS000G007082P03AtanP6) / (13 : Rat)) = N3.frac (678842172485483321048328183839698888276188941239513024786812289564467296539176848203779620348836503284474019892513751983642578125) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((63 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt32 : ((1322717079424506403463902224423035821249241829061121513544459168969148643109780311669725892771498680022321996044667592355294843871375 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (678842172485483321048328183839698888276188941239513024786812289564467296539176848203779620348836503284474019892513751983642578125 : Int) * ((63 * 2 ^ 440 : Nat) : Int)) * (((819 * 2 ^ 520 : Nat) : Int) : Int) = (20787868781700019471872273285167287668948986189276324335933965477868087884502749132319661473190672498381226843186279787852090123101621689161051937110025034125 : Int) * ((63 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G007082P03AtanDown * q11EdgeS000G007082P03AtanH0) - ((q11EdgeS000G007082P03AtanDown * q11EdgeS000G007082P03AtanP6) / (13 : Rat))) = N3.frac (20787868781700019471872273285167287668948986189276324335933965477868087884502749132319661473190672498381226843186279787852090123101621689161051937110025034125) (((819 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((63 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt37 : ((1322717079424506403463902224423035821249241829061121513544459168969148643109780311669725892771498680022321996044667592355294843871375 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (678842172485483321048328183839698888276188941239513024786812289564467296539176848203779620348836503284474019892513751983642578125 : Int) * ((63 * 2 ^ 440 : Nat) : Int)) * (((819 * 2 ^ 520 : Nat) : Int) : Int) = (20787868781700019471872273370701401402119884641365675499736025400667894480681390255458009958313551862317509716862511951805489536945348195617784687048989877875 : Int) * ((63 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G007082P03AtanDown * q11EdgeS000G007082P03AtanH0) + ((q11EdgeS000G007082P03AtanDown * q11EdgeS000G007082P03AtanP6) / (13 : Rat))) = N3.frac (20787868781700019471872273370701401402119884641365675499736025400667894480681390255458009958313551862317509716862511951805489536945348195617784687048989877875) (((819 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((4065426063 : Int) * 1099511627776 - (8130852125 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G007082P03AtanUp - q11EdgeS000G007082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt47 : ((20787868781700019471872273370701401402119884641365675499736025400667894480681390255458009958313551862317509716862511951805489536945348195617784687048989877875 : Int) * 1099511627776 + (1 : Int) * ((819 * 2 ^ 520 : Nat) : Int)) * (((819 * 2 ^ 520 : Nat) : Int) : Int) = (20787868784256731534581071008202929533320487845773777378578636773221544030614569709551398001192082560726509641242410208393921561096720087699121792714841532019 : Int) * ((819 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G007082P03AtanDown * q11EdgeS000G007082P03AtanH0) + ((q11EdgeS000G007082P03AtanDown * q11EdgeS000G007082P03AtanP6) / (13 : Rat))) + (q11EdgeS000G007082P03AtanUp - q11EdgeS000G007082P03AtanDown)) = N3.frac (20787868784256731534581071008202929533320487845773777378578636773221544030614569709551398001192082560726509641242410208393921561096720087699121792714841532019) (((819 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G007082P03AtanSeries.lo = N3.frac (20787868781700019471872273285167287668948986189276324335933965477868087884502749132319661473190672498381226843186279787852090123101621689161051937110025034125) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_51145d2a97afe362
  have hBridge52 : q11EdgeS000G007082P03AtanSeries.hi = N3.frac (20787868784256731534581071008202929533320487845773777378578636773221544030614569709551398001192082560726509641242410208393921561096720087699121792714841532019) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_679c8c3f6983c7f3
  have hInt53 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt54 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt55 : (20787868781700019471872273285167287668948986189276324335933965477868087884502749132319661473190672498381226843186279787852090123101621689161051937110025034125 : Int) * ((819 * 2 ^ 520 : Nat) : Int) = (20787868781700019471872273285167287668948986189276324335933965477868087884502749132319661473190672498381226843186279787852090123101621689161051937110025034125 : Int) * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G007082P03AtanDown * q11EdgeS000G007082P03AtanH0) - ((q11EdgeS000G007082P03AtanDown * q11EdgeS000G007082P03AtanP6) / (13 : Rat))) = q11EdgeS000G007082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt58 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt59 : (20787868784256731534581071008202929533320487845773777378578636773221544030614569709551398001192082560726509641242410208393921561096720087699121792714841532019 : Int) * ((819 * 2 ^ 520 : Nat) : Int) = (20787868784256731534581071008202929533320487845773777378578636773221544030614569709551398001192082560726509641242410208393921561096720087699121792714841532019 : Int) * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G007082P03AtanDown * q11EdgeS000G007082P03AtanH0) + ((q11EdgeS000G007082P03AtanDown * q11EdgeS000G007082P03AtanP6) / (13 : Rat))) + (q11EdgeS000G007082P03AtanUp - q11EdgeS000G007082P03AtanDown)) = q11EdgeS000G007082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_9143d5546c33434c : q11EdgeS000G007082P03AtanShifted.lo = N3.frac (20787868781700019471872273285167287668948986189276324335933965477868087884502749132319661473190672498381226843186279787852090123101621689161051937110025034125) (((819 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G007082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_acc947c8351291f1 : q11EdgeS000G007082P03AtanShifted.hi = N3.frac (20787868784256731534581071008202929533320487845773777378578636773221544030614569709551398001192082560726509641242410208393921561096720087699121792714841532019) (((819 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G007082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P03AtanShifted_exact : atanS q11EdgeS000G007082P03AtanReduced = q11EdgeS000G007082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G007082P03AtanReduced q11EdgeS000G007082P03AtanRatio q11EdgeS000G007082P03AtanIndex q11EdgeS000G007082P03AtanSeries q11EdgeS000G007082P03AtanShifted
    q11EdgeS000G007082P03AtanIndex_exact q11EdgeS000G007082P03AtanRatio_exact q11EdgeS000G007082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082P03AtanSeries.lo = N3.frac (20787868781700019471872273285167287668948986189276324335933965477868087884502749132319661473190672498381226843186279787852090123101621689161051937110025034125) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_51145d2a97afe362
  have hBridge5 : q11EdgeS000G007082P03AtanSeries.hi = N3.frac (20787868784256731534581071008202929533320487845773777378578636773221544030614569709551398001192082560726509641242410208393921561096720087699121792714841532019) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_679c8c3f6983c7f3
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt8 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt9 : ((0 : Int) * ((819 * 2 ^ 520 : Nat) : Int) + (20787868781700019471872273285167287668948986189276324335933965477868087884502749132319661473190672498381226843186279787852090123101621689161051937110025034125 : Int) * 1) * (((819 * 2 ^ 520 : Nat) : Int) : Int) = (20787868781700019471872273285167287668948986189276324335933965477868087884502749132319661473190672498381226843186279787852090123101621689161051937110025034125 : Int) * 1 * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G007082P03AtanSeries.lo) = N3.frac (20787868781700019471872273285167287668948986189276324335933965477868087884502749132319661473190672498381226843186279787852090123101621689161051937110025034125) (((819 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt13 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt14 : ((0 : Int) * ((819 * 2 ^ 520 : Nat) : Int) + (20787868784256731534581071008202929533320487845773777378578636773221544030614569709551398001192082560726509641242410208393921561096720087699121792714841532019 : Int) * 1) * (((819 * 2 ^ 520 : Nat) : Int) : Int) = (20787868784256731534581071008202929533320487845773777378578636773221544030614569709551398001192082560726509641242410208393921561096720087699121792714841532019 : Int) * 1 * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G007082P03AtanSeries.hi) = N3.frac (20787868784256731534581071008202929533320487845773777378578636773221544030614569709551398001192082560726509641242410208393921561096720087699121792714841532019) (((819 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G007082P03AtanShifted.lo = N3.frac (20787868781700019471872273285167287668948986189276324335933965477868087884502749132319661473190672498381226843186279787852090123101621689161051937110025034125) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9143d5546c33434c
  have hBridge17 : q11EdgeS000G007082P03AtanShifted.hi = N3.frac (20787868784256731534581071008202929533320487845773777378578636773221544030614569709551398001192082560726509641242410208393921561096720087699121792714841532019) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_acc947c8351291f1
  have hInt18 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt19 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt20 : (20787868781700019471872273285167287668948986189276324335933965477868087884502749132319661473190672498381226843186279787852090123101621689161051937110025034125 : Int) * ((819 * 2 ^ 520 : Nat) : Int) = (20787868781700019471872273285167287668948986189276324335933965477868087884502749132319661473190672498381226843186279787852090123101621689161051937110025034125 : Int) * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G007082P03AtanSeries.lo) = q11EdgeS000G007082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt23 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt24 : (20787868784256731534581071008202929533320487845773777378578636773221544030614569709551398001192082560726509641242410208393921561096720087699121792714841532019 : Int) * ((819 * 2 ^ 520 : Nat) : Int) = (20787868784256731534581071008202929533320487845773777378578636773221544030614569709551398001192082560726509641242410208393921561096720087699121792714841532019 : Int) * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G007082P03AtanSeries.hi) = q11EdgeS000G007082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G007082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_6e290ecb0f135e37 : q11EdgeS000G007082P03AtanPositive.lo = N3.frac (419133386680408512555957094736748989104183791059142512352363529876715013554278245174810043702711636376614966591413524804169636487854560179125249601647056497124660547309437437) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G007082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_53dfabc10fb82109 : q11EdgeS000G007082P03AtanPositive.hi = N3.frac (419133386680652339620162690795799841427315060851948814008610081397291192483783305800831823353972785862113988470830034301035657227941035118029923857593619867457401838634630659) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G007082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P03AtanPositive_exact : atanP q11EdgeS000G007082P03AtanMagnitude = q11EdgeS000G007082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G007082P03AtanMagnitude q11EdgeS000G007082P03AtanReduced q11EdgeS000G007082P03AtanShifted q11EdgeS000G007082P03AtanPositive
    q11EdgeS000G007082P03AtanReduced_exact q11EdgeS000G007082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082P03AtanMagnitude = N3.frac (742239311557676258837) (5488835162500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5488835162500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5488835162499999999 rfl
  have hInt7 : (1 : Int) * 5488835162500000000 < (742239311557676258837 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 736750476395176258836 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G007082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G007082P03AtanShifted.lo = N3.frac (20787868781700019471872273285167287668948986189276324335933965477868087884502749132319661473190672498381226843186279787852090123101621689161051937110025034125) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9143d5546c33434c
  have hBridge24 : q11EdgeS000G007082P03AtanShifted.hi = N3.frac (20787868784256731534581071008202929533320487845773777378578636773221544030614569709551398001192082560726509641242410208393921561096720087699121792714841532019) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_acc947c8351291f1
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt32 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((819 * 2 ^ 520 : Nat) : Int) - (20787868784256731534581071008202929533320487845773777378578636773221544030614569709551398001192082560726509641242410208393921561096720087699121792714841532019 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (419133386680408512555957094736748989104183791059142512352363529876715013554278245174810043702711636376614966591413524804169636487854560179125249601647056497124660547309437437 : Int) * 100000000000000000000 * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G007082P03AtanShifted.hi) = N3.frac (419133386680408512555957094736748989104183791059142512352363529876715013554278245174810043702711636376614966591413524804169636487854560179125249601647056497124660547309437437) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt42 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt43 : ((314159265358979323847 : Int) * ((819 * 2 ^ 520 : Nat) : Int) - (20787868781700019471872273285167287668948986189276324335933965477868087884502749132319661473190672498381226843186279787852090123101621689161051937110025034125 : Int) * 200000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (419133386680652339620162690795799841427315060851948814008610081397291192483783305800831823353972785862113988470830034301035657227941035118029923857593619867457401838634630659 : Int) * 200000000000000000000 * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G007082P03AtanShifted.lo) = N3.frac (419133386680652339620162690795799841427315060851948814008610081397291192483783305800831823353972785862113988470830034301035657227941035118029923857593619867457401838634630659) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G007082P03AtanPositive.lo = N3.frac (419133386680408512555957094736748989104183791059142512352363529876715013554278245174810043702711636376614966591413524804169636487854560179125249601647056497124660547309437437) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6e290ecb0f135e37
  have hBridge46 : q11EdgeS000G007082P03AtanPositive.hi = N3.frac (419133386680652339620162690795799841427315060851948814008610081397291192483783305800831823353972785862113988470830034301035657227941035118029923857593619867457401838634630659) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_53dfabc10fb82109
  have hInt47 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (419133386680408512555957094736748989104183791059142512352363529876715013554278245174810043702711636376614966591413524804169636487854560179125249601647056497124660547309437437 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (419133386680408512555957094736748989104183791059142512352363529876715013554278245174810043702711636376614966591413524804169636487854560179125249601647056497124660547309437437 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G007082P03AtanShifted.hi) = q11EdgeS000G007082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt52 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt53 : (419133386680652339620162690795799841427315060851948814008610081397291192483783305800831823353972785862113988470830034301035657227941035118029923857593619867457401838634630659 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (419133386680652339620162690795799841427315060851948814008610081397291192483783305800831823353972785862113988470830034301035657227941035118029923857593619867457401838634630659 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G007082P03AtanShifted.lo) = q11EdgeS000G007082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G007082P03AtanValue_exact : atanI q11EdgeS000G007082P03AtanArgument = q11EdgeS000G007082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G007082P03AtanArgument q11EdgeS000G007082P03AtanMagnitude q11EdgeS000G007082P03AtanPositive q11EdgeS000G007082P03AtanValue
    q11EdgeS000G007082P03AtanMagnitude_exact q11EdgeS000G007082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082P03AtanArgument = N3.frac (742239311557676258837) (5488835162500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5488835162500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5488835162499999999 rfl
  have hInt7 : (0 : Int) * 5488835162500000000 ≤ (742239311557676258837 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 742239311557676258837 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G007082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G007082P03AtanPositive.lo = N3.frac (419133386680408512555957094736748989104183791059142512352363529876715013554278245174810043702711636376614966591413524804169636487854560179125249601647056497124660547309437437) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6e290ecb0f135e37
  have hBridge10 : q11EdgeS000G007082P03AtanPositive.hi = N3.frac (419133386680652339620162690795799841427315060851948814008610081397291192483783305800831823353972785862113988470830034301035657227941035118029923857593619867457401838634630659) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_53dfabc10fb82109
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1718978122261 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) ≤ (419133386680408512555957094736748989104183791059142512352363529876715013554278245174810043702711636376614966591413524804169636487854560179125249601647056497124660547309437437 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 77942799607307511270655778106397510415781113666783539445486794352772937547745653623145424119991072034109949802462620870428848473679510962985483444512943563646613522703450112 rfl
  have hInt13 : (419133386680408512555957094736748989104183791059142512352363529876715013554278245174810043702711636376614966591413524804169636487854560179125249601647056497124660547309437437 : Int) * 1099511627776 < ((1718978122261 : Int)+1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 190147891179386507883424458063782860150761869904143466813194768694300420377797192421794396441500478436547669627584548945226044837428502728082122965056950836353386477296549887 rfl
  have hBridge14 : (rdn q11EdgeS000G007082P03AtanPositive.lo) = N3.frac (1718978122261) 1099511627776 := root129_rdn_cert (1718978122261 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt16 : ((1718978122263 : Int)-1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) < (419133386680652339620162690795799841427315060851948814008610081397291192483783305800831823353972785862113988470830034301035657227941035118029923857593619867457401838634630659 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 77942801081151679331908797302470727063513119225987193962167683496041942568975335164745685628393975856537476359736685571030230239480038922765416022632133136898041201645584383 rfl
  have hInt17 : (419133386680652339620162690795799841427315060851948814008610081397291192483783305800831823353972785862113988470830034301035657227941035118029923857593619867457401838634630659 : Int) * 1099511627776 ≤ (1718978122263 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 190147889705542339822171438867709643503029864344939812296513879551031415356567510880194134933097574614120143070310484244624663071627974768302190386937761263101958798354415616 rfl
  have hBridge18 : (rup q11EdgeS000G007082P03AtanPositive.hi) = N3.frac (1718978122263) 1099511627776 := root129_rup_cert (1718978122263 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G007082P03AtanValue.lo = N3.frac (1718978122261) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G007082P03AtanValue.hi = N3.frac (1718978122263) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1718978122261 : Int) * 1099511627776 = (1718978122261 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G007082P03AtanPositive.lo) = q11EdgeS000G007082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1718978122263 : Int) * 1099511627776 = (1718978122263 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G007082P03AtanPositive.hi) = q11EdgeS000G007082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G007082P03 : EV := ⟨⟨((-201272809821 : Rat) / 274877906944), ((-805091239279 : Rat) / 1099511627776)⟩, ⟨((634835389523 : Rat) / 1099511627776), ((1269670779051 : Rat) / 2199023255552)⟩, ⟨((1718978122261 : Rat) / 1099511627776), ((1718978122263 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G007082P03AtU_exact : edge q11EdgeS000G007082P03U q11EdgeS000G007082Y = q11EdgeS000G007082P03 := by
  refine q11Edge082_exact q11EdgeS000G007082P03U q11EdgeS000G007082Y q11EdgeS000G007082P03LogArgument q11EdgeS000G007082P03AtanArgument q11EdgeS000G007082P03LogValue q11EdgeS000G007082P03AtanValue q11EdgeS000G007082P03
    q11EdgeS000G007082P03LogArgument_exact q11EdgeS000G007082P03AtanArgument_exact q11EdgeS000G007082P03LogValue_exact q11EdgeS000G007082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082P03U = N3.frac (2226717934673028776511) (1250041363940881351250) := rfl
  have hBridge5 : q11EdgeS000G007082Y = N3.frac (13173204390000000) (1000033091152705081) := rfl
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
  have hInt17 : 0 < (1250041363940881351250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1250041363940881351249 rfl
  have hInt18 : (0 : Int) * 1250041363940881351250 ≤ (2226717934673028776511 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2226717934673028776511 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G007082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000033091152705081 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000033091152705080 rfl
  have hInt22 : (0 : Int) * 1000033091152705081 ≤ (13173204390000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13173204390000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G007082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G007082P03LogValue.lo = N3.frac (634835389523) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G007082P03LogValue.hi = N3.frac (1269670779051) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (634835389523 : Int) * (1099511627776 : Int) = (634835389523 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P03LogValue.lo) = N3.frac (634835389523) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1269670779051 : Int) * (2199023255552 : Int) = (1269670779051 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P03LogValue.hi) = N3.frac (1269670779051) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G007082P03AtanValue.lo = N3.frac (1718978122261) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G007082P03AtanValue.hi = N3.frac (1718978122263) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((634835389523 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-464676238253 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P03LogValue.lo) - (1 : Rat)) = N3.frac (-464676238253) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250041363940881351250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1374435014853969684744969912320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2226717934673028776511 : Int) * (-464676238253 : Int) * (1374435014853969684744969912320000 : Int) = (-1034702913534352409407150526075283 : Int) * 1250041363940881351250 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G007082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P03LogValue.lo) - (1 : Rat))) = N3.frac (-1034702913534352409407150526075283) (1374435014853969684744969912320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000033091152705081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8590218842837310529656061952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (13173204390000000 : Int) * (1718978122261 : Int) * (8590218842837310529656061952 : Int) = (176909766769395015045234375 : Int) * 1000033091152705081 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G007082Y * q11EdgeS000G007082P03AtanValue.lo) = N3.frac (176909766769395015045234375) (8590218842837310529656061952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1374435014853969684744969912320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8590218842837310529656061952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1374435014853969684744969912320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1034702913534352409407150526075283 : Int) * 8590218842837310529656061952 + (176909766769395015045234375 : Int) * 1374435014853969684744969912320000) * (1374435014853969684744969912320000 : Int) = (-1006397350851249206999913026075283 : Int) * 1374435014853969684744969912320000 * 8590218842837310529656061952 := rfl
  have hBridge57 : ((q11EdgeS000G007082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G007082Y * q11EdgeS000G007082P03AtanValue.lo)) = N3.frac (-1006397350851249206999913026075283) (1374435014853969684744969912320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1269670779051 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-929352476501 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P03LogValue.hi) - (1 : Rat)) = N3.frac (-929352476501) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250041363940881351250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2748870029707939369489939824640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2226717934673028776511 : Int) * (-929352476501 : Int) * (2748870029707939369489939824640000 : Int) = (-2069405827057571229140935908268011 : Int) * 1250041363940881351250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G007082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P03LogValue.hi) - (1 : Rat))) = N3.frac (-2069405827057571229140935908268011) (2748870029707939369489939824640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000033091152705081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8590218842837310529656061952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (13173204390000000 : Int) * (1718978122263 : Int) * (8590218842837310529656061952 : Int) = (176909766769600846363828125 : Int) * 1000033091152705081 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G007082Y * q11EdgeS000G007082P03AtanValue.hi) = N3.frac (176909766769600846363828125) (8590218842837310529656061952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2748870029707939369489939824640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8590218842837310529656061952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2748870029707939369489939824640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2069405827057571229140935908268011 : Int) * 8590218842837310529656061952 + (176909766769600846363828125 : Int) * 2748870029707939369489939824640000) * (2748870029707939369489939824640000 : Int) = (-2012794701691298958304510908268011 : Int) * 2748870029707939369489939824640000 * 8590218842837310529656061952 := rfl
  have hBridge77 : ((q11EdgeS000G007082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G007082Y * q11EdgeS000G007082P03AtanValue.hi)) = N3.frac (-2012794701691298958304510908268011) (2748870029707939369489939824640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1374435014853969684744969912320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-805091239284 : Int) * 1374435014853969684744969912320000 ≤ (-1006397350851249206999913026075283 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 194206946791071404541275529019392 rfl
  have hInt80 : (-1006397350851249206999913026075283 : Int) * 1099511627776 < ((-805091239284 : Int)+1) * 1374435014853969684744969912320000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1180228068062898280203694383300607 rfl
  have hBridge81 : (rdn ((q11EdgeS000G007082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G007082Y * q11EdgeS000G007082P03AtanValue.lo))) = N3.frac (-805091239284) 1099511627776 := root129_rdn_cert (-805091239284 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2748870029707939369489939824640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-805091239279 : Int)-1) * 2748870029707939369489939824640000 < (-2012794701691298958304510908268011 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1706865536511533078734488379326463 rfl
  have hInt84 : (-2012794701691298958304510908268011 : Int) * 1099511627776 ≤ (-805091239279 : Int) * 2748870029707939369489939824640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1042004493196406290755451445313536 rfl
  have hBridge85 : (rup ((q11EdgeS000G007082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G007082Y * q11EdgeS000G007082P03AtanValue.hi))) = N3.frac (-805091239279) 1099511627776 := root129_rup_cert (-805091239279 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G007082P03.g.lo = N3.frac (-201272809821) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-805091239284 : Int) * 274877906944 = (-201272809821 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G007082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G007082Y * q11EdgeS000G007082P03AtanValue.lo))) = q11EdgeS000G007082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G007082P03.g.hi = N3.frac (-805091239279) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-805091239279 : Int) * 1099511627776 = (-805091239279 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G007082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G007082Y * q11EdgeS000G007082P03AtanValue.hi))) = q11EdgeS000G007082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G007082P03.l.lo = N3.frac (634835389523) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (634835389523 : Int) * 1099511627776 = (634835389523 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P03LogValue.lo) = q11EdgeS000G007082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G007082P03.l.hi = N3.frac (1269670779051) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1269670779051 : Int) * 2199023255552 = (1269670779051 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P03LogValue.hi) = q11EdgeS000G007082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G007082P03.a.lo = N3.frac (1718978122261) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1718978122261 : Int) * 1099511627776 = (1718978122261 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G007082P03AtanValue.lo = q11EdgeS000G007082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G007082P03.a.hi = N3.frac (1718978122263) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1718978122263 : Int) * 1099511627776 = (1718978122263 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G007082P03AtanValue.hi = q11EdgeS000G007082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G007082P03_exact : edge (q11EdgeS000G007082X - pinnedEdge 3) q11EdgeS000G007082Y = q11EdgeS000G007082P03 := by
  rw [q11EdgeS000G007082P03U_exact]
  exact q11EdgeS000G007082P03AtU_exact

end Li2Lean.P0.Q11Data
end
