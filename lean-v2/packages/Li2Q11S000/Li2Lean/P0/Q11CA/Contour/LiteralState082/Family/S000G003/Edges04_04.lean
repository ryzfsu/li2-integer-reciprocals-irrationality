/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G003.Coordinates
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
def q11EdgeS000G003082P04U : Rat := ((8281967564014809931771 : Rat) / 5000036031976438645000)
def q11EdgeS000G003082P04LogArgument : Rat := ((68591931507831614336327669485767061675196441 : Rat) / 25000360321062689776075068417449436025000000)
def q11EdgeS000G003082P04AtanArgument : Rat := ((8281967564014809931771 : Rat) / 30737215850000000000)
theorem q11EdgeS000G003082P04U_exact : q11EdgeS000G003082X - pinnedEdge 4 = q11EdgeS000G003082P04U := by
  have hBridge1 : q11EdgeS000G003082X = N3.frac (12031994587997138915521) (5000036031976438645000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031994587997138915521 : Int) * 32 - (24 : Int) * 5000036031976438645000) * (5000036031976438645000 : Int) = (8281967564014809931771 : Int) * 5000036031976438645000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G003082X - pinnedEdge 4) = N3.frac (8281967564014809931771) (5000036031976438645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G003082P04U = N3.frac (8281967564014809931771) (5000036031976438645000) := rfl
  have hInt9 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8281967564014809931771 : Int) * 5000036031976438645000 = (8281967564014809931771 : Int) * 5000036031976438645000 := rfl
  have hBridge12 : (q11EdgeS000G003082X - pinnedEdge 4) = q11EdgeS000G003082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G003082P04LogArgument_exact : q11EdgeS000G003082P04U ^ 2 + q11EdgeS000G003082Y ^ 2 = q11EdgeS000G003082P04LogArgument := by
  have hBridge1 : q11EdgeS000G003082P04U = N3.frac (8281967564014809931771) (5000036031976438645000) := rfl
  have hInt2 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25000360321062689776075068417449436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8281967564014809931771 : Int) * (8281967564014809931771 : Int) * (25000360321062689776075068417449436025000000 : Int) = (68590986731393404845105169485767061675196441 : Int) * 5000036031976438645000 * 5000036031976438645000 := rfl
  have hBridge6 : (q11EdgeS000G003082P04U * q11EdgeS000G003082P04U) = N3.frac (68590986731393404845105169485767061675196441) (25000360321062689776075068417449436025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P04U ^ 2) = (q11EdgeS000G003082P04U * q11EdgeS000G003082P04U) := pow_two q11EdgeS000G003082P04U
  have hBridge8 : (q11EdgeS000G003082P04U ^ 2) = N3.frac (68590986731393404845105169485767061675196441) (25000360321062689776075068417449436025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082Y = N3.frac (6147443170000000) (1000007206395287729) := rfl
  have hInt10 : (1000007206395287729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000007206395287729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000014412842507591043002736697977441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6147443170000000 : Int) * (6147443170000000 : Int) * (1000014412842507591043002736697977441 : Int) = (37791057528379648900000000000000 : Int) * 1000007206395287729 * 1000007206395287729 := rfl
  have hBridge14 : (q11EdgeS000G003082Y * q11EdgeS000G003082Y) = N3.frac (37791057528379648900000000000000) (1000014412842507591043002736697977441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G003082Y ^ 2) = (q11EdgeS000G003082Y * q11EdgeS000G003082Y) := pow_two q11EdgeS000G003082Y
  have hBridge16 : (q11EdgeS000G003082Y ^ 2) = N3.frac (37791057528379648900000000000000) (1000014412842507591043002736697977441) := hBridge15.trans hBridge14
  have hInt17 : (25000360321062689776075068417449436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000014412842507591043002736697977441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25000360321062689776075068417449436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((68590986731393404845105169485767061675196441 : Int) * 1000014412842507591043002736697977441 + (37791057528379648900000000000000 : Int) * 25000360321062689776075068417449436025000000) * (25000360321062689776075068417449436025000000 : Int) = (68591931507831614336327669485767061675196441 : Int) * 25000360321062689776075068417449436025000000 * 1000014412842507591043002736697977441 := rfl
  have hBridge21 : ((q11EdgeS000G003082P04U ^ 2) + (q11EdgeS000G003082Y ^ 2)) = N3.frac (68591931507831614336327669485767061675196441) (25000360321062689776075068417449436025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G003082P04LogArgument = N3.frac (68591931507831614336327669485767061675196441) (25000360321062689776075068417449436025000000) := rfl
  have hInt23 : (25000360321062689776075068417449436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25000360321062689776075068417449436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (68591931507831614336327669485767061675196441 : Int) * 25000360321062689776075068417449436025000000 = (68591931507831614336327669485767061675196441 : Int) * 25000360321062689776075068417449436025000000 := rfl
  have hBridge26 : ((q11EdgeS000G003082P04U ^ 2) + (q11EdgeS000G003082Y ^ 2)) = q11EdgeS000G003082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G003082P04AtanArgument_exact : q11EdgeS000G003082P04U / q11EdgeS000G003082Y = q11EdgeS000G003082P04AtanArgument := by
  have hBridge1 : q11EdgeS000G003082P04U = N3.frac (8281967564014809931771) (5000036031976438645000) := rfl
  have hBridge2 : q11EdgeS000G003082Y = N3.frac (6147443170000000) (1000007206395287729) := rfl
  have hInt3 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000007206395287729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30737215850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6147443170000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8281967564014809931771 : Int) * 1000007206395287729 * (30737215850000000000 : Int) = (8281967564014809931771 : Int) * 5000036031976438645000 * (6147443170000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G003082P04U / q11EdgeS000G003082Y) = N3.frac (8281967564014809931771) (30737215850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G003082P04AtanArgument = N3.frac (8281967564014809931771) (30737215850000000000) := rfl
  have hInt10 : (30737215850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (30737215850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8281967564014809931771 : Int) * 30737215850000000000 = (8281967564014809931771 : Int) * 30737215850000000000 := rfl
  have hBridge13 : (q11EdgeS000G003082P04U / q11EdgeS000G003082Y) = q11EdgeS000G003082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G003082P04LogK : Int := 2
def q11EdgeS000G003082P04LogDown : Rat := ((754165392977 : Rat) / 1099511627776)
def q11EdgeS000G003082P04LogUp : Rat := ((377082696489 : Rat) / 549755813888)
def q11EdgeS000G003082P04LogY : Rat := ((-345346234799 : Rat) / 1853677020753)
theorem q11EdgeS000G003082P04LogK_exact : logRed q11EdgeS000G003082P04LogArgument = q11EdgeS000G003082P04LogK := by
  have hBridge1 : q11EdgeS000G003082P04LogArgument = N3.frac (68591931507831614336327669485767061675196441) (25000360321062689776075068417449436025000000) := rfl
  have hInt2 : (25000360321062689776075068417449436025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (9534329209391987502361668942952436352053161 : Int) * 68591931507831614336327669485767061675196441 + (-26158745222274257270853855917579253955058974 : Int) * 25000360321062689776075068417449436025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G003082P04LogArgument.num = (68591931507831614336327669485767061675196441 : Int) ∧ q11EdgeS000G003082P04LogArgument.den = (25000360321062689776075068417449436025000000 : Nat) := N3.canonical hInt2 (9534329209391987502361668942952436352053161) (-26158745222274257270853855917579253955058974) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 68591931507831614336327669485767061675196441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (68591931507831614336327669485767061675196441 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 68591931507831614336327669485767061675196441 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25000360321062689776075068417449436025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25000360321062689776075068417449436025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25000360321062689776075068417449436025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (25000360321062689776075068417449436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50000720642125379552150136834898872050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (68591931507831614336327669485767061675196441 : Int) * 1 * (50000720642125379552150136834898872050000000 : Int) = (68591931507831614336327669485767061675196441 : Int) * 25000360321062689776075068417449436025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G003082P04LogArgument / pow2z (1 : Int)) = N3.frac (68591931507831614336327669485767061675196441) (50000720642125379552150136834898872050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (50000720642125379552150136834898872050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50000720642125379552150136834898872049999999 rfl
  have hInt41 : (4 : Int) * 50000720642125379552150136834898872050000000 < (68591931507831614336327669485767061675196441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5772911954993324800382461117705696825589322 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G003082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G003082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G003082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 68591931507831614336327669485767061675196441 : Int) - (Nat.log2 25000360321062689776075068417449436025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G003082P04LogArgument (1) he hBridge42
theorem q11EdgeS000G003082P04LogDown_exact : rdn (q11EdgeS000G003082P04LogArgument / pow2z q11EdgeS000G003082P04LogK) = q11EdgeS000G003082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G003082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G003082P04LogK]
  have hBridge8 : pow2z q11EdgeS000G003082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082P04LogArgument = N3.frac (68591931507831614336327669485767061675196441) (25000360321062689776075068417449436025000000) := rfl
  have hInt10 : (25000360321062689776075068417449436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100001441284250759104300273669797744100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68591931507831614336327669485767061675196441 : Int) * 1 * (100001441284250759104300273669797744100000000 : Int) = (68591931507831614336327669485767061675196441 : Int) * 25000360321062689776075068417449436025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082P04LogArgument / pow2z q11EdgeS000G003082P04LogK) = N3.frac (68591931507831614336327669485767061675196441) (100001441284250759104300273669797744100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100001441284250759104300273669797744100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (754165392977 : Int) * 100001441284250759104300273669797744100000000 ≤ (68591931507831614336327669485767061675196441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 72475070144317383612605231175241062771945216 rfl
  have hInt18 : (68591931507831614336327669485767061675196441 : Int) * 1099511627776 < ((754165392977 : Int)+1) * 100001441284250759104300273669797744100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27526371139933375491695042494556681328054783 rfl
  have hBridge19 : (rdn (q11EdgeS000G003082P04LogArgument / pow2z q11EdgeS000G003082P04LogK)) = N3.frac (754165392977) 1099511627776 := root129_rdn_cert (754165392977 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G003082P04LogDown = N3.frac (754165392977) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (754165392977 : Int) * 1099511627776 = (754165392977 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G003082P04LogArgument / pow2z q11EdgeS000G003082P04LogK)) = q11EdgeS000G003082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G003082P04LogUp_exact : rup (q11EdgeS000G003082P04LogArgument / pow2z q11EdgeS000G003082P04LogK) = q11EdgeS000G003082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G003082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G003082P04LogK]
  have hBridge8 : pow2z q11EdgeS000G003082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082P04LogArgument = N3.frac (68591931507831614336327669485767061675196441) (25000360321062689776075068417449436025000000) := rfl
  have hInt10 : (25000360321062689776075068417449436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100001441284250759104300273669797744100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68591931507831614336327669485767061675196441 : Int) * 1 * (100001441284250759104300273669797744100000000 : Int) = (68591931507831614336327669485767061675196441 : Int) * 25000360321062689776075068417449436025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082P04LogArgument / pow2z q11EdgeS000G003082P04LogK) = N3.frac (68591931507831614336327669485767061675196441) (100001441284250759104300273669797744100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100001441284250759104300273669797744100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((754165392978 : Int)-1) * 100001441284250759104300273669797744100000000 < (68591931507831614336327669485767061675196441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72475070144317383612605231175241062771945215 rfl
  have hInt18 : (68591931507831614336327669485767061675196441 : Int) * 1099511627776 ≤ (754165392978 : Int) * 100001441284250759104300273669797744100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27526371139933375491695042494556681328054784 rfl
  have hBridge19 : (rup (q11EdgeS000G003082P04LogArgument / pow2z q11EdgeS000G003082P04LogK)) = N3.frac (754165392978) 1099511627776 := root129_rup_cert (754165392978 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G003082P04LogUp = N3.frac (377082696489) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (754165392978 : Int) * 549755813888 = (377082696489 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G003082P04LogArgument / pow2z q11EdgeS000G003082P04LogK)) = q11EdgeS000G003082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G003082P04LogY_exact : logCoordinate q11EdgeS000G003082P04LogDown = q11EdgeS000G003082P04LogY := by
  have hBridge1 : q11EdgeS000G003082P04LogDown = N3.frac (754165392977) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((754165392977 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-345346234799 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G003082P04LogDown - (1 : Rat)) = N3.frac (-345346234799) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((754165392977 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1853677020753 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G003082P04LogDown + (1 : Rat)) = N3.frac (1853677020753) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1853677020753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1853677020753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-345346234799 : Int) * 1099511627776 * (1853677020753 : Int) = (-345346234799 : Int) * 1099511627776 * (1853677020753 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G003082P04LogDown - (1 : Rat)) / (q11EdgeS000G003082P04LogDown + (1 : Rat))) = N3.frac (-345346234799) (1853677020753) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G003082P04LogDown = ((q11EdgeS000G003082P04LogDown - (1 : Rat)) / (q11EdgeS000G003082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G003082P04LogDown = N3.frac (-345346234799) (1853677020753) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G003082P04LogY = N3.frac (-345346234799) (1853677020753) := rfl
  have hInt23 : (1853677020753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1853677020753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-345346234799 : Int) * 1853677020753 = (-345346234799 : Int) * 1853677020753 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G003082P04LogDown = q11EdgeS000G003082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G003082P04LogH0 : Rat := ((186596393853146583113989439359382283122210363788381814585241850549908161169375152043199717505106904260969174918586125648880268 : Rat) / 184417186277177992232994955413851933394304444455764282982731828311489066379269226601487290297051013280401039768179331231208865)
def q11EdgeS000G003082P04LogH1 : Rat := ((18272128856943448195457431429508023870538573048669482015861513587223028112584961743831181102635880203 : Rat) / 53670205618292887562709264387765337494717217232424799647569046849785822242035990336091127249579945985)
def q11EdgeS000G003082P04LogH2 : Rat := ((3203483426589135693974856835617968612081942741964191129292775293280183335008 : Rat) / 15619428043872634128160134645737958405791688768704573139672477301738587565665)
def q11EdgeS000G003082P04LogH3 : Rat := ((133481693059331094312592536915010338076168083664375 : Rat) / 909132095199432758682856338019686670139095477188237)
def q11EdgeS000G003082P04LogH4 : Rat := ((4318964407439279140743412 : Rat) / 37797303469944897919557099)
def q11EdgeS000G003082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G003082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G003082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G003082P04LogP1 : Rat := ((119264021889846038570401 : Rat) / 3436118497267717992687009)
def q11EdgeS000G003082P04LogP2 : Rat := ((14223906917341675053480202044277584167833300801 : Rat) / 11806910327265360502374757636619307404403837366081)
def q11EdgeS000G003082P04LogP3 : Rat := ((1696400345948970021144052707874369420741807881445748870148359048191201 : Rat) / 40569942971097750982234115962955736118939451347284605557590850134385941729)
def q11EdgeS000G003082P04LogP4 : Rat := ((202319527993200353202243523402485638352876650170412259832321468068045780595106425758947241601 : Rat) / 139403131476085422240803284124065811674590174629674804279400121687755382446846728145691239609298561)
def q11EdgeS000G003082P04LogP5 : Rat := ((24129440615324365291702475146254525302490918848843044994272012418689367529166215231604141207363383970007892394452001 : Rat) / 479005678642020759046740143932082943881310245339647488266835917692179393192907082081785169602729904624418285112154107094049)
def q11EdgeS000G003082P04LogP6 : Rat := ((2877774133735785168427400717702672847461751703788735899589429243122434174310478610059796155944087752517162049503179186565939100709853822401 : Rat) / 1645920272678123810390204192829957660340013236263160218297578222333253918537122132170689313447802973910356942706895093404807061506740634390183509441)
theorem q11EdgeS000G003082P04LogH6_exact : hsum (q11EdgeS000G003082P04LogY ^ 2) 6 0 = q11EdgeS000G003082P04LogH6 := by
  have hBridge1 : q11EdgeS000G003082P04LogY = N3.frac (-345346234799) (1853677020753) := rfl
  have hInt2 : (1853677020753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853677020753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3436118497267717992687009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345346234799 : Int) * (-345346234799 : Int) * (3436118497267717992687009 : Int) = (119264021889846038570401 : Int) * 1853677020753 * 1853677020753 := rfl
  have hBridge6 : (q11EdgeS000G003082P04LogY * q11EdgeS000G003082P04LogY) = N3.frac (119264021889846038570401) (3436118497267717992687009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P04LogY ^ 2) = (q11EdgeS000G003082P04LogY * q11EdgeS000G003082P04LogY) := pow_two q11EdgeS000G003082P04LogY
  have hBridge8 : (q11EdgeS000G003082P04LogY ^ 2) = N3.frac (119264021889846038570401) (3436118497267717992687009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G003082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G003082P04LogH5_exact : hsum (q11EdgeS000G003082P04LogY ^ 2) 5 1 = q11EdgeS000G003082P04LogH5 := by
  have hBridge1 : q11EdgeS000G003082P04LogY = N3.frac (-345346234799) (1853677020753) := rfl
  have hInt2 : (1853677020753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853677020753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3436118497267717992687009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345346234799 : Int) * (-345346234799 : Int) * (3436118497267717992687009 : Int) = (119264021889846038570401 : Int) * 1853677020753 * 1853677020753 := rfl
  have hBridge6 : (q11EdgeS000G003082P04LogY * q11EdgeS000G003082P04LogY) = N3.frac (119264021889846038570401) (3436118497267717992687009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P04LogY ^ 2) = (q11EdgeS000G003082P04LogY * q11EdgeS000G003082P04LogY) := pow_two q11EdgeS000G003082P04LogY
  have hBridge8 : (q11EdgeS000G003082P04LogY ^ 2) = N3.frac (119264021889846038570401) (3436118497267717992687009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G003082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3436118497267717992687009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119264021889846038570401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3436118497267717992687009 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G003082P04LogY ^ 2) * q11EdgeS000G003082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G003082P04LogY ^ 2) * q11EdgeS000G003082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G003082P04LogY ^ 2) * q11EdgeS000G003082P04LogH6)) = q11EdgeS000G003082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G003082P04LogY ^ 2) 5 0 q11EdgeS000G003082P04LogH6 q11EdgeS000G003082P04LogH5 q11EdgeS000G003082P04LogH6_exact hBridge32
theorem q11EdgeS000G003082P04LogH4_exact : hsum (q11EdgeS000G003082P04LogY ^ 2) 4 2 = q11EdgeS000G003082P04LogH4 := by
  have hBridge1 : q11EdgeS000G003082P04LogY = N3.frac (-345346234799) (1853677020753) := rfl
  have hInt2 : (1853677020753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853677020753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3436118497267717992687009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345346234799 : Int) * (-345346234799 : Int) * (3436118497267717992687009 : Int) = (119264021889846038570401 : Int) * 1853677020753 * 1853677020753 := rfl
  have hBridge6 : (q11EdgeS000G003082P04LogY * q11EdgeS000G003082P04LogY) = N3.frac (119264021889846038570401) (3436118497267717992687009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P04LogY ^ 2) = (q11EdgeS000G003082P04LogY * q11EdgeS000G003082P04LogY) := pow_two q11EdgeS000G003082P04LogY
  have hBridge8 : (q11EdgeS000G003082P04LogY ^ 2) = N3.frac (119264021889846038570401) (3436118497267717992687009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082P04LogH4 = N3.frac (4318964407439279140743412) (37797303469944897919557099) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G003082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3436118497267717992687009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37797303469944897919557099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119264021889846038570401 : Int) * (1 : Int) * (37797303469944897919557099 : Int) = (119264021889846038570401 : Int) * 3436118497267717992687009 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G003082P04LogY ^ 2) * q11EdgeS000G003082P04LogH5) = N3.frac (119264021889846038570401) (37797303469944897919557099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37797303469944897919557099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (37797303469944897919557099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37797303469944897919557099 + (119264021889846038570401 : Int) * 9) * (37797303469944897919557099 : Int) = (4318964407439279140743412 : Int) * 9 * 37797303469944897919557099 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G003082P04LogY ^ 2) * q11EdgeS000G003082P04LogH5)) = N3.frac (4318964407439279140743412) (37797303469944897919557099) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37797303469944897919557099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37797303469944897919557099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4318964407439279140743412 : Int) * 37797303469944897919557099 = (4318964407439279140743412 : Int) * 37797303469944897919557099 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G003082P04LogY ^ 2) * q11EdgeS000G003082P04LogH5)) = q11EdgeS000G003082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G003082P04LogY ^ 2) 4 1 q11EdgeS000G003082P04LogH5 q11EdgeS000G003082P04LogH4 q11EdgeS000G003082P04LogH5_exact hBridge32
theorem q11EdgeS000G003082P04LogH3_exact : hsum (q11EdgeS000G003082P04LogY ^ 2) 3 3 = q11EdgeS000G003082P04LogH3 := by
  have hBridge1 : q11EdgeS000G003082P04LogY = N3.frac (-345346234799) (1853677020753) := rfl
  have hInt2 : (1853677020753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853677020753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3436118497267717992687009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345346234799 : Int) * (-345346234799 : Int) * (3436118497267717992687009 : Int) = (119264021889846038570401 : Int) * 1853677020753 * 1853677020753 := rfl
  have hBridge6 : (q11EdgeS000G003082P04LogY * q11EdgeS000G003082P04LogY) = N3.frac (119264021889846038570401) (3436118497267717992687009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P04LogY ^ 2) = (q11EdgeS000G003082P04LogY * q11EdgeS000G003082P04LogY) := pow_two q11EdgeS000G003082P04LogY
  have hBridge8 : (q11EdgeS000G003082P04LogY ^ 2) = N3.frac (119264021889846038570401) (3436118497267717992687009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082P04LogH3 = N3.frac (133481693059331094312592536915010338076168083664375) (909132095199432758682856338019686670139095477188237) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G003082P04LogH4 = N3.frac (4318964407439279140743412) (37797303469944897919557099) := rfl
  have hInt19 : (3436118497267717992687009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (37797303469944897919557099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (129876013599918965526122334002812381448442211026891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119264021889846038570401 : Int) * (4318964407439279140743412 : Int) * (129876013599918965526122334002812381448442211026891 : Int) = (515097065630304112352886130313993803960838948212 : Int) * 3436118497267717992687009 * 37797303469944897919557099 := rfl
  have hBridge23 : ((q11EdgeS000G003082P04LogY ^ 2) * q11EdgeS000G003082P04LogH4) = N3.frac (515097065630304112352886130313993803960838948212) (129876013599918965526122334002812381448442211026891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (129876013599918965526122334002812381448442211026891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (909132095199432758682856338019686670139095477188237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 129876013599918965526122334002812381448442211026891 + (515097065630304112352886130313993803960838948212 : Int) * 7) * (909132095199432758682856338019686670139095477188237 : Int) = (133481693059331094312592536915010338076168083664375 : Int) * 7 * 129876013599918965526122334002812381448442211026891 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G003082P04LogY ^ 2) * q11EdgeS000G003082P04LogH4)) = N3.frac (133481693059331094312592536915010338076168083664375) (909132095199432758682856338019686670139095477188237) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (909132095199432758682856338019686670139095477188237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (909132095199432758682856338019686670139095477188237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (133481693059331094312592536915010338076168083664375 : Int) * 909132095199432758682856338019686670139095477188237 = (133481693059331094312592536915010338076168083664375 : Int) * 909132095199432758682856338019686670139095477188237 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G003082P04LogY ^ 2) * q11EdgeS000G003082P04LogH4)) = q11EdgeS000G003082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G003082P04LogY ^ 2) 3 2 q11EdgeS000G003082P04LogH4 q11EdgeS000G003082P04LogH3 q11EdgeS000G003082P04LogH4_exact hBridge32
theorem q11EdgeS000G003082P04LogH2_exact : hsum (q11EdgeS000G003082P04LogY ^ 2) 2 4 = q11EdgeS000G003082P04LogH2 := by
  have hBridge1 : q11EdgeS000G003082P04LogY = N3.frac (-345346234799) (1853677020753) := rfl
  have hInt2 : (1853677020753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853677020753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3436118497267717992687009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345346234799 : Int) * (-345346234799 : Int) * (3436118497267717992687009 : Int) = (119264021889846038570401 : Int) * 1853677020753 * 1853677020753 := rfl
  have hBridge6 : (q11EdgeS000G003082P04LogY * q11EdgeS000G003082P04LogY) = N3.frac (119264021889846038570401) (3436118497267717992687009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P04LogY ^ 2) = (q11EdgeS000G003082P04LogY * q11EdgeS000G003082P04LogY) := pow_two q11EdgeS000G003082P04LogY
  have hBridge8 : (q11EdgeS000G003082P04LogY ^ 2) = N3.frac (119264021889846038570401) (3436118497267717992687009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082P04LogH2 = N3.frac (3203483426589135693974856835617968612081942741964191129292775293280183335008) (15619428043872634128160134645737958405791688768704573139672477301738587565665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G003082P04LogH3 = N3.frac (133481693059331094312592536915010338076168083664375) (909132095199432758682856338019686670139095477188237) := rfl
  have hInt19 : (3436118497267717992687009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (909132095199432758682856338019686670139095477188237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3123885608774526825632026929147591681158337753740914627934495460347717513133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119264021889846038570401 : Int) * (133481693059331094312592536915010338076168083664375 : Int) * (3123885608774526825632026929147591681158337753740914627934495460347717513133 : Int) = (15919563562921773668565981294075386184720997644655300271655966586493164375 : Int) * 3436118497267717992687009 * 909132095199432758682856338019686670139095477188237 := rfl
  have hBridge23 : ((q11EdgeS000G003082P04LogY ^ 2) * q11EdgeS000G003082P04LogH3) = N3.frac (15919563562921773668565981294075386184720997644655300271655966586493164375) (3123885608774526825632026929147591681158337753740914627934495460347717513133) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3123885608774526825632026929147591681158337753740914627934495460347717513133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15619428043872634128160134645737958405791688768704573139672477301738587565665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3123885608774526825632026929147591681158337753740914627934495460347717513133 + (15919563562921773668565981294075386184720997644655300271655966586493164375 : Int) * 5) * (15619428043872634128160134645737958405791688768704573139672477301738587565665 : Int) = (3203483426589135693974856835617968612081942741964191129292775293280183335008 : Int) * 5 * 3123885608774526825632026929147591681158337753740914627934495460347717513133 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G003082P04LogY ^ 2) * q11EdgeS000G003082P04LogH3)) = N3.frac (3203483426589135693974856835617968612081942741964191129292775293280183335008) (15619428043872634128160134645737958405791688768704573139672477301738587565665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15619428043872634128160134645737958405791688768704573139672477301738587565665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15619428043872634128160134645737958405791688768704573139672477301738587565665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3203483426589135693974856835617968612081942741964191129292775293280183335008 : Int) * 15619428043872634128160134645737958405791688768704573139672477301738587565665 = (3203483426589135693974856835617968612081942741964191129292775293280183335008 : Int) * 15619428043872634128160134645737958405791688768704573139672477301738587565665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G003082P04LogY ^ 2) * q11EdgeS000G003082P04LogH3)) = q11EdgeS000G003082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G003082P04LogY ^ 2) 2 3 q11EdgeS000G003082P04LogH3 q11EdgeS000G003082P04LogH2 q11EdgeS000G003082P04LogH3_exact hBridge32
theorem q11EdgeS000G003082P04LogH1_exact : hsum (q11EdgeS000G003082P04LogY ^ 2) 1 5 = q11EdgeS000G003082P04LogH1 := by
  have hBridge1 : q11EdgeS000G003082P04LogY = N3.frac (-345346234799) (1853677020753) := rfl
  have hInt2 : (1853677020753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853677020753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3436118497267717992687009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345346234799 : Int) * (-345346234799 : Int) * (3436118497267717992687009 : Int) = (119264021889846038570401 : Int) * 1853677020753 * 1853677020753 := rfl
  have hBridge6 : (q11EdgeS000G003082P04LogY * q11EdgeS000G003082P04LogY) = N3.frac (119264021889846038570401) (3436118497267717992687009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P04LogY ^ 2) = (q11EdgeS000G003082P04LogY * q11EdgeS000G003082P04LogY) := pow_two q11EdgeS000G003082P04LogY
  have hBridge8 : (q11EdgeS000G003082P04LogY ^ 2) = N3.frac (119264021889846038570401) (3436118497267717992687009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082P04LogH1 = N3.frac (18272128856943448195457431429508023870538573048669482015861513587223028112584961743831181102635880203) (53670205618292887562709264387765337494717217232424799647569046849785822242035990336091127249579945985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G003082P04LogH2 = N3.frac (3203483426589135693974856835617968612081942741964191129292775293280183335008) (15619428043872634128160134645737958405791688768704573139672477301738587565665) := rfl
  have hInt19 : (3436118497267717992687009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15619428043872634128160134645737958405791688768704573139672477301738587565665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (53670205618292887562709264387765337494717217232424799647569046849785822242035990336091127249579945985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119264021889846038570401 : Int) * (3203483426589135693974856835617968612081942741964191129292775293280183335008 : Int) * (53670205618292887562709264387765337494717217232424799647569046849785822242035990336091127249579945985 : Int) = (382060317512485674554343300252911372299500637861215466671831303961087365239631631800805352775898208 : Int) * 3436118497267717992687009 * 15619428043872634128160134645737958405791688768704573139672477301738587565665 := rfl
  have hBridge23 : ((q11EdgeS000G003082P04LogY ^ 2) * q11EdgeS000G003082P04LogH2) = N3.frac (382060317512485674554343300252911372299500637861215466671831303961087365239631631800805352775898208) (53670205618292887562709264387765337494717217232424799647569046849785822242035990336091127249579945985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (53670205618292887562709264387765337494717217232424799647569046849785822242035990336091127249579945985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (53670205618292887562709264387765337494717217232424799647569046849785822242035990336091127249579945985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 53670205618292887562709264387765337494717217232424799647569046849785822242035990336091127249579945985 + (382060317512485674554343300252911372299500637861215466671831303961087365239631631800805352775898208 : Int) * 3) * (53670205618292887562709264387765337494717217232424799647569046849785822242035990336091127249579945985 : Int) = (18272128856943448195457431429508023870538573048669482015861513587223028112584961743831181102635880203 : Int) * 3 * 53670205618292887562709264387765337494717217232424799647569046849785822242035990336091127249579945985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G003082P04LogY ^ 2) * q11EdgeS000G003082P04LogH2)) = N3.frac (18272128856943448195457431429508023870538573048669482015861513587223028112584961743831181102635880203) (53670205618292887562709264387765337494717217232424799647569046849785822242035990336091127249579945985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (53670205618292887562709264387765337494717217232424799647569046849785822242035990336091127249579945985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (53670205618292887562709264387765337494717217232424799647569046849785822242035990336091127249579945985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18272128856943448195457431429508023870538573048669482015861513587223028112584961743831181102635880203 : Int) * 53670205618292887562709264387765337494717217232424799647569046849785822242035990336091127249579945985 = (18272128856943448195457431429508023870538573048669482015861513587223028112584961743831181102635880203 : Int) * 53670205618292887562709264387765337494717217232424799647569046849785822242035990336091127249579945985 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G003082P04LogY ^ 2) * q11EdgeS000G003082P04LogH2)) = q11EdgeS000G003082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G003082P04LogY ^ 2) 1 4 q11EdgeS000G003082P04LogH2 q11EdgeS000G003082P04LogH1 q11EdgeS000G003082P04LogH2_exact hBridge32
theorem q11EdgeS000G003082P04LogH0_exact : hsum (q11EdgeS000G003082P04LogY ^ 2) 0 6 = q11EdgeS000G003082P04LogH0 := by
  have hBridge1 : q11EdgeS000G003082P04LogY = N3.frac (-345346234799) (1853677020753) := rfl
  have hInt2 : (1853677020753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853677020753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3436118497267717992687009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345346234799 : Int) * (-345346234799 : Int) * (3436118497267717992687009 : Int) = (119264021889846038570401 : Int) * 1853677020753 * 1853677020753 := rfl
  have hBridge6 : (q11EdgeS000G003082P04LogY * q11EdgeS000G003082P04LogY) = N3.frac (119264021889846038570401) (3436118497267717992687009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P04LogY ^ 2) = (q11EdgeS000G003082P04LogY * q11EdgeS000G003082P04LogY) := pow_two q11EdgeS000G003082P04LogY
  have hBridge8 : (q11EdgeS000G003082P04LogY ^ 2) = N3.frac (119264021889846038570401) (3436118497267717992687009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082P04LogH0 = N3.frac (186596393853146583113989439359382283122210363788381814585241850549908161169375152043199717505106904260969174918586125648880268) (184417186277177992232994955413851933394304444455764282982731828311489066379269226601487290297051013280401039768179331231208865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G003082P04LogH1 = N3.frac (18272128856943448195457431429508023870538573048669482015861513587223028112584961743831181102635880203) (53670205618292887562709264387765337494717217232424799647569046849785822242035990336091127249579945985) := rfl
  have hInt19 : (3436118497267717992687009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (53670205618292887562709264387765337494717217232424799647569046849785822242035990336091127249579945985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (184417186277177992232994955413851933394304444455764282982731828311489066379269226601487290297051013280401039768179331231208865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119264021889846038570401 : Int) * (18272128856943448195457431429508023870538573048669482015861513587223028112584961743831181102635880203 : Int) * (184417186277177992232994955413851933394304444455764282982731828311489066379269226601487290297051013280401039768179331231208865 : Int) = (2179207575968590880994483945530349727905919332617531602510022238419094790105925441712427208055890980568135150406794417671403 : Int) * 3436118497267717992687009 * 53670205618292887562709264387765337494717217232424799647569046849785822242035990336091127249579945985 := rfl
  have hBridge23 : ((q11EdgeS000G003082P04LogY ^ 2) * q11EdgeS000G003082P04LogH1) = N3.frac (2179207575968590880994483945530349727905919332617531602510022238419094790105925441712427208055890980568135150406794417671403) (184417186277177992232994955413851933394304444455764282982731828311489066379269226601487290297051013280401039768179331231208865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (184417186277177992232994955413851933394304444455764282982731828311489066379269226601487290297051013280401039768179331231208865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (184417186277177992232994955413851933394304444455764282982731828311489066379269226601487290297051013280401039768179331231208865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 184417186277177992232994955413851933394304444455764282982731828311489066379269226601487290297051013280401039768179331231208865 + (2179207575968590880994483945530349727905919332617531602510022238419094790105925441712427208055890980568135150406794417671403 : Int) * 1) * (184417186277177992232994955413851933394304444455764282982731828311489066379269226601487290297051013280401039768179331231208865 : Int) = (186596393853146583113989439359382283122210363788381814585241850549908161169375152043199717505106904260969174918586125648880268 : Int) * 1 * 184417186277177992232994955413851933394304444455764282982731828311489066379269226601487290297051013280401039768179331231208865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G003082P04LogY ^ 2) * q11EdgeS000G003082P04LogH1)) = N3.frac (186596393853146583113989439359382283122210363788381814585241850549908161169375152043199717505106904260969174918586125648880268) (184417186277177992232994955413851933394304444455764282982731828311489066379269226601487290297051013280401039768179331231208865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (184417186277177992232994955413851933394304444455764282982731828311489066379269226601487290297051013280401039768179331231208865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (184417186277177992232994955413851933394304444455764282982731828311489066379269226601487290297051013280401039768179331231208865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (186596393853146583113989439359382283122210363788381814585241850549908161169375152043199717505106904260969174918586125648880268 : Int) * 184417186277177992232994955413851933394304444455764282982731828311489066379269226601487290297051013280401039768179331231208865 = (186596393853146583113989439359382283122210363788381814585241850549908161169375152043199717505106904260969174918586125648880268 : Int) * 184417186277177992232994955413851933394304444455764282982731828311489066379269226601487290297051013280401039768179331231208865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G003082P04LogY ^ 2) * q11EdgeS000G003082P04LogH1)) = q11EdgeS000G003082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G003082P04LogY ^ 2) 0 5 q11EdgeS000G003082P04LogH1 q11EdgeS000G003082P04LogH0 q11EdgeS000G003082P04LogH1_exact hBridge32
theorem q11EdgeS000G003082P04LogP0_exact : (q11EdgeS000G003082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G003082P04LogP0 := by
  have hBridge1 : q11EdgeS000G003082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G003082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G003082P04LogP1_exact : (q11EdgeS000G003082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G003082P04LogP1 := by
  have hBridge1 : q11EdgeS000G003082P04LogP1 = N3.frac (119264021889846038570401) (3436118497267717992687009) := rfl
  have hBridge2 : q11EdgeS000G003082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G003082P04LogY = N3.frac (-345346234799) (1853677020753) := rfl
  have hInt4 : (1853677020753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853677020753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3436118497267717992687009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345346234799 : Int) * (-345346234799 : Int) * (3436118497267717992687009 : Int) = (119264021889846038570401 : Int) * 1853677020753 * 1853677020753 := rfl
  have hBridge8 : (q11EdgeS000G003082P04LogY * q11EdgeS000G003082P04LogY) = N3.frac (119264021889846038570401) (3436118497267717992687009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P04LogY ^ 2) = (q11EdgeS000G003082P04LogY * q11EdgeS000G003082P04LogY) := pow_two q11EdgeS000G003082P04LogY
  have hBridge10 : (q11EdgeS000G003082P04LogY ^ 2) = N3.frac (119264021889846038570401) (3436118497267717992687009) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3436118497267717992687009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3436118497267717992687009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (119264021889846038570401 : Int) * (3436118497267717992687009 : Int) = (119264021889846038570401 : Int) * 1 * 3436118497267717992687009 := rfl
  have hBridge15 : (q11EdgeS000G003082P04LogP0 * (q11EdgeS000G003082P04LogY ^ 2)) = N3.frac (119264021889846038570401) (3436118497267717992687009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3436118497267717992687009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3436118497267717992687009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (119264021889846038570401 : Int) * 3436118497267717992687009 = (119264021889846038570401 : Int) * 3436118497267717992687009 := rfl
  have hBridge19 : (q11EdgeS000G003082P04LogP0 * (q11EdgeS000G003082P04LogY ^ 2)) = q11EdgeS000G003082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P04LogY ^ 2) 0 q11EdgeS000G003082P04LogP0 q11EdgeS000G003082P04LogP1 q11EdgeS000G003082P04LogP0_exact hBridge19
theorem q11EdgeS000G003082P04LogP2_exact : (q11EdgeS000G003082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G003082P04LogP2 := by
  have hBridge1 : q11EdgeS000G003082P04LogP2 = N3.frac (14223906917341675053480202044277584167833300801) (11806910327265360502374757636619307404403837366081) := rfl
  have hBridge2 : q11EdgeS000G003082P04LogP1 = N3.frac (119264021889846038570401) (3436118497267717992687009) := rfl
  have hBridge3 : q11EdgeS000G003082P04LogY = N3.frac (-345346234799) (1853677020753) := rfl
  have hInt4 : (1853677020753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853677020753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3436118497267717992687009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345346234799 : Int) * (-345346234799 : Int) * (3436118497267717992687009 : Int) = (119264021889846038570401 : Int) * 1853677020753 * 1853677020753 := rfl
  have hBridge8 : (q11EdgeS000G003082P04LogY * q11EdgeS000G003082P04LogY) = N3.frac (119264021889846038570401) (3436118497267717992687009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P04LogY ^ 2) = (q11EdgeS000G003082P04LogY * q11EdgeS000G003082P04LogY) := pow_two q11EdgeS000G003082P04LogY
  have hBridge10 : (q11EdgeS000G003082P04LogY ^ 2) = N3.frac (119264021889846038570401) (3436118497267717992687009) := hBridge9.trans hBridge8
  have hInt11 : (3436118497267717992687009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3436118497267717992687009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11806910327265360502374757636619307404403837366081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (119264021889846038570401 : Int) * (119264021889846038570401 : Int) * (11806910327265360502374757636619307404403837366081 : Int) = (14223906917341675053480202044277584167833300801 : Int) * 3436118497267717992687009 * 3436118497267717992687009 := rfl
  have hBridge15 : (q11EdgeS000G003082P04LogP1 * (q11EdgeS000G003082P04LogY ^ 2)) = N3.frac (14223906917341675053480202044277584167833300801) (11806910327265360502374757636619307404403837366081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11806910327265360502374757636619307404403837366081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11806910327265360502374757636619307404403837366081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14223906917341675053480202044277584167833300801 : Int) * 11806910327265360502374757636619307404403837366081 = (14223906917341675053480202044277584167833300801 : Int) * 11806910327265360502374757636619307404403837366081 := rfl
  have hBridge19 : (q11EdgeS000G003082P04LogP1 * (q11EdgeS000G003082P04LogY ^ 2)) = q11EdgeS000G003082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P04LogY ^ 2) 1 q11EdgeS000G003082P04LogP1 q11EdgeS000G003082P04LogP2 q11EdgeS000G003082P04LogP1_exact hBridge19
theorem q11EdgeS000G003082P04LogP3_exact : (q11EdgeS000G003082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G003082P04LogP3 := by
  have hBridge1 : q11EdgeS000G003082P04LogP3 = N3.frac (1696400345948970021144052707874369420741807881445748870148359048191201) (40569942971097750982234115962955736118939451347284605557590850134385941729) := rfl
  have hBridge2 : q11EdgeS000G003082P04LogP2 = N3.frac (14223906917341675053480202044277584167833300801) (11806910327265360502374757636619307404403837366081) := rfl
  have hBridge3 : q11EdgeS000G003082P04LogY = N3.frac (-345346234799) (1853677020753) := rfl
  have hInt4 : (1853677020753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853677020753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3436118497267717992687009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345346234799 : Int) * (-345346234799 : Int) * (3436118497267717992687009 : Int) = (119264021889846038570401 : Int) * 1853677020753 * 1853677020753 := rfl
  have hBridge8 : (q11EdgeS000G003082P04LogY * q11EdgeS000G003082P04LogY) = N3.frac (119264021889846038570401) (3436118497267717992687009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P04LogY ^ 2) = (q11EdgeS000G003082P04LogY * q11EdgeS000G003082P04LogY) := pow_two q11EdgeS000G003082P04LogY
  have hBridge10 : (q11EdgeS000G003082P04LogY ^ 2) = N3.frac (119264021889846038570401) (3436118497267717992687009) := hBridge9.trans hBridge8
  have hInt11 : (11806910327265360502374757636619307404403837366081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3436118497267717992687009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40569942971097750982234115962955736118939451347284605557590850134385941729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14223906917341675053480202044277584167833300801 : Int) * (119264021889846038570401 : Int) * (40569942971097750982234115962955736118939451347284605557590850134385941729 : Int) = (1696400345948970021144052707874369420741807881445748870148359048191201 : Int) * 11806910327265360502374757636619307404403837366081 * 3436118497267717992687009 := rfl
  have hBridge15 : (q11EdgeS000G003082P04LogP2 * (q11EdgeS000G003082P04LogY ^ 2)) = N3.frac (1696400345948970021144052707874369420741807881445748870148359048191201) (40569942971097750982234115962955736118939451347284605557590850134385941729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40569942971097750982234115962955736118939451347284605557590850134385941729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (40569942971097750982234115962955736118939451347284605557590850134385941729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1696400345948970021144052707874369420741807881445748870148359048191201 : Int) * 40569942971097750982234115962955736118939451347284605557590850134385941729 = (1696400345948970021144052707874369420741807881445748870148359048191201 : Int) * 40569942971097750982234115962955736118939451347284605557590850134385941729 := rfl
  have hBridge19 : (q11EdgeS000G003082P04LogP2 * (q11EdgeS000G003082P04LogY ^ 2)) = q11EdgeS000G003082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P04LogY ^ 2) 2 q11EdgeS000G003082P04LogP2 q11EdgeS000G003082P04LogP3 q11EdgeS000G003082P04LogP2_exact hBridge19
theorem q11EdgeS000G003082P04LogP4_exact : (q11EdgeS000G003082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G003082P04LogP4 := by
  have hBridge1 : q11EdgeS000G003082P04LogP4 = N3.frac (202319527993200353202243523402485638352876650170412259832321468068045780595106425758947241601) (139403131476085422240803284124065811674590174629674804279400121687755382446846728145691239609298561) := rfl
  have hBridge2 : q11EdgeS000G003082P04LogP3 = N3.frac (1696400345948970021144052707874369420741807881445748870148359048191201) (40569942971097750982234115962955736118939451347284605557590850134385941729) := rfl
  have hBridge3 : q11EdgeS000G003082P04LogY = N3.frac (-345346234799) (1853677020753) := rfl
  have hInt4 : (1853677020753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853677020753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3436118497267717992687009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345346234799 : Int) * (-345346234799 : Int) * (3436118497267717992687009 : Int) = (119264021889846038570401 : Int) * 1853677020753 * 1853677020753 := rfl
  have hBridge8 : (q11EdgeS000G003082P04LogY * q11EdgeS000G003082P04LogY) = N3.frac (119264021889846038570401) (3436118497267717992687009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P04LogY ^ 2) = (q11EdgeS000G003082P04LogY * q11EdgeS000G003082P04LogY) := pow_two q11EdgeS000G003082P04LogY
  have hBridge10 : (q11EdgeS000G003082P04LogY ^ 2) = N3.frac (119264021889846038570401) (3436118497267717992687009) := hBridge9.trans hBridge8
  have hInt11 : (40569942971097750982234115962955736118939451347284605557590850134385941729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3436118497267717992687009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (139403131476085422240803284124065811674590174629674804279400121687755382446846728145691239609298561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1696400345948970021144052707874369420741807881445748870148359048191201 : Int) * (119264021889846038570401 : Int) * (139403131476085422240803284124065811674590174629674804279400121687755382446846728145691239609298561 : Int) = (202319527993200353202243523402485638352876650170412259832321468068045780595106425758947241601 : Int) * 40569942971097750982234115962955736118939451347284605557590850134385941729 * 3436118497267717992687009 := rfl
  have hBridge15 : (q11EdgeS000G003082P04LogP3 * (q11EdgeS000G003082P04LogY ^ 2)) = N3.frac (202319527993200353202243523402485638352876650170412259832321468068045780595106425758947241601) (139403131476085422240803284124065811674590174629674804279400121687755382446846728145691239609298561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (139403131476085422240803284124065811674590174629674804279400121687755382446846728145691239609298561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (139403131476085422240803284124065811674590174629674804279400121687755382446846728145691239609298561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (202319527993200353202243523402485638352876650170412259832321468068045780595106425758947241601 : Int) * 139403131476085422240803284124065811674590174629674804279400121687755382446846728145691239609298561 = (202319527993200353202243523402485638352876650170412259832321468068045780595106425758947241601 : Int) * 139403131476085422240803284124065811674590174629674804279400121687755382446846728145691239609298561 := rfl
  have hBridge19 : (q11EdgeS000G003082P04LogP3 * (q11EdgeS000G003082P04LogY ^ 2)) = q11EdgeS000G003082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P04LogY ^ 2) 3 q11EdgeS000G003082P04LogP3 q11EdgeS000G003082P04LogP4 q11EdgeS000G003082P04LogP3_exact hBridge19
theorem q11EdgeS000G003082P04LogP5_exact : (q11EdgeS000G003082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G003082P04LogP5 := by
  have hBridge1 : q11EdgeS000G003082P04LogP5 = N3.frac (24129440615324365291702475146254525302490918848843044994272012418689367529166215231604141207363383970007892394452001) (479005678642020759046740143932082943881310245339647488266835917692179393192907082081785169602729904624418285112154107094049) := rfl
  have hBridge2 : q11EdgeS000G003082P04LogP4 = N3.frac (202319527993200353202243523402485638352876650170412259832321468068045780595106425758947241601) (139403131476085422240803284124065811674590174629674804279400121687755382446846728145691239609298561) := rfl
  have hBridge3 : q11EdgeS000G003082P04LogY = N3.frac (-345346234799) (1853677020753) := rfl
  have hInt4 : (1853677020753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853677020753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3436118497267717992687009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345346234799 : Int) * (-345346234799 : Int) * (3436118497267717992687009 : Int) = (119264021889846038570401 : Int) * 1853677020753 * 1853677020753 := rfl
  have hBridge8 : (q11EdgeS000G003082P04LogY * q11EdgeS000G003082P04LogY) = N3.frac (119264021889846038570401) (3436118497267717992687009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P04LogY ^ 2) = (q11EdgeS000G003082P04LogY * q11EdgeS000G003082P04LogY) := pow_two q11EdgeS000G003082P04LogY
  have hBridge10 : (q11EdgeS000G003082P04LogY ^ 2) = N3.frac (119264021889846038570401) (3436118497267717992687009) := hBridge9.trans hBridge8
  have hInt11 : (139403131476085422240803284124065811674590174629674804279400121687755382446846728145691239609298561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3436118497267717992687009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (479005678642020759046740143932082943881310245339647488266835917692179393192907082081785169602729904624418285112154107094049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (202319527993200353202243523402485638352876650170412259832321468068045780595106425758947241601 : Int) * (119264021889846038570401 : Int) * (479005678642020759046740143932082943881310245339647488266835917692179393192907082081785169602729904624418285112154107094049 : Int) = (24129440615324365291702475146254525302490918848843044994272012418689367529166215231604141207363383970007892394452001 : Int) * 139403131476085422240803284124065811674590174629674804279400121687755382446846728145691239609298561 * 3436118497267717992687009 := rfl
  have hBridge15 : (q11EdgeS000G003082P04LogP4 * (q11EdgeS000G003082P04LogY ^ 2)) = N3.frac (24129440615324365291702475146254525302490918848843044994272012418689367529166215231604141207363383970007892394452001) (479005678642020759046740143932082943881310245339647488266835917692179393192907082081785169602729904624418285112154107094049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (479005678642020759046740143932082943881310245339647488266835917692179393192907082081785169602729904624418285112154107094049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (479005678642020759046740143932082943881310245339647488266835917692179393192907082081785169602729904624418285112154107094049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24129440615324365291702475146254525302490918848843044994272012418689367529166215231604141207363383970007892394452001 : Int) * 479005678642020759046740143932082943881310245339647488266835917692179393192907082081785169602729904624418285112154107094049 = (24129440615324365291702475146254525302490918848843044994272012418689367529166215231604141207363383970007892394452001 : Int) * 479005678642020759046740143932082943881310245339647488266835917692179393192907082081785169602729904624418285112154107094049 := rfl
  have hBridge19 : (q11EdgeS000G003082P04LogP4 * (q11EdgeS000G003082P04LogY ^ 2)) = q11EdgeS000G003082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P04LogY ^ 2) 4 q11EdgeS000G003082P04LogP4 q11EdgeS000G003082P04LogP5 q11EdgeS000G003082P04LogP4_exact hBridge19
theorem q11EdgeS000G003082P04LogP6_exact : (q11EdgeS000G003082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G003082P04LogP6 := by
  have hBridge1 : q11EdgeS000G003082P04LogP6 = N3.frac (2877774133735785168427400717702672847461751703788735899589429243122434174310478610059796155944087752517162049503179186565939100709853822401) (1645920272678123810390204192829957660340013236263160218297578222333253918537122132170689313447802973910356942706895093404807061506740634390183509441) := rfl
  have hBridge2 : q11EdgeS000G003082P04LogP5 = N3.frac (24129440615324365291702475146254525302490918848843044994272012418689367529166215231604141207363383970007892394452001) (479005678642020759046740143932082943881310245339647488266835917692179393192907082081785169602729904624418285112154107094049) := rfl
  have hBridge3 : q11EdgeS000G003082P04LogY = N3.frac (-345346234799) (1853677020753) := rfl
  have hInt4 : (1853677020753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853677020753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3436118497267717992687009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345346234799 : Int) * (-345346234799 : Int) * (3436118497267717992687009 : Int) = (119264021889846038570401 : Int) * 1853677020753 * 1853677020753 := rfl
  have hBridge8 : (q11EdgeS000G003082P04LogY * q11EdgeS000G003082P04LogY) = N3.frac (119264021889846038570401) (3436118497267717992687009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P04LogY ^ 2) = (q11EdgeS000G003082P04LogY * q11EdgeS000G003082P04LogY) := pow_two q11EdgeS000G003082P04LogY
  have hBridge10 : (q11EdgeS000G003082P04LogY ^ 2) = N3.frac (119264021889846038570401) (3436118497267717992687009) := hBridge9.trans hBridge8
  have hInt11 : (479005678642020759046740143932082943881310245339647488266835917692179393192907082081785169602729904624418285112154107094049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3436118497267717992687009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1645920272678123810390204192829957660340013236263160218297578222333253918537122132170689313447802973910356942706895093404807061506740634390183509441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24129440615324365291702475146254525302490918848843044994272012418689367529166215231604141207363383970007892394452001 : Int) * (119264021889846038570401 : Int) * (1645920272678123810390204192829957660340013236263160218297578222333253918537122132170689313447802973910356942706895093404807061506740634390183509441 : Int) = (2877774133735785168427400717702672847461751703788735899589429243122434174310478610059796155944087752517162049503179186565939100709853822401 : Int) * 479005678642020759046740143932082943881310245339647488266835917692179393192907082081785169602729904624418285112154107094049 * 3436118497267717992687009 := rfl
  have hBridge15 : (q11EdgeS000G003082P04LogP5 * (q11EdgeS000G003082P04LogY ^ 2)) = N3.frac (2877774133735785168427400717702672847461751703788735899589429243122434174310478610059796155944087752517162049503179186565939100709853822401) (1645920272678123810390204192829957660340013236263160218297578222333253918537122132170689313447802973910356942706895093404807061506740634390183509441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1645920272678123810390204192829957660340013236263160218297578222333253918537122132170689313447802973910356942706895093404807061506740634390183509441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1645920272678123810390204192829957660340013236263160218297578222333253918537122132170689313447802973910356942706895093404807061506740634390183509441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2877774133735785168427400717702672847461751703788735899589429243122434174310478610059796155944087752517162049503179186565939100709853822401 : Int) * 1645920272678123810390204192829957660340013236263160218297578222333253918537122132170689313447802973910356942706895093404807061506740634390183509441 = (2877774133735785168427400717702672847461751703788735899589429243122434174310478610059796155944087752517162049503179186565939100709853822401 : Int) * 1645920272678123810390204192829957660340013236263160218297578222333253918537122132170689313447802973910356942706895093404807061506740634390183509441 := rfl
  have hBridge19 : (q11EdgeS000G003082P04LogP5 * (q11EdgeS000G003082P04LogY ^ 2)) = q11EdgeS000G003082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P04LogY ^ 2) 5 q11EdgeS000G003082P04LogP5 q11EdgeS000G003082P04LogP6 q11EdgeS000G003082P04LogP5_exact hBridge19
def q11EdgeS000G003082P04LogPositive : QI := ⟨((1109720233787 : Rat) / 1099511627776), ((1109720235273 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G003082P04LogPositive_exact : logPos q11EdgeS000G003082P04LogArgument q11EdgeS000G003082P04LogK = q11EdgeS000G003082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G003082P04LogArgument q11EdgeS000G003082P04LogK q11EdgeS000G003082P04LogDown q11EdgeS000G003082P04LogUp q11EdgeS000G003082P04LogY q11EdgeS000G003082P04LogH0 q11EdgeS000G003082P04LogP6 q11EdgeS000G003082P04LogPositive
    q11EdgeS000G003082P04LogDown_exact q11EdgeS000G003082P04LogUp_exact q11EdgeS000G003082P04LogY_exact q11EdgeS000G003082P04LogH0_exact q11EdgeS000G003082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082P04LogDown = N3.frac (754165392977) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G003082P04LogUp = N3.frac (377082696489) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G003082P04LogY = N3.frac (-345346234799) (1853677020753) := rfl
  have hBridge7 : q11EdgeS000G003082P04LogH0 = N3.frac (186596393853146583113989439359382283122210363788381814585241850549908161169375152043199717505106904260969174918586125648880268) (184417186277177992232994955413851933394304444455764282982731828311489066379269226601487290297051013280401039768179331231208865) := rfl
  have hBridge8 : q11EdgeS000G003082P04LogP6 = N3.frac (2877774133735785168427400717702672847461751703788735899589429243122434174310478610059796155944087752517162049503179186565939100709853822401) (1645920272678123810390204192829957660340013236263160218297578222333253918537122132170689313447802973910356942706895093404807061506740634390183509441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (754165392977 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 754165392976 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G003082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1853677020753 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1853677020752 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-345346234799 : Int) * 1 < (0 : Int) * 1853677020753 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 345346234798 rfl
  have hBridge16 : q11EdgeS000G003082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G003082P04LogY) = N3.frac (345346234799) (1853677020753) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-345346234799) (1853677020753))
  have hInt18 : (1853677020753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (184417186277177992232994955413851933394304444455764282982731828311489066379269226601487290297051013280401039768179331231208865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (341849900433930335918756262778027120042223253417427904577057552049589751047057236727939415476632366679273636802522136487699216287882575345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-345346234799 : Int) * (186596393853146583113989439359382283122210363788381814585241850549908161169375152043199717505106904260969174918586125648880268 : Int) * (341849900433930335918756262778027120042223253417427904577057552049589751047057236727939415476632366679273636802522136487699216287882575345 : Int) = (-64440362044255440217048365506611606090723555104733713288016614920209851095085365665627174232769119440504674252735345857441921264166046132 : Int) * 1853677020753 * 184417186277177992232994955413851933394304444455764282982731828311489066379269226601487290297051013280401039768179331231208865 := rfl
  have hBridge22 : (q11EdgeS000G003082P04LogY * q11EdgeS000G003082P04LogH0) = N3.frac (-64440362044255440217048365506611606090723555104733713288016614920209851095085365665627174232769119440504674252735345857441921264166046132) (341849900433930335918756262778027120042223253417427904577057552049589751047057236727939415476632366679273636802522136487699216287882575345) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (341849900433930335918756262778027120042223253417427904577057552049589751047057236727939415476632366679273636802522136487699216287882575345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (341849900433930335918756262778027120042223253417427904577057552049589751047057236727939415476632366679273636802522136487699216287882575345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-64440362044255440217048365506611606090723555104733713288016614920209851095085365665627174232769119440504674252735345857441921264166046132 : Int) * (341849900433930335918756262778027120042223253417427904577057552049589751047057236727939415476632366679273636802522136487699216287882575345 : Int) = (-128880724088510880434096731013223212181447110209467426576033229840419702190170731331254348465538238881009348505470691714883842528332092264 : Int) * 1 * 341849900433930335918756262778027120042223253417427904577057552049589751047057236727939415476632366679273636802522136487699216287882575345 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G003082P04LogY * q11EdgeS000G003082P04LogH0)) = N3.frac (-128880724088510880434096731013223212181447110209467426576033229840419702190170731331254348465538238881009348505470691714883842528332092264) (341849900433930335918756262778027120042223253417427904577057552049589751047057236727939415476632366679273636802522136487699216287882575345) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1853677020753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1645920272678123810390204192829957660340013236263160218297578222333253918537122132170689313447802973910356942706895093404807061506740634390183509441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3051004587454949929361785974580365039746206040792880736142563916769679972034155513996662463422298395251483844047726808053536412782591406383880582729542928429073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (345346234799 : Int) * (2877774133735785168427400717702672847461751703788735899589429243122434174310478610059796155944087752517162049503179186565939100709853822401 : Int) * (3051004587454949929361785974580365039746206040792880736142563916769679972034155513996662463422298395251483844047726808053536412782591406383880582729542928429073 : Int) = (993828461687607291804350889841008373049408015068463085871011519093757008265848239995777526700744548496652048424856980660770631169680085723863391932399 : Int) * 1853677020753 * 1645920272678123810390204192829957660340013236263160218297578222333253918537122132170689313447802973910356942706895093404807061506740634390183509441 := rfl
  have hBridge32 : ((-q11EdgeS000G003082P04LogY) * q11EdgeS000G003082P04LogP6) = N3.frac (993828461687607291804350889841008373049408015068463085871011519093757008265848239995777526700744548496652048424856980660770631169680085723863391932399) (3051004587454949929361785974580365039746206040792880736142563916769679972034155513996662463422298395251483844047726808053536412782591406383880582729542928429073) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1853677020753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1853677020753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3436118497267717992687009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-345346234799 : Int) * (-345346234799 : Int) * (3436118497267717992687009 : Int) = (119264021889846038570401 : Int) * 1853677020753 * 1853677020753 := rfl
  have hBridge37 : (q11EdgeS000G003082P04LogY * q11EdgeS000G003082P04LogY) = N3.frac (119264021889846038570401) (3436118497267717992687009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G003082P04LogY ^ 2) = (q11EdgeS000G003082P04LogY * q11EdgeS000G003082P04LogY) := pow_two q11EdgeS000G003082P04LogY
  have hBridge39 : (q11EdgeS000G003082P04LogY ^ 2) = N3.frac (119264021889846038570401) (3436118497267717992687009) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3436118497267717992687009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3436118497267717992687009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3436118497267717992687009 - (119264021889846038570401 : Int) * 1) * (3436118497267717992687009 : Int) = (3316854475377871954116608 : Int) * 1 * 3436118497267717992687009 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G003082P04LogY ^ 2)) = N3.frac (3316854475377871954116608) (3436118497267717992687009) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3051004587454949929361785974580365039746206040792880736142563916769679972034155513996662463422298395251483844047726808053536412782591406383880582729542928429073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3436118497267717992687009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2945107460160420172524459957799666877038689073901356981748702734907493250740063486696425541389284693325023701492496122464358493718405998499003543781986455781376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3316854475377871954116608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (993828461687607291804350889841008373049408015068463085871011519093757008265848239995777526700744548496652048424856980660770631169680085723863391932399 : Int) * 3436118497267717992687009 * (2945107460160420172524459957799666877038689073901356981748702734907493250740063486696425541389284693325023701492496122464358493718405998499003543781986455781376 : Int) = (993828461687607291804350889841008373049408015068463085871011519093757008265848239995777526700744548496652048424856980660770631169680085723863391932399 : Int) * 3051004587454949929361785974580365039746206040792880736142563916769679972034155513996662463422298395251483844047726808053536412782591406383880582729542928429073 * (3316854475377871954116608 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G003082P04LogY) * q11EdgeS000G003082P04LogP6) / ((1 : Rat) - (q11EdgeS000G003082P04LogY ^ 2))) = N3.frac (993828461687607291804350889841008373049408015068463085871011519093757008265848239995777526700744548496652048424856980660770631169680085723863391932399) (2945107460160420172524459957799666877038689073901356981748702734907493250740063486696425541389284693325023701492496122464358493718405998499003543781986455781376) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2945107460160420172524459957799666877038689073901356981748702734907493250740063486696425541389284693325023701492496122464358493718405998499003543781986455781376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1472553730080210086262229978899833438519344536950678490874351367453746625370031743348212770694642346662511850746248061232179246859202999249501771890993227890688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (993828461687607291804350889841008373049408015068463085871011519093757008265848239995777526700744548496652048424856980660770631169680085723863391932399 : Int) * (1472553730080210086262229978899833438519344536950678490874351367453746625370031743348212770694642346662511850746248061232179246859202999249501771890993227890688 : Int) = (993828461687607291804350889841008373049408015068463085871011519093757008265848239995777526700744548496652048424856980660770631169680085723863391932399 : Int) * 1 * 2945107460160420172524459957799666877038689073901356981748702734907493250740063486696425541389284693325023701492496122464358493718405998499003543781986455781376 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G003082P04LogY) * q11EdgeS000G003082P04LogP6) / ((1 : Rat) - (q11EdgeS000G003082P04LogY ^ 2)))) = N3.frac (993828461687607291804350889841008373049408015068463085871011519093757008265848239995777526700744548496652048424856980660770631169680085723863391932399) (1472553730080210086262229978899833438519344536950678490874351367453746625370031743348212770694642346662511850746248061232179246859202999249501771890993227890688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G003082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G003082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G003082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G003082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((377082696489 : Int) * 1099511627776 - (754165392977 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G003082P04LogUp - q11EdgeS000G003082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (754165392977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (754165392977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (754165392977 : Int) = (1 : Int) * 1099511627776 * (754165392977 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G003082P04LogUp - q11EdgeS000G003082P04LogDown) / q11EdgeS000G003082P04LogDown) = N3.frac (1) (754165392977) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (341849900433930335918756262778027120042223253417427904577057552049589751047057236727939415476632366679273636802522136487699216287882575345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1472553730080210086262229978899833438519344536950678490874351367453746625370031743348212770694642346662511850746248061232179246859202999249501771890993227890688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (566933186080880883210958541876435873829947646726011218986625276469692450767462221189061916717437303465067062537305503574389010040793154711058182178032392737914880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-128880724088510880434096731013223212181447110209467426576033229840419702190170731331254348465538238881009348505470691714883842528332092264 : Int) * 1472553730080210086262229978899833438519344536950678490874351367453746625370031743348212770694642346662511850746248061232179246859202999249501771890993227890688 - (993828461687607291804350889841008373049408015068463085871011519093757008265848239995777526700744548496652048424856980660770631169680085723863391932399 : Int) * 341849900433930335918756262778027120042223253417427904577057552049589751047057236727939415476632366679273636802522136487699216287882575345) * (566933186080880883210958541876435873829947646726011218986625276469692450767462221189061916717437303465067062537305503574389010040793154711058182178032392737914880 : Int) = (-213739303624082968206385149173918228697061006678642173608362656336260639298368285753363196171310058520206447751591181027231850191323847695656635290812262129333871 : Int) * 341849900433930335918756262778027120042223253417427904577057552049589751047057236727939415476632366679273636802522136487699216287882575345 * 1472553730080210086262229978899833438519344536950678490874351367453746625370031743348212770694642346662511850746248061232179246859202999249501771890993227890688 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G003082P04LogY * q11EdgeS000G003082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G003082P04LogY) * q11EdgeS000G003082P04LogP6) / ((1 : Rat) - (q11EdgeS000G003082P04LogY ^ 2))))) = N3.frac (-213739303624082968206385149173918228697061006678642173608362656336260639298368285753363196171310058520206447751591181027231850191323847695656635290812262129333871) (566933186080880883210958541876435873829947646726011218986625276469692450767462221189061916717437303465067062537305503574389010040793154711058182178032392737914880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G003082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (566933186080880883210958541876435873829947646726011218986625276469692450767462221189061916717437303465067062537305503574389010040793154711058182178032392737914880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (54066961868370140381904462993281924612993969605065462015783813139886136128183576697260085746520738932139116529207754476012135509566607924562280862620581888000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-213739303624082968206385149173918228697061006678642173608362656336260639298368285753363196171310058520206447751591181027231850191323847695656635290812262129333871 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 566933186080880883210958541876435873829947646726011218986625276469692450767462221189061916717437303465067062537305503574389010040793154711058182178032392737914880) * (54066961868370140381904462993281924612993969605065462015783813139886136128183576697260085746520738932139116529207754476012135509566607924562280862620581888000000000000000000000 : Int) = (54568955933721147596209939489190052273501118600715375933011588854071921097760437062238424089813015570798636413739484151946746204666860581867526808548413269317464024337579969217 : Int) * 566933186080880883210958541876435873829947646726011218986625276469692450767462221189061916717437303465067062537305503574389010040793154711058182178032392737914880 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G003082P04LogY * q11EdgeS000G003082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G003082P04LogY) * q11EdgeS000G003082P04LogP6) / ((1 : Rat) - (q11EdgeS000G003082P04LogY ^ 2))))) + ((q11EdgeS000G003082P04LogK : Rat) * L2.lo)) = N3.frac (54568955933721147596209939489190052273501118600715375933011588854071921097760437062238424089813015570798636413739484151946746204666860581867526808548413269317464024337579969217) (54066961868370140381904462993281924612993969605065462015783813139886136128183576697260085746520738932139116529207754476012135509566607924562280862620581888000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (341849900433930335918756262778027120042223253417427904577057552049589751047057236727939415476632366679273636802522136487699216287882575345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1472553730080210086262229978899833438519344536950678490874351367453746625370031743348212770694642346662511850746248061232179246859202999249501771890993227890688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (188977728693626961070319513958811957943315882242003739662208425489897483589154073729687305572479101155022354179101834524796336680264384903686060726010797579304960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-128880724088510880434096731013223212181447110209467426576033229840419702190170731331254348465538238881009348505470691714883842528332092264 : Int) * 1472553730080210086262229978899833438519344536950678490874351367453746625370031743348212770694642346662511850746248061232179246859202999249501771890993227890688 + (993828461687607291804350889841008373049408015068463085871011519093757008265848239995777526700744548496652048424856980660770631169680085723863391932399 : Int) * 341849900433930335918756262778027120042223253417427904577057552049589751047057236727939415476632366679273636802522136487699216287882575345) * (188977728693626961070319513958811957943315882242003739662208425489897483589154073729687305572479101155022354179101834524796336680264384903686060726010797579304960 : Int) = (-71246434286278350902309178161522681173161519810199334001882026738527256532058463129553350458187120986877715136389701246697325027510153898334323094479150113795547 : Int) * 341849900433930335918756262778027120042223253417427904577057552049589751047057236727939415476632366679273636802522136487699216287882575345 * 1472553730080210086262229978899833438519344536950678490874351367453746625370031743348212770694642346662511850746248061232179246859202999249501771890993227890688 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G003082P04LogY * q11EdgeS000G003082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G003082P04LogY) * q11EdgeS000G003082P04LogP6) / ((1 : Rat) - (q11EdgeS000G003082P04LogY ^ 2))))) = N3.frac (-71246434286278350902309178161522681173161519810199334001882026738527256532058463129553350458187120986877715136389701246697325027510153898334323094479150113795547) (188977728693626961070319513958811957943315882242003739662208425489897483589154073729687305572479101155022354179101834524796336680264384903686060726010797579304960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (188977728693626961070319513958811957943315882242003739662208425489897483589154073729687305572479101155022354179101834524796336680264384903686060726010797579304960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (754165392977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (188977728693626961070319513958811957943315882242003739662208425489897483589154073729687305572479101155022354179101834524796336680264384903686060726010797579304960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-71246434286278350902309178161522681173161519810199334001882026738527256532058463129553350458187120986877715136389701246697325027510153898334323094479150113795547 : Int) * 754165392977 + (1 : Int) * 188977728693626961070319513958811957943315882242003739662208425489897483589154073729687305572479101155022354179101834524796336680264384903686060726010797579304960) * (188977728693626961070319513958811957943315882242003739662208425489897483589154073729687305572479101155022354179101834524796336680264384903686060726010797579304960 : Int) = (-71246434286027772275321728646597735720510544477850335173072030265081492965472810948055512789700869494365033789470864273282615338075578292533143586051198170607067 : Int) * 188977728693626961070319513958811957943315882242003739662208425489897483589154073729687305572479101155022354179101834524796336680264384903686060726010797579304960 * 754165392977 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G003082P04LogY * q11EdgeS000G003082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G003082P04LogY) * q11EdgeS000G003082P04LogP6) / ((1 : Rat) - (q11EdgeS000G003082P04LogY ^ 2))))) + ((q11EdgeS000G003082P04LogUp - q11EdgeS000G003082P04LogDown) / q11EdgeS000G003082P04LogDown)) = N3.frac (-71246434286027772275321728646597735720510544477850335173072030265081492965472810948055512789700869494365033789470864273282615338075578292533143586051198170607067) (188977728693626961070319513958811957943315882242003739662208425489897483589154073729687305572479101155022354179101834524796336680264384903686060726010797579304960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G003082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (188977728693626961070319513958811957943315882242003739662208425489897483589154073729687305572479101155022354179101834524796336680264384903686060726010797579304960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (18022320622790046793968154331093974870997989868355154005261271046628712042727858899086695248840246310713038843069251492004045169855535974854093620873527296000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-71246434286027772275321728646597735720510544477850335173072030265081492965472810948055512789700869494365033789470864273282615338075578292533143586051198170607067 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 188977728693626961070319513958811957943315882242003739662208425489897483589154073729687305572479101155022354179101834524796336680264384903686060726010797579304960) * (18022320622790046793968154331093974870997989868355154005261271046628712042727858899086695248840246310713038843069251492004045169855535974854093620873527296000000000000000000000 : Int) = (18189652002257522328694285224420428779263126999774974192941731096170468972841122436265094136802040755944156010257288492693305072314558151249224995318885289822040492127548450581 : Int) * 188977728693626961070319513958811957943315882242003739662208425489897483589154073729687305572479101155022354179101834524796336680264384903686060726010797579304960 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G003082P04LogY * q11EdgeS000G003082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G003082P04LogY) * q11EdgeS000G003082P04LogP6) / ((1 : Rat) - (q11EdgeS000G003082P04LogY ^ 2))))) + ((q11EdgeS000G003082P04LogUp - q11EdgeS000G003082P04LogDown) / q11EdgeS000G003082P04LogDown)) + ((q11EdgeS000G003082P04LogK : Rat) * L2.hi)) = N3.frac (18189652002257522328694285224420428779263126999774974192941731096170468972841122436265094136802040755944156010257288492693305072314558151249224995318885289822040492127548450581) (18022320622790046793968154331093974870997989868355154005261271046628712042727858899086695248840246310713038843069251492004045169855535974854093620873527296000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (54066961868370140381904462993281924612993969605065462015783813139886136128183576697260085746520738932139116529207754476012135509566607924562280862620581888000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1109720233787 : Int) * 54066961868370140381904462993281924612993969605065462015783813139886136128183576697260085746520738932139116529207754476012135509566607924562280862620581888000000000000000000000 ≤ (54568955933721147596209939489190052273501118600715375933011588854071921097760437062238424089813015570798636413739484151946746204666860581867526808548413269317464024337579969217 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2026457126509998786309139130767015074977822582565393167910973246029250257661416230659140102629372791821920096039137634629405078993732753116023219864896047732232082355642171392 rfl
  have hInt115 : (54568955933721147596209939489190052273501118600715375933011588854071921097760437062238424089813015570798636413739484151946746204666860581867526808548413269317464024337579969217 : Int) * 1099511627776 < ((1109720233787 : Int)+1) * 54066961868370140381904462993281924612993969605065462015783813139886136128183576697260085746520738932139116529207754476012135509566607924562280862620581888000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52040504741860141595595323862514909538016147022500068847872839893856885870522160466600945643891366140317196433168616841382730430572875171446257642755685840267767917644357828607 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G003082P04LogY * q11EdgeS000G003082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G003082P04LogY) * q11EdgeS000G003082P04LogP6) / ((1 : Rat) - (q11EdgeS000G003082P04LogY ^ 2))))) + ((q11EdgeS000G003082P04LogK : Rat) * L2.lo))) = N3.frac (1109720233787) 1099511627776 := root129_rdn_cert (1109720233787 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (18022320622790046793968154331093974870997989868355154005261271046628712042727858899086695248840246310713038843069251492004045169855535974854093620873527296000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1109720235273 : Int)-1) * 18022320622790046793968154331093974870997989868355154005261271046628712042727858899086695248840246310713038843069251492004045169855535974854093620873527296000000000000000000000 < (18189652002257522328694285224420428779263126999774974192941731096170468972841122436265094136802040755944156010257288492693305072314558151249224995318885289822040492127548450581 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11157709101090124994119534289932195188243250217423815775093129823545971165442110737122737579949043583600570873583309730136640515499933633448464132419282348944910310622002937855 rfl
  have hInt119 : (18189652002257522328694285224420428779263126999774974192941731096170468972841122436265094136802040755944156010257288492693305072314558151249224995318885289822040492127548450581 : Int) * 1099511627776 ≤ (1109720235273 : Int) * 18022320622790046793968154331093974870997989868355154005261271046628712042727858899086695248840246310713038843069251492004045169855535974854093620873527296000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6864611521699921799848620041161779682754739650931338230168141223082740877285748161963957668891202727112467969485941761867404654355602341405629488454244947055089689377997062144 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G003082P04LogY * q11EdgeS000G003082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G003082P04LogY) * q11EdgeS000G003082P04LogP6) / ((1 : Rat) - (q11EdgeS000G003082P04LogY ^ 2))))) + ((q11EdgeS000G003082P04LogUp - q11EdgeS000G003082P04LogDown) / q11EdgeS000G003082P04LogDown)) + ((q11EdgeS000G003082P04LogK : Rat) * L2.hi))) = N3.frac (1109720235273) 1099511627776 := root129_rup_cert (1109720235273 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G003082P04LogPositive.lo = N3.frac (1109720233787) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G003082P04LogPositive.hi = N3.frac (1109720235273) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1109720233787 : Int) * 1099511627776 = (1109720233787 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G003082P04LogY * q11EdgeS000G003082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G003082P04LogY) * q11EdgeS000G003082P04LogP6) / ((1 : Rat) - (q11EdgeS000G003082P04LogY ^ 2))))) + ((q11EdgeS000G003082P04LogK : Rat) * L2.lo))) = q11EdgeS000G003082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1109720235273 : Int) * 1099511627776 = (1109720235273 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G003082P04LogY * q11EdgeS000G003082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G003082P04LogY) * q11EdgeS000G003082P04LogP6) / ((1 : Rat) - (q11EdgeS000G003082P04LogY ^ 2))))) + ((q11EdgeS000G003082P04LogUp - q11EdgeS000G003082P04LogDown) / q11EdgeS000G003082P04LogDown)) + ((q11EdgeS000G003082P04LogK : Rat) * L2.hi))) = q11EdgeS000G003082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G003082P04LogValue : QI := ⟨((1109720233787 : Rat) / 1099511627776), ((1109720235273 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G003082P04LogValue_exact : logI q11EdgeS000G003082P04LogArgument = q11EdgeS000G003082P04LogValue := by
  refine q11LogI082_exact q11EdgeS000G003082P04LogArgument q11EdgeS000G003082P04LogK q11EdgeS000G003082P04LogPositive q11EdgeS000G003082P04LogValue q11EdgeS000G003082P04LogK_exact q11EdgeS000G003082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082P04LogArgument = N3.frac (68591931507831614336327669485767061675196441) (25000360321062689776075068417449436025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25000360321062689776075068417449436025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25000360321062689776075068417449436024999999 rfl
  have hInt7 : (0 : Int) * 25000360321062689776075068417449436025000000 < (68591931507831614336327669485767061675196441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68591931507831614336327669485767061675196440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G003082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G003082P04LogPositive.lo = N3.frac (1109720233787) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G003082P04LogPositive.hi = N3.frac (1109720235273) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G003082P04LogValue.lo = N3.frac (1109720233787) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G003082P04LogValue.hi = N3.frac (1109720235273) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1109720233787 : Int) * 1099511627776 = (1109720233787 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G003082P04LogPositive.lo = q11EdgeS000G003082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1109720235273 : Int) * 1099511627776 = (1109720235273 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G003082P04LogPositive.hi = q11EdgeS000G003082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G003082P04AtanMagnitude : Rat := ((8281967564014809931771 : Rat) / 30737215850000000000)
def q11EdgeS000G003082P04AtanReduced : Rat := ((30737215850000000000 : Rat) / 8281967564014809931771)
def q11EdgeS000G003082P04AtanRatio : Rat := ((30737215850000000000 : Rat) / 8281967564014809931771)
def q11EdgeS000G003082P04AtanDown : Rat := ((255041495 : Rat) / 68719476736)
def q11EdgeS000G003082P04AtanUp : Rat := ((4080663921 : Rat) / 1099511627776)
def q11EdgeS000G003082P04AtanIndex : Nat := 0
theorem q11EdgeS000G003082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G003082P04AtanArgument = q11EdgeS000G003082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS000G003082P04AtanArgument = N3.frac (8281967564014809931771) (30737215850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (30737215850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30737215849999999999 rfl
  have hInt5 : (0 : Int) * 30737215850000000000 ≤ (8281967564014809931771 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8281967564014809931771 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G003082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G003082P04AtanMagnitude = N3.frac (8281967564014809931771) (30737215850000000000) := rfl
  have hInt8 : (30737215850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (30737215850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8281967564014809931771 : Int) * 30737215850000000000 = (8281967564014809931771 : Int) * 30737215850000000000 := rfl
  have hBridge11 : q11EdgeS000G003082P04AtanArgument = q11EdgeS000G003082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G003082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS000G003082P04AtanMagnitude = q11EdgeS000G003082P04AtanReduced := by
  have hBridge1 : q11EdgeS000G003082P04AtanMagnitude = N3.frac (8281967564014809931771) (30737215850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (30737215850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30737215849999999999 rfl
  have hInt5 : (1 : Int) * 30737215850000000000 < (8281967564014809931771 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8251230348164809931770 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G003082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (30737215850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8281967564014809931771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8281967564014809931771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 30737215850000000000 * (8281967564014809931771 : Int) = (30737215850000000000 : Int) * 1 * (8281967564014809931771 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G003082P04AtanMagnitude) = N3.frac (30737215850000000000) (8281967564014809931771) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G003082P04AtanReduced = N3.frac (30737215850000000000) (8281967564014809931771) := rfl
  have hInt14 : (8281967564014809931771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8281967564014809931771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (30737215850000000000 : Int) * 8281967564014809931771 = (30737215850000000000 : Int) * 8281967564014809931771 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G003082P04AtanMagnitude) = q11EdgeS000G003082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G003082P04AtanIndex_exact : atIdx q11EdgeS000G003082P04AtanReduced = q11EdgeS000G003082P04AtanIndex := by
  have hBridge1 : q11EdgeS000G003082P04AtanReduced = N3.frac (30737215850000000000) (8281967564014809931771) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8281967564014809931771 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8281967564014809931770 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (30737215850000000000 : Int) * 8 < (1 : Int) * 8281967564014809931771 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8036069837214809931770 rfl
  have hBridge13 : q11EdgeS000G003082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G003082P04AtanIndex]
theorem q11EdgeS000G003082P04AtanRatio_exact : (q11EdgeS000G003082P04AtanReduced - (q11EdgeS000G003082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS000G003082P04AtanReduced * ((q11EdgeS000G003082P04AtanIndex : Rat) / 4)) = q11EdgeS000G003082P04AtanRatio := by
  have hBridge1 : q11EdgeS000G003082P04AtanReduced = N3.frac (30737215850000000000) (8281967564014809931771) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G003082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G003082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G003082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G003082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8281967564014809931771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8281967564014809931771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((30737215850000000000 : Int) * 1 - (0 : Int) * 8281967564014809931771) * (8281967564014809931771 : Int) = (30737215850000000000 : Int) * 8281967564014809931771 * 1 := rfl
  have hBridge16 : (q11EdgeS000G003082P04AtanReduced - ((q11EdgeS000G003082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (30737215850000000000) (8281967564014809931771) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8281967564014809931771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (30737215850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 8281967564014809931771 * 1 := rfl
  have hBridge22 : (q11EdgeS000G003082P04AtanReduced * ((q11EdgeS000G003082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G003082P04AtanReduced * ((q11EdgeS000G003082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8281967564014809931771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8281967564014809931771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (30737215850000000000 : Int) * 1 * (8281967564014809931771 : Int) = (30737215850000000000 : Int) * 8281967564014809931771 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G003082P04AtanReduced - ((q11EdgeS000G003082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G003082P04AtanReduced * ((q11EdgeS000G003082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (30737215850000000000) (8281967564014809931771) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G003082P04AtanRatio = N3.frac (30737215850000000000) (8281967564014809931771) := rfl
  have hInt35 : (8281967564014809931771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8281967564014809931771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (30737215850000000000 : Int) * 8281967564014809931771 = (30737215850000000000 : Int) * 8281967564014809931771 := rfl
  have hBridge38 : ((q11EdgeS000G003082P04AtanReduced - ((q11EdgeS000G003082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G003082P04AtanReduced * ((q11EdgeS000G003082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G003082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G003082P04AtanDown_exact : rdn q11EdgeS000G003082P04AtanRatio = q11EdgeS000G003082P04AtanDown := by
  have hBridge1 : q11EdgeS000G003082P04AtanRatio = N3.frac (30737215850000000000) (8281967564014809931771) := rfl
  have hInt2 : 0 < (8281967564014809931771 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (4080663920 : Int) * 8281967564014809931771 ≤ (30737215850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7450242215364418597680 rfl
  have hInt4 : (30737215850000000000 : Int) * 1099511627776 < ((4080663920 : Int)+1) * 8281967564014809931771 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 831725348650391334090 rfl
  have hBridge5 : (rdn q11EdgeS000G003082P04AtanRatio) = N3.frac (4080663920) 1099511627776 := root129_rdn_cert (4080663920 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G003082P04AtanDown = N3.frac (255041495) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4080663920 : Int) * 68719476736 = (255041495 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G003082P04AtanRatio) = q11EdgeS000G003082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G003082P04AtanUp_exact : rup q11EdgeS000G003082P04AtanRatio = q11EdgeS000G003082P04AtanUp := by
  have hBridge1 : q11EdgeS000G003082P04AtanRatio = N3.frac (30737215850000000000) (8281967564014809931771) := rfl
  have hInt2 : 0 < (8281967564014809931771 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((4080663921 : Int)-1) * 8281967564014809931771 < (30737215850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7450242215364418597679 rfl
  have hInt4 : (30737215850000000000 : Int) * 1099511627776 ≤ (4080663921 : Int) * 8281967564014809931771 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 831725348650391334091 rfl
  have hBridge5 : (rup q11EdgeS000G003082P04AtanRatio) = N3.frac (4080663921) 1099511627776 := root129_rup_cert (4080663921 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G003082P04AtanUp = N3.frac (4080663921) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4080663921 : Int) * 1099511627776 = (4080663921 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G003082P04AtanRatio) = q11EdgeS000G003082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G003082P04AtanH0 : Rat := ((1627532537312211008830319959508023865862749119518587481290557457904876786993820298323723598100204054158087976593 : Rat) / (693 * 2 ^ 360))
def q11EdgeS000G003082P04AtanH1 : Rat := ((114880718187740725314496405333902333209466958014342315837670377357585996437126914699907071 : Rat) / (693 * 2 ^ 288))
def q11EdgeS000G003082P04AtanH2 : Rat := ((72980700097925475799394003991972609349467342888252423034817185387573 : Rat) / (3465 * 2 ^ 216))
def q11EdgeS000G003082P04AtanH3 : Rat := ((2207750122690519537963223628854585860694665759 : Rat) / (693 * 2 ^ 144))
def q11EdgeS000G003082P04AtanH4 : Rat := ((51945445896088550835431 : Rat) / (99 * 2 ^ 72))
def q11EdgeS000G003082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G003082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G003082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G003082P04AtanP1 : Rat := ((65046164171835025 : Rat) / (1 * 2 ^ 72))
def q11EdgeS000G003082P04AtanP2 : Rat := ((4231003473469314463715475816750625 : Rat) / (1 * 2 ^ 144))
def q11EdgeS000G003082P04AtanP3 : Rat := ((275210546546889265213095376919805480710739065640625 : Rat) / (1 * 2 ^ 216))
def q11EdgeS000G003082P04AtanP4 : Rat := ((17901390392509403981038877394891356566808767597933723925333437890625 : Rat) / (1 * 2 ^ 288))
def q11EdgeS000G003082P04AtanP5 : Rat := ((1164416778375276928524520955220910964550211181754581817988093954770177245771494140625 : Rat) / (1 * 2 ^ 360))
def q11EdgeS000G003082P04AtanP6 : Rat := ((75740844930637502860757438469670302282940338879301988856349819987919105857803190677708652441650390625 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS000G003082P04AtanH6_exact : hsum (-q11EdgeS000G003082P04AtanDown ^ 2) 6 0 = q11EdgeS000G003082P04AtanH6 := by
  have hBridge1 : q11EdgeS000G003082P04AtanDown = N3.frac (255041495) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (255041495 : Int) * (255041495 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (65046164171835025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G003082P04AtanDown * q11EdgeS000G003082P04AtanDown) = N3.frac (65046164171835025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P04AtanDown ^ 2) = (q11EdgeS000G003082P04AtanDown * q11EdgeS000G003082P04AtanDown) := pow_two q11EdgeS000G003082P04AtanDown
  have hBridge8 : (q11EdgeS000G003082P04AtanDown ^ 2) = N3.frac (65046164171835025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082P04AtanDown ^ 2)) = N3.frac (-65046164171835025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (65046164171835025) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G003082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G003082P04AtanH5_exact : hsum (-q11EdgeS000G003082P04AtanDown ^ 2) 5 1 = q11EdgeS000G003082P04AtanH5 := by
  have hBridge1 : q11EdgeS000G003082P04AtanDown = N3.frac (255041495) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (255041495 : Int) * (255041495 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (65046164171835025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G003082P04AtanDown * q11EdgeS000G003082P04AtanDown) = N3.frac (65046164171835025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P04AtanDown ^ 2) = (q11EdgeS000G003082P04AtanDown * q11EdgeS000G003082P04AtanDown) := pow_two q11EdgeS000G003082P04AtanDown
  have hBridge8 : (q11EdgeS000G003082P04AtanDown ^ 2) = N3.frac (65046164171835025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082P04AtanDown ^ 2)) = N3.frac (-65046164171835025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (65046164171835025) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G003082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-65046164171835025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G003082P04AtanDown ^ 2)) * q11EdgeS000G003082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G003082P04AtanDown ^ 2)) * q11EdgeS000G003082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G003082P04AtanDown ^ 2)) * q11EdgeS000G003082P04AtanH6)) = q11EdgeS000G003082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G003082P04AtanDown ^ 2) 5 0 q11EdgeS000G003082P04AtanH6 q11EdgeS000G003082P04AtanH5 q11EdgeS000G003082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1edcf16f59b47b06 : q11EdgeS000G003082P04AtanH4 = N3.frac (51945445896088550835431) (((99 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS000G003082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P04AtanH4_exact : hsum (-q11EdgeS000G003082P04AtanDown ^ 2) 4 2 = q11EdgeS000G003082P04AtanH4 := by
  have hBridge1 : q11EdgeS000G003082P04AtanDown = N3.frac (255041495) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (255041495 : Int) * (255041495 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (65046164171835025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G003082P04AtanDown * q11EdgeS000G003082P04AtanDown) = N3.frac (65046164171835025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P04AtanDown ^ 2) = (q11EdgeS000G003082P04AtanDown * q11EdgeS000G003082P04AtanDown) := pow_two q11EdgeS000G003082P04AtanDown
  have hBridge8 : (q11EdgeS000G003082P04AtanDown ^ 2) = N3.frac (65046164171835025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082P04AtanDown ^ 2)) = N3.frac (-65046164171835025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (65046164171835025) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082P04AtanH4 = N3.frac (51945445896088550835431) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_1edcf16f59b47b06
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G003082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-65046164171835025 : Int) * (1 : Int) * (((11 * 2 ^ 72 : Nat) : Int) : Int) = (-65046164171835025 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G003082P04AtanDown ^ 2)) * q11EdgeS000G003082P04AtanH5) = N3.frac (-65046164171835025) (((11 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 72 : Nat) : Int) + (-65046164171835025 : Int) * 9) * (((99 * 2 ^ 72 : Nat) : Int) : Int) = (51945445896088550835431 : Int) * 9 * ((11 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G003082P04AtanDown ^ 2)) * q11EdgeS000G003082P04AtanH5)) = N3.frac (51945445896088550835431) (((99 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (51945445896088550835431 : Int) * ((99 * 2 ^ 72 : Nat) : Int) = (51945445896088550835431 : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G003082P04AtanDown ^ 2)) * q11EdgeS000G003082P04AtanH5)) = q11EdgeS000G003082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G003082P04AtanDown ^ 2) 4 1 q11EdgeS000G003082P04AtanH5 q11EdgeS000G003082P04AtanH4 q11EdgeS000G003082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d25531b0b4cb6399 : q11EdgeS000G003082P04AtanH3 = N3.frac (2207750122690519537963223628854585860694665759) (((693 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS000G003082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P04AtanH3_exact : hsum (-q11EdgeS000G003082P04AtanDown ^ 2) 3 3 = q11EdgeS000G003082P04AtanH3 := by
  have hBridge1 : q11EdgeS000G003082P04AtanDown = N3.frac (255041495) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (255041495 : Int) * (255041495 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (65046164171835025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G003082P04AtanDown * q11EdgeS000G003082P04AtanDown) = N3.frac (65046164171835025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P04AtanDown ^ 2) = (q11EdgeS000G003082P04AtanDown * q11EdgeS000G003082P04AtanDown) := pow_two q11EdgeS000G003082P04AtanDown
  have hBridge8 : (q11EdgeS000G003082P04AtanDown ^ 2) = N3.frac (65046164171835025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082P04AtanDown ^ 2)) = N3.frac (-65046164171835025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (65046164171835025) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082P04AtanH3 = N3.frac (2207750122690519537963223628854585860694665759) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_d25531b0b4cb6399
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G003082P04AtanH4 = N3.frac (51945445896088550835431) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_1edcf16f59b47b06
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-65046164171835025 : Int) * (51945445896088550835431 : Int) * (((99 * 2 ^ 144 : Nat) : Int) : Int) = (-3378852001736149830354305371704056770775 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G003082P04AtanDown ^ 2)) * q11EdgeS000G003082P04AtanH4) = N3.frac (-3378852001736149830354305371704056770775) (((99 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 144 : Nat) : Int) + (-3378852001736149830354305371704056770775 : Int) * 7) * (((693 * 2 ^ 144 : Nat) : Int) : Int) = (2207750122690519537963223628854585860694665759 : Int) * 7 * ((99 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G003082P04AtanDown ^ 2)) * q11EdgeS000G003082P04AtanH4)) = N3.frac (2207750122690519537963223628854585860694665759) (((693 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (2207750122690519537963223628854585860694665759 : Int) * ((693 * 2 ^ 144 : Nat) : Int) = (2207750122690519537963223628854585860694665759 : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G003082P04AtanDown ^ 2)) * q11EdgeS000G003082P04AtanH4)) = q11EdgeS000G003082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G003082P04AtanDown ^ 2) 3 2 q11EdgeS000G003082P04AtanH4 q11EdgeS000G003082P04AtanH3 q11EdgeS000G003082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_22db18a9cb303ca1 : q11EdgeS000G003082P04AtanH2 = N3.frac (72980700097925475799394003991972609349467342888252423034817185387573) (((3465 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS000G003082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P04AtanH2_exact : hsum (-q11EdgeS000G003082P04AtanDown ^ 2) 2 4 = q11EdgeS000G003082P04AtanH2 := by
  have hBridge1 : q11EdgeS000G003082P04AtanDown = N3.frac (255041495) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (255041495 : Int) * (255041495 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (65046164171835025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G003082P04AtanDown * q11EdgeS000G003082P04AtanDown) = N3.frac (65046164171835025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P04AtanDown ^ 2) = (q11EdgeS000G003082P04AtanDown * q11EdgeS000G003082P04AtanDown) := pow_two q11EdgeS000G003082P04AtanDown
  have hBridge8 : (q11EdgeS000G003082P04AtanDown ^ 2) = N3.frac (65046164171835025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082P04AtanDown ^ 2)) = N3.frac (-65046164171835025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (65046164171835025) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082P04AtanH2 = N3.frac (72980700097925475799394003991972609349467342888252423034817185387573) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_22db18a9cb303ca1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G003082P04AtanH3 = N3.frac (2207750122690519537963223628854585860694665759) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_d25531b0b4cb6399
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-65046164171835025 : Int) * (2207750122690519537963223628854585860694665759 : Int) * (((693 * 2 ^ 216 : Nat) : Int) : Int) = (-143605676930916452637838562200049505391644865622212884064408975 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G003082P04AtanDown ^ 2)) * q11EdgeS000G003082P04AtanH3) = N3.frac (-143605676930916452637838562200049505391644865622212884064408975) (((693 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 216 : Nat) : Int) + (-143605676930916452637838562200049505391644865622212884064408975 : Int) * 5) * (((3465 * 2 ^ 216 : Nat) : Int) : Int) = (72980700097925475799394003991972609349467342888252423034817185387573 : Int) * 5 * ((693 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G003082P04AtanDown ^ 2)) * q11EdgeS000G003082P04AtanH3)) = N3.frac (72980700097925475799394003991972609349467342888252423034817185387573) (((3465 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (72980700097925475799394003991972609349467342888252423034817185387573 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) = (72980700097925475799394003991972609349467342888252423034817185387573 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G003082P04AtanDown ^ 2)) * q11EdgeS000G003082P04AtanH3)) = q11EdgeS000G003082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G003082P04AtanDown ^ 2) 2 3 q11EdgeS000G003082P04AtanH3 q11EdgeS000G003082P04AtanH2 q11EdgeS000G003082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9f4d0e13f7d1ce63 : q11EdgeS000G003082P04AtanH1 = N3.frac (114880718187740725314496405333902333209466958014342315837670377357585996437126914699907071) (((693 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS000G003082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P04AtanH1_exact : hsum (-q11EdgeS000G003082P04AtanDown ^ 2) 1 5 = q11EdgeS000G003082P04AtanH1 := by
  have hBridge1 : q11EdgeS000G003082P04AtanDown = N3.frac (255041495) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (255041495 : Int) * (255041495 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (65046164171835025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G003082P04AtanDown * q11EdgeS000G003082P04AtanDown) = N3.frac (65046164171835025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P04AtanDown ^ 2) = (q11EdgeS000G003082P04AtanDown * q11EdgeS000G003082P04AtanDown) := pow_two q11EdgeS000G003082P04AtanDown
  have hBridge8 : (q11EdgeS000G003082P04AtanDown ^ 2) = N3.frac (65046164171835025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082P04AtanDown ^ 2)) = N3.frac (-65046164171835025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (65046164171835025) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082P04AtanH1 = N3.frac (114880718187740725314496405333902333209466958014342315837670377357585996437126914699907071) (((693 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_9f4d0e13f7d1ce63
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G003082P04AtanH2 = N3.frac (72980700097925475799394003991972609349467342888252423034817185387573) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_22db18a9cb303ca1
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-65046164171835025 : Int) * (72980700097925475799394003991972609349467342888252423034817185387573 : Int) * (((693 * 2 ^ 288 : Nat) : Int) : Int) = (-949422919989023396893988013280853738412819845006891076801304733847372768295048228865 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G003082P04AtanDown ^ 2)) * q11EdgeS000G003082P04AtanH2) = N3.frac (-949422919989023396893988013280853738412819845006891076801304733847372768295048228865) (((693 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 288 : Nat) : Int) + (-949422919989023396893988013280853738412819845006891076801304733847372768295048228865 : Int) * 3) * (((693 * 2 ^ 288 : Nat) : Int) : Int) = (114880718187740725314496405333902333209466958014342315837670377357585996437126914699907071 : Int) * 3 * ((693 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G003082P04AtanDown ^ 2)) * q11EdgeS000G003082P04AtanH2)) = N3.frac (114880718187740725314496405333902333209466958014342315837670377357585996437126914699907071) (((693 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (114880718187740725314496405333902333209466958014342315837670377357585996437126914699907071 : Int) * ((693 * 2 ^ 288 : Nat) : Int) = (114880718187740725314496405333902333209466958014342315837670377357585996437126914699907071 : Int) * ((693 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G003082P04AtanDown ^ 2)) * q11EdgeS000G003082P04AtanH2)) = q11EdgeS000G003082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G003082P04AtanDown ^ 2) 1 4 q11EdgeS000G003082P04AtanH2 q11EdgeS000G003082P04AtanH1 q11EdgeS000G003082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6b4b21a6046e02ff : q11EdgeS000G003082P04AtanH0 = N3.frac (1627532537312211008830319959508023865862749119518587481290557457904876786993820298323723598100204054158087976593) (((693 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS000G003082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P04AtanH0_exact : hsum (-q11EdgeS000G003082P04AtanDown ^ 2) 0 6 = q11EdgeS000G003082P04AtanH0 := by
  have hBridge1 : q11EdgeS000G003082P04AtanDown = N3.frac (255041495) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (255041495 : Int) * (255041495 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (65046164171835025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G003082P04AtanDown * q11EdgeS000G003082P04AtanDown) = N3.frac (65046164171835025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P04AtanDown ^ 2) = (q11EdgeS000G003082P04AtanDown * q11EdgeS000G003082P04AtanDown) := pow_two q11EdgeS000G003082P04AtanDown
  have hBridge8 : (q11EdgeS000G003082P04AtanDown ^ 2) = N3.frac (65046164171835025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082P04AtanDown ^ 2)) = N3.frac (-65046164171835025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (65046164171835025) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082P04AtanH0 = N3.frac (1627532537312211008830319959508023865862749119518587481290557457904876786993820298323723598100204054158087976593) (((693 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_6b4b21a6046e02ff
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G003082P04AtanH1 = N3.frac (114880718187740725314496405333902333209466958014342315837670377357585996437126914699907071) (((693 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_9f4d0e13f7d1ce63
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-65046164171835025 : Int) * (114880718187740725314496405333902333209466958014342315837670377357585996437126914699907071 : Int) * (((693 * 2 ^ 360 : Nat) : Int) : Int) = (-7472550055418097090094066986694108598886874878189109595185366944067410603352996619807780440657043042961775 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((693 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G003082P04AtanDown ^ 2)) * q11EdgeS000G003082P04AtanH1) = N3.frac (-7472550055418097090094066986694108598886874878189109595185366944067410603352996619807780440657043042961775) (((693 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 360 : Nat) : Int) + (-7472550055418097090094066986694108598886874878189109595185366944067410603352996619807780440657043042961775 : Int) * 1) * (((693 * 2 ^ 360 : Nat) : Int) : Int) = (1627532537312211008830319959508023865862749119518587481290557457904876786993820298323723598100204054158087976593 : Int) * 1 * ((693 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G003082P04AtanDown ^ 2)) * q11EdgeS000G003082P04AtanH1)) = N3.frac (1627532537312211008830319959508023865862749119518587481290557457904876786993820298323723598100204054158087976593) (((693 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1627532537312211008830319959508023865862749119518587481290557457904876786993820298323723598100204054158087976593 : Int) * ((693 * 2 ^ 360 : Nat) : Int) = (1627532537312211008830319959508023865862749119518587481290557457904876786993820298323723598100204054158087976593 : Int) * ((693 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G003082P04AtanDown ^ 2)) * q11EdgeS000G003082P04AtanH1)) = q11EdgeS000G003082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G003082P04AtanDown ^ 2) 0 5 q11EdgeS000G003082P04AtanH1 q11EdgeS000G003082P04AtanH0 q11EdgeS000G003082P04AtanH1_exact hBridge33
theorem q11EdgeS000G003082P04AtanP0_exact : (q11EdgeS000G003082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G003082P04AtanP0 := by
  have hBridge1 : q11EdgeS000G003082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G003082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8269a15f05a771ef : q11EdgeS000G003082P04AtanP1 = N3.frac (65046164171835025) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS000G003082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P04AtanP1_exact : (q11EdgeS000G003082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G003082P04AtanP1 := by
  have hBridge1 : q11EdgeS000G003082P04AtanP1 = N3.frac (65046164171835025) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_8269a15f05a771ef
  have hBridge2 : q11EdgeS000G003082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G003082P04AtanDown = N3.frac (255041495) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (255041495 : Int) * (255041495 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (65046164171835025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G003082P04AtanDown * q11EdgeS000G003082P04AtanDown) = N3.frac (65046164171835025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P04AtanDown ^ 2) = (q11EdgeS000G003082P04AtanDown * q11EdgeS000G003082P04AtanDown) := pow_two q11EdgeS000G003082P04AtanDown
  have hBridge10 : (q11EdgeS000G003082P04AtanDown ^ 2) = N3.frac (65046164171835025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (65046164171835025 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (65046164171835025 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082P04AtanP0 * (q11EdgeS000G003082P04AtanDown ^ 2)) = N3.frac (65046164171835025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (65046164171835025 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (65046164171835025 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G003082P04AtanP0 * (q11EdgeS000G003082P04AtanDown ^ 2)) = q11EdgeS000G003082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P04AtanDown ^ 2) 0 q11EdgeS000G003082P04AtanP0 q11EdgeS000G003082P04AtanP1 q11EdgeS000G003082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6225d5faa9ddeba7 : q11EdgeS000G003082P04AtanP2 = N3.frac (4231003473469314463715475816750625) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS000G003082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P04AtanP2_exact : (q11EdgeS000G003082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G003082P04AtanP2 := by
  have hBridge1 : q11EdgeS000G003082P04AtanP2 = N3.frac (4231003473469314463715475816750625) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_6225d5faa9ddeba7
  have hBridge2 : q11EdgeS000G003082P04AtanP1 = N3.frac (65046164171835025) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_8269a15f05a771ef
  have hBridge3 : q11EdgeS000G003082P04AtanDown = N3.frac (255041495) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (255041495 : Int) * (255041495 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (65046164171835025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G003082P04AtanDown * q11EdgeS000G003082P04AtanDown) = N3.frac (65046164171835025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P04AtanDown ^ 2) = (q11EdgeS000G003082P04AtanDown * q11EdgeS000G003082P04AtanDown) := pow_two q11EdgeS000G003082P04AtanDown
  have hBridge10 : (q11EdgeS000G003082P04AtanDown ^ 2) = N3.frac (65046164171835025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (65046164171835025 : Int) * (65046164171835025 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (4231003473469314463715475816750625 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082P04AtanP1 * (q11EdgeS000G003082P04AtanDown ^ 2)) = N3.frac (4231003473469314463715475816750625) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4231003473469314463715475816750625 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (4231003473469314463715475816750625 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G003082P04AtanP1 * (q11EdgeS000G003082P04AtanDown ^ 2)) = q11EdgeS000G003082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P04AtanDown ^ 2) 1 q11EdgeS000G003082P04AtanP1 q11EdgeS000G003082P04AtanP2 q11EdgeS000G003082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1637a9c8bdd583b4 : q11EdgeS000G003082P04AtanP3 = N3.frac (275210546546889265213095376919805480710739065640625) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS000G003082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P04AtanP3_exact : (q11EdgeS000G003082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G003082P04AtanP3 := by
  have hBridge1 : q11EdgeS000G003082P04AtanP3 = N3.frac (275210546546889265213095376919805480710739065640625) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_1637a9c8bdd583b4
  have hBridge2 : q11EdgeS000G003082P04AtanP2 = N3.frac (4231003473469314463715475816750625) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_6225d5faa9ddeba7
  have hBridge3 : q11EdgeS000G003082P04AtanDown = N3.frac (255041495) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (255041495 : Int) * (255041495 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (65046164171835025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G003082P04AtanDown * q11EdgeS000G003082P04AtanDown) = N3.frac (65046164171835025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P04AtanDown ^ 2) = (q11EdgeS000G003082P04AtanDown * q11EdgeS000G003082P04AtanDown) := pow_two q11EdgeS000G003082P04AtanDown
  have hBridge10 : (q11EdgeS000G003082P04AtanDown ^ 2) = N3.frac (65046164171835025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4231003473469314463715475816750625 : Int) * (65046164171835025 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (275210546546889265213095376919805480710739065640625 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082P04AtanP2 * (q11EdgeS000G003082P04AtanDown ^ 2)) = N3.frac (275210546546889265213095376919805480710739065640625) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (275210546546889265213095376919805480710739065640625 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (275210546546889265213095376919805480710739065640625 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G003082P04AtanP2 * (q11EdgeS000G003082P04AtanDown ^ 2)) = q11EdgeS000G003082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P04AtanDown ^ 2) 2 q11EdgeS000G003082P04AtanP2 q11EdgeS000G003082P04AtanP3 q11EdgeS000G003082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7011984738243737 : q11EdgeS000G003082P04AtanP4 = N3.frac (17901390392509403981038877394891356566808767597933723925333437890625) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS000G003082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P04AtanP4_exact : (q11EdgeS000G003082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G003082P04AtanP4 := by
  have hBridge1 : q11EdgeS000G003082P04AtanP4 = N3.frac (17901390392509403981038877394891356566808767597933723925333437890625) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_7011984738243737
  have hBridge2 : q11EdgeS000G003082P04AtanP3 = N3.frac (275210546546889265213095376919805480710739065640625) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_1637a9c8bdd583b4
  have hBridge3 : q11EdgeS000G003082P04AtanDown = N3.frac (255041495) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (255041495 : Int) * (255041495 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (65046164171835025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G003082P04AtanDown * q11EdgeS000G003082P04AtanDown) = N3.frac (65046164171835025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P04AtanDown ^ 2) = (q11EdgeS000G003082P04AtanDown * q11EdgeS000G003082P04AtanDown) := pow_two q11EdgeS000G003082P04AtanDown
  have hBridge10 : (q11EdgeS000G003082P04AtanDown ^ 2) = N3.frac (65046164171835025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (275210546546889265213095376919805480710739065640625 : Int) * (65046164171835025 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (17901390392509403981038877394891356566808767597933723925333437890625 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082P04AtanP3 * (q11EdgeS000G003082P04AtanDown ^ 2)) = N3.frac (17901390392509403981038877394891356566808767597933723925333437890625) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17901390392509403981038877394891356566808767597933723925333437890625 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (17901390392509403981038877394891356566808767597933723925333437890625 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G003082P04AtanP3 * (q11EdgeS000G003082P04AtanDown ^ 2)) = q11EdgeS000G003082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P04AtanDown ^ 2) 3 q11EdgeS000G003082P04AtanP3 q11EdgeS000G003082P04AtanP4 q11EdgeS000G003082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2fd0eee0c747817f : q11EdgeS000G003082P04AtanP5 = N3.frac (1164416778375276928524520955220910964550211181754581817988093954770177245771494140625) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS000G003082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P04AtanP5_exact : (q11EdgeS000G003082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G003082P04AtanP5 := by
  have hBridge1 : q11EdgeS000G003082P04AtanP5 = N3.frac (1164416778375276928524520955220910964550211181754581817988093954770177245771494140625) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_2fd0eee0c747817f
  have hBridge2 : q11EdgeS000G003082P04AtanP4 = N3.frac (17901390392509403981038877394891356566808767597933723925333437890625) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_7011984738243737
  have hBridge3 : q11EdgeS000G003082P04AtanDown = N3.frac (255041495) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (255041495 : Int) * (255041495 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (65046164171835025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G003082P04AtanDown * q11EdgeS000G003082P04AtanDown) = N3.frac (65046164171835025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P04AtanDown ^ 2) = (q11EdgeS000G003082P04AtanDown * q11EdgeS000G003082P04AtanDown) := pow_two q11EdgeS000G003082P04AtanDown
  have hBridge10 : (q11EdgeS000G003082P04AtanDown ^ 2) = N3.frac (65046164171835025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17901390392509403981038877394891356566808767597933723925333437890625 : Int) * (65046164171835025 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (1164416778375276928524520955220910964550211181754581817988093954770177245771494140625 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082P04AtanP4 * (q11EdgeS000G003082P04AtanDown ^ 2)) = N3.frac (1164416778375276928524520955220910964550211181754581817988093954770177245771494140625) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1164416778375276928524520955220910964550211181754581817988093954770177245771494140625 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (1164416778375276928524520955220910964550211181754581817988093954770177245771494140625 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G003082P04AtanP4 * (q11EdgeS000G003082P04AtanDown ^ 2)) = q11EdgeS000G003082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P04AtanDown ^ 2) 4 q11EdgeS000G003082P04AtanP4 q11EdgeS000G003082P04AtanP5 q11EdgeS000G003082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b1de5c2c927ec0df : q11EdgeS000G003082P04AtanP6 = N3.frac (75740844930637502860757438469670302282940338879301988856349819987919105857803190677708652441650390625) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS000G003082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P04AtanP6_exact : (q11EdgeS000G003082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G003082P04AtanP6 := by
  have hBridge1 : q11EdgeS000G003082P04AtanP6 = N3.frac (75740844930637502860757438469670302282940338879301988856349819987919105857803190677708652441650390625) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_b1de5c2c927ec0df
  have hBridge2 : q11EdgeS000G003082P04AtanP5 = N3.frac (1164416778375276928524520955220910964550211181754581817988093954770177245771494140625) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_2fd0eee0c747817f
  have hBridge3 : q11EdgeS000G003082P04AtanDown = N3.frac (255041495) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (255041495 : Int) * (255041495 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (65046164171835025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G003082P04AtanDown * q11EdgeS000G003082P04AtanDown) = N3.frac (65046164171835025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P04AtanDown ^ 2) = (q11EdgeS000G003082P04AtanDown * q11EdgeS000G003082P04AtanDown) := pow_two q11EdgeS000G003082P04AtanDown
  have hBridge10 : (q11EdgeS000G003082P04AtanDown ^ 2) = N3.frac (65046164171835025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1164416778375276928524520955220910964550211181754581817988093954770177245771494140625 : Int) * (65046164171835025 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (75740844930637502860757438469670302282940338879301988856349819987919105857803190677708652441650390625 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082P04AtanP5 * (q11EdgeS000G003082P04AtanDown ^ 2)) = N3.frac (75740844930637502860757438469670302282940338879301988856349819987919105857803190677708652441650390625) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (75740844930637502860757438469670302282940338879301988856349819987919105857803190677708652441650390625 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (75740844930637502860757438469670302282940338879301988856349819987919105857803190677708652441650390625 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G003082P04AtanP5 * (q11EdgeS000G003082P04AtanDown ^ 2)) = q11EdgeS000G003082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P04AtanDown ^ 2) 5 q11EdgeS000G003082P04AtanP5 q11EdgeS000G003082P04AtanP6 q11EdgeS000G003082P04AtanP5_exact hBridge19
def q11EdgeS000G003082P04AtanSeries : QI := ⟨((25482589911979830900623456825089693383615656461966576111006606314048476794112443760943434025111201386838700450943446859951772685687062416931805 : Rat) / (9009 * 2 ^ 468)), ((25482589918224576219207062092601950172688527455636578168582179058783350851146411753507688297092105625172842628781667263599505207765644366234659 : Rat) / (9009 * 2 ^ 468))⟩
def q11EdgeS000G003082P04AtanShifted : QI := ⟨((25482589911979830900623456825089693383615656461966576111006606314048476794112443760943434025111201386838700450943446859951772685687062416931805 : Rat) / (9009 * 2 ^ 468)), ((25482589918224576219207062092601950172688527455636578168582179058783350851146411753507688297092105625172842628781667263599505207765644366234659 : Rat) / (9009 * 2 ^ 468))⟩
def q11EdgeS000G003082P04AtanPositive : QI := ⟨((1026141373352658980671070123524631472518494553770540454388896658857163041276604158516597617120762512885911080985528937228300366708795922377569787828710930461517 : Rat) / (859165191650390625 * 2 ^ 468)), ((1026141373353254525996627303521019367572460210947132504152208177895532400483665786818781272571655383342788614210241071255554098713063962163655971429967240023219 : Rat) / (859165191650390625 * 2 ^ 468))⟩
def q11EdgeS000G003082P04AtanValue : QI := ⟨((1723028180993 : Rat) / 1099511627776), ((1723028180995 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_66d2d01f3f50d8e3 : q11EdgeS000G003082P04AtanSeries.lo = N3.frac (25482589911979830900623456825089693383615656461966576111006606314048476794112443760943434025111201386838700450943446859951772685687062416931805) (((9009 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G003082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_be65a5bd91baf74c : q11EdgeS000G003082P04AtanSeries.hi = N3.frac (25482589918224576219207062092601950172688527455636578168582179058783350851146411753507688297092105625172842628781667263599505207765644366234659) (((9009 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G003082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P04AtanSeries_exact : atser q11EdgeS000G003082P04AtanRatio = q11EdgeS000G003082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G003082P04AtanRatio q11EdgeS000G003082P04AtanDown q11EdgeS000G003082P04AtanUp q11EdgeS000G003082P04AtanH0 q11EdgeS000G003082P04AtanP6 q11EdgeS000G003082P04AtanSeries
    q11EdgeS000G003082P04AtanDown_exact q11EdgeS000G003082P04AtanUp_exact q11EdgeS000G003082P04AtanH0_exact q11EdgeS000G003082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082P04AtanDown = N3.frac (255041495) (68719476736) := rfl
  have hBridge5 : q11EdgeS000G003082P04AtanUp = N3.frac (4080663921) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G003082P04AtanH0 = N3.frac (1627532537312211008830319959508023865862749119518587481290557457904876786993820298323723598100204054158087976593) (((693 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_6b4b21a6046e02ff
  have hBridge7 : q11EdgeS000G003082P04AtanP6 = N3.frac (75740844930637502860757438469670302282940338879301988856349819987919105857803190677708652441650390625) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_b1de5c2c927ec0df
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt10 : (0 : Int) * 68719476736 ≤ (255041495 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 255041495 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G003082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (255041495 : Int) * (1627532537312211008830319959508023865862749119518587481290557457904876786993820298323723598100204054158087976593 : Int) * (((693 * 2 ^ 396 : Nat) : Int) : Int) = (415088331477249577447543003801265871245315000251954231516628303447459343545700484645828460426255201777539723891803726535 : Int) * 68719476736 * ((693 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G003082P04AtanDown * q11EdgeS000G003082P04AtanH0) = N3.frac (415088331477249577447543003801265871245315000251954231516628303447459343545700484645828460426255201777539723891803726535) (((693 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (255041495 : Int) * (75740844930637502860757438469670302282940338879301988856349819987919105857803190677708652441650390625 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (19317058323672960032674353939675226051343017023583803794396798332699770697037383166212877893153915892333984375 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G003082P04AtanDown * q11EdgeS000G003082P04AtanP6) = N3.frac (19317058323672960032674353939675226051343017023583803794396798332699770697037383166212877893153915892333984375) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (19317058323672960032674353939675226051343017023583803794396798332699770697037383166212877893153915892333984375 : Int) * 1 * (((13 * 2 ^ 468 : Nat) : Int) : Int) = (19317058323672960032674353939675226051343017023583803794396798332699770697037383166212877893153915892333984375 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G003082P04AtanDown * q11EdgeS000G003082P04AtanP6) / (13 : Rat)) = N3.frac (19317058323672960032674353939675226051343017023583803794396798332699770697037383166212877893153915892333984375) (((13 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((415088331477249577447543003801265871245315000251954231516628303447459343545700484645828460426255201777539723891803726535 : Int) * ((13 * 2 ^ 468 : Nat) : Int) - (19317058323672960032674353939675226051343017023583803794396798332699770697037383166212877893153915892333984375 : Int) * ((693 * 2 ^ 396 : Nat) : Int)) * (((9009 * 2 ^ 468 : Nat) : Int) : Int) = (25482589911979830900623456825089693383615656461966576111006606314048476794112443760943434025111201386838700450943446859951772685687062416931805 : Int) * ((693 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G003082P04AtanDown * q11EdgeS000G003082P04AtanH0) - ((q11EdgeS000G003082P04AtanDown * q11EdgeS000G003082P04AtanP6) / (13 : Rat))) = N3.frac (25482589911979830900623456825089693383615656461966576111006606314048476794112443760943434025111201386838700450943446859951772685687062416931805) (((9009 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((415088331477249577447543003801265871245315000251954231516628303447459343545700484645828460426255201777539723891803726535 : Int) * ((13 * 2 ^ 468 : Nat) : Int) + (19317058323672960032674353939675226051343017023583803794396798332699770697037383166212877893153915892333984375 : Int) * ((693 * 2 ^ 396 : Nat) : Int)) * (((9009 * 2 ^ 468 : Nat) : Int) : Int) = (25482589911979830900623456825116466826452267184571862765566996177355638215707130913002467987600323269024794264011817908711684013113837319275555 : Int) * ((693 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G003082P04AtanDown * q11EdgeS000G003082P04AtanH0) + ((q11EdgeS000G003082P04AtanDown * q11EdgeS000G003082P04AtanP6) / (13 : Rat))) = N3.frac (25482589911979830900623456825116466826452267184571862765566996177355638215707130913002467987600323269024794264011817908711684013113837319275555) (((9009 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((4080663921 : Int) * 68719476736 - (255041495 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge43 : (q11EdgeS000G003082P04AtanUp - q11EdgeS000G003082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((25482589911979830900623456825116466826452267184571862765566996177355638215707130913002467987600323269024794264011817908711684013113837319275555 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 468 : Nat) : Int)) * (((9009 * 2 ^ 468 : Nat) : Int) : Int) = (25482589918224576219207062092601950172688527455636578168582179058783350851146411753507688297092105625172842628781667263599505207765644366234659 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G003082P04AtanDown * q11EdgeS000G003082P04AtanH0) + ((q11EdgeS000G003082P04AtanDown * q11EdgeS000G003082P04AtanP6) / (13 : Rat))) + (q11EdgeS000G003082P04AtanUp - q11EdgeS000G003082P04AtanDown)) = N3.frac (25482589918224576219207062092601950172688527455636578168582179058783350851146411753507688297092105625172842628781667263599505207765644366234659) (((9009 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G003082P04AtanSeries.lo = N3.frac (25482589911979830900623456825089693383615656461966576111006606314048476794112443760943434025111201386838700450943446859951772685687062416931805) (((9009 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_66d2d01f3f50d8e3
  have hBridge52 : q11EdgeS000G003082P04AtanSeries.hi = N3.frac (25482589918224576219207062092601950172688527455636578168582179058783350851146411753507688297092105625172842628781667263599505207765644366234659) (((9009 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_be65a5bd91baf74c
  have hInt53 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (25482589911979830900623456825089693383615656461966576111006606314048476794112443760943434025111201386838700450943446859951772685687062416931805 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) = (25482589911979830900623456825089693383615656461966576111006606314048476794112443760943434025111201386838700450943446859951772685687062416931805 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G003082P04AtanDown * q11EdgeS000G003082P04AtanH0) - ((q11EdgeS000G003082P04AtanDown * q11EdgeS000G003082P04AtanP6) / (13 : Rat))) = q11EdgeS000G003082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (25482589918224576219207062092601950172688527455636578168582179058783350851146411753507688297092105625172842628781667263599505207765644366234659 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) = (25482589918224576219207062092601950172688527455636578168582179058783350851146411753507688297092105625172842628781667263599505207765644366234659 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G003082P04AtanDown * q11EdgeS000G003082P04AtanH0) + ((q11EdgeS000G003082P04AtanDown * q11EdgeS000G003082P04AtanP6) / (13 : Rat))) + (q11EdgeS000G003082P04AtanUp - q11EdgeS000G003082P04AtanDown)) = q11EdgeS000G003082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_55e352a28145ab79 : q11EdgeS000G003082P04AtanShifted.lo = N3.frac (25482589911979830900623456825089693383615656461966576111006606314048476794112443760943434025111201386838700450943446859951772685687062416931805) (((9009 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G003082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e7f7de4e118720fb : q11EdgeS000G003082P04AtanShifted.hi = N3.frac (25482589918224576219207062092601950172688527455636578168582179058783350851146411753507688297092105625172842628781667263599505207765644366234659) (((9009 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G003082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P04AtanShifted_exact : atanS q11EdgeS000G003082P04AtanReduced = q11EdgeS000G003082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G003082P04AtanReduced q11EdgeS000G003082P04AtanRatio q11EdgeS000G003082P04AtanIndex q11EdgeS000G003082P04AtanSeries q11EdgeS000G003082P04AtanShifted
    q11EdgeS000G003082P04AtanIndex_exact q11EdgeS000G003082P04AtanRatio_exact q11EdgeS000G003082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082P04AtanSeries.lo = N3.frac (25482589911979830900623456825089693383615656461966576111006606314048476794112443760943434025111201386838700450943446859951772685687062416931805) (((9009 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_66d2d01f3f50d8e3
  have hBridge5 : q11EdgeS000G003082P04AtanSeries.hi = N3.frac (25482589918224576219207062092601950172688527455636578168582179058783350851146411753507688297092105625172842628781667263599505207765644366234659) (((9009 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_be65a5bd91baf74c
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) + (25482589911979830900623456825089693383615656461966576111006606314048476794112443760943434025111201386838700450943446859951772685687062416931805 : Int) * 1) * (((9009 * 2 ^ 468 : Nat) : Int) : Int) = (25482589911979830900623456825089693383615656461966576111006606314048476794112443760943434025111201386838700450943446859951772685687062416931805 : Int) * 1 * ((9009 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G003082P04AtanSeries.lo) = N3.frac (25482589911979830900623456825089693383615656461966576111006606314048476794112443760943434025111201386838700450943446859951772685687062416931805) (((9009 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) + (25482589918224576219207062092601950172688527455636578168582179058783350851146411753507688297092105625172842628781667263599505207765644366234659 : Int) * 1) * (((9009 * 2 ^ 468 : Nat) : Int) : Int) = (25482589918224576219207062092601950172688527455636578168582179058783350851146411753507688297092105625172842628781667263599505207765644366234659 : Int) * 1 * ((9009 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G003082P04AtanSeries.hi) = N3.frac (25482589918224576219207062092601950172688527455636578168582179058783350851146411753507688297092105625172842628781667263599505207765644366234659) (((9009 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G003082P04AtanShifted.lo = N3.frac (25482589911979830900623456825089693383615656461966576111006606314048476794112443760943434025111201386838700450943446859951772685687062416931805) (((9009 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_55e352a28145ab79
  have hBridge17 : q11EdgeS000G003082P04AtanShifted.hi = N3.frac (25482589918224576219207062092601950172688527455636578168582179058783350851146411753507688297092105625172842628781667263599505207765644366234659) (((9009 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e7f7de4e118720fb
  have hInt18 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (25482589911979830900623456825089693383615656461966576111006606314048476794112443760943434025111201386838700450943446859951772685687062416931805 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) = (25482589911979830900623456825089693383615656461966576111006606314048476794112443760943434025111201386838700450943446859951772685687062416931805 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G003082P04AtanSeries.lo) = q11EdgeS000G003082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (25482589918224576219207062092601950172688527455636578168582179058783350851146411753507688297092105625172842628781667263599505207765644366234659 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) = (25482589918224576219207062092601950172688527455636578168582179058783350851146411753507688297092105625172842628781667263599505207765644366234659 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G003082P04AtanSeries.hi) = q11EdgeS000G003082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G003082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_b3cd2abf9cf9a056 : q11EdgeS000G003082P04AtanPositive.lo = N3.frac (1026141373352658980671070123524631472518494553770540454388896658857163041276604158516597617120762512885911080985528937228300366708795922377569787828710930461517) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G003082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_728121fcb4b5a86a : q11EdgeS000G003082P04AtanPositive.hi = N3.frac (1026141373353254525996627303521019367572460210947132504152208177895532400483665786818781272571655383342788614210241071255554098713063962163655971429967240023219) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G003082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P04AtanPositive_exact : atanP q11EdgeS000G003082P04AtanMagnitude = q11EdgeS000G003082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G003082P04AtanMagnitude q11EdgeS000G003082P04AtanReduced q11EdgeS000G003082P04AtanShifted q11EdgeS000G003082P04AtanPositive
    q11EdgeS000G003082P04AtanReduced_exact q11EdgeS000G003082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082P04AtanMagnitude = N3.frac (8281967564014809931771) (30737215850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (30737215850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30737215849999999999 rfl
  have hInt7 : (1 : Int) * 30737215850000000000 < (8281967564014809931771 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8251230348164809931770 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G003082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G003082P04AtanShifted.lo = N3.frac (25482589911979830900623456825089693383615656461966576111006606314048476794112443760943434025111201386838700450943446859951772685687062416931805) (((9009 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_55e352a28145ab79
  have hBridge24 : q11EdgeS000G003082P04AtanShifted.hi = N3.frac (25482589918224576219207062092601950172688527455636578168582179058783350851146411753507688297092105625172842628781667263599505207765644366234659) (((9009 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e7f7de4e118720fb
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) - (25482589918224576219207062092601950172688527455636578168582179058783350851146411753507688297092105625172842628781667263599505207765644366234659 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) = (1026141373352658980671070123524631472518494553770540454388896658857163041276604158516597617120762512885911080985528937228300366708795922377569787828710930461517 : Int) * 100000000000000000000 * ((9009 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G003082P04AtanShifted.hi) = N3.frac (1026141373352658980671070123524631472518494553770540454388896658857163041276604158516597617120762512885911080985528937228300366708795922377569787828710930461517) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) - (25482589911979830900623456825089693383615656461966576111006606314048476794112443760943434025111201386838700450943446859951772685687062416931805 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) = (1026141373353254525996627303521019367572460210947132504152208177895532400483665786818781272571655383342788614210241071255554098713063962163655971429967240023219 : Int) * 200000000000000000000 * ((9009 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G003082P04AtanShifted.lo) = N3.frac (1026141373353254525996627303521019367572460210947132504152208177895532400483665786818781272571655383342788614210241071255554098713063962163655971429967240023219) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G003082P04AtanPositive.lo = N3.frac (1026141373352658980671070123524631472518494553770540454388896658857163041276604158516597617120762512885911080985528937228300366708795922377569787828710930461517) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b3cd2abf9cf9a056
  have hBridge46 : q11EdgeS000G003082P04AtanPositive.hi = N3.frac (1026141373353254525996627303521019367572460210947132504152208177895532400483665786818781272571655383342788614210241071255554098713063962163655971429967240023219) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_728121fcb4b5a86a
  have hInt47 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (1026141373352658980671070123524631472518494553770540454388896658857163041276604158516597617120762512885911080985528937228300366708795922377569787828710930461517 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) = (1026141373352658980671070123524631472518494553770540454388896658857163041276604158516597617120762512885911080985528937228300366708795922377569787828710930461517 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G003082P04AtanShifted.hi) = q11EdgeS000G003082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (1026141373353254525996627303521019367572460210947132504152208177895532400483665786818781272571655383342788614210241071255554098713063962163655971429967240023219 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) = (1026141373353254525996627303521019367572460210947132504152208177895532400483665786818781272571655383342788614210241071255554098713063962163655971429967240023219 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G003082P04AtanShifted.lo) = q11EdgeS000G003082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G003082P04AtanValue_exact : atanI q11EdgeS000G003082P04AtanArgument = q11EdgeS000G003082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G003082P04AtanArgument q11EdgeS000G003082P04AtanMagnitude q11EdgeS000G003082P04AtanPositive q11EdgeS000G003082P04AtanValue
    q11EdgeS000G003082P04AtanMagnitude_exact q11EdgeS000G003082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082P04AtanArgument = N3.frac (8281967564014809931771) (30737215850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (30737215850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30737215849999999999 rfl
  have hInt7 : (0 : Int) * 30737215850000000000 ≤ (8281967564014809931771 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8281967564014809931771 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G003082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G003082P04AtanPositive.lo = N3.frac (1026141373352658980671070123524631472518494553770540454388896658857163041276604158516597617120762512885911080985528937228300366708795922377569787828710930461517) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b3cd2abf9cf9a056
  have hBridge10 : q11EdgeS000G003082P04AtanPositive.hi = N3.frac (1026141373353254525996627303521019367572460210947132504152208177895532400483665786818781272571655383342788614210241071255554098713063962163655971429967240023219) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_728121fcb4b5a86a
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1723028180993 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) ≤ (1026141373352658980671070123524631472518494553770540454388896658857163041276604158516597617120762512885911080985528937228300366708795922377569787828710930461517 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 284769117435035003207691702525468071952678363101179361772932178198283285708394652498212994384060482775714862579064724317539805295113029317707819506099596296192 rfl
  have hInt13 : (1026141373352658980671070123524631472518494553770540454388896658857163041276604158516597617120762512885911080985528937228300366708795922377569787828710930461517 : Int) * 1099511627776 < ((1723028180993 : Int)+1) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 370039889282877244488194116000835213046517138742025478734662342243554648952965536626352523203969113437976093136020475382781517312105914272692180493900403703807 rfl
  have hBridge14 : (rdn q11EdgeS000G003082P04AtanPositive.lo) = N3.frac (1723028180993) 1099511627776 := root129_rdn_cert (1723028180993 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1723028180995 : Int)-1) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) < (1026141373353254525996627303521019367572460210947132504152208177895532400483665786818781272571655383342788614210241071255554098713063962163655971429967240023219 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 284769121034885587504486175087203873189783780817018343314046000234828919530056683486802705430548256748784780188408747600837887300244653368230464283618725330943 rfl
  have hInt17 : (1026141373353254525996627303521019367572460210947132504152208177895532400483665786818781272571655383342788614210241071255554098713063962163655971429967240023219 : Int) * 1099511627776 ≤ (1723028180995 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 370039885683026660191399643439099411809411721026186497193548520207009015131303505637762812157481339464906175526676452099483435306974290222169535716381274669056 rfl
  have hBridge18 : (rup q11EdgeS000G003082P04AtanPositive.hi) = N3.frac (1723028180995) 1099511627776 := root129_rup_cert (1723028180995 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G003082P04AtanValue.lo = N3.frac (1723028180993) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G003082P04AtanValue.hi = N3.frac (1723028180995) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1723028180993 : Int) * 1099511627776 = (1723028180993 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G003082P04AtanPositive.lo) = q11EdgeS000G003082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1723028180995 : Int) * 1099511627776 = (1723028180995 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G003082P04AtanPositive.hi) = q11EdgeS000G003082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G003082P04 : EV := ⟨⟨((-445779293309 : Rat) / 549755813888), ((-445779292693 : Rat) / 549755813888)⟩, ⟨((1109720233787 : Rat) / 2199023255552), ((1109720235273 : Rat) / 2199023255552)⟩, ⟨((1723028180993 : Rat) / 1099511627776), ((1723028180995 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G003082P04AtU_exact : edge q11EdgeS000G003082P04U q11EdgeS000G003082Y = q11EdgeS000G003082P04 := by
  refine q11Edge082_exact q11EdgeS000G003082P04U q11EdgeS000G003082Y q11EdgeS000G003082P04LogArgument q11EdgeS000G003082P04AtanArgument q11EdgeS000G003082P04LogValue q11EdgeS000G003082P04AtanValue q11EdgeS000G003082P04
    q11EdgeS000G003082P04LogArgument_exact q11EdgeS000G003082P04AtanArgument_exact q11EdgeS000G003082P04LogValue_exact q11EdgeS000G003082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082P04U = N3.frac (8281967564014809931771) (5000036031976438645000) := rfl
  have hBridge5 : q11EdgeS000G003082Y = N3.frac (6147443170000000) (1000007206395287729) := rfl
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
  have hInt17 : 0 < (5000036031976438645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5000036031976438644999 rfl
  have hInt18 : (0 : Int) * 5000036031976438645000 ≤ (8281967564014809931771 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8281967564014809931771 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G003082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000007206395287729 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000007206395287728 rfl
  have hInt22 : (0 : Int) * 1000007206395287729 ≤ (6147443170000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6147443170000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G003082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G003082P04LogValue.lo = N3.frac (1109720233787) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G003082P04LogValue.hi = N3.frac (1109720235273) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1109720233787 : Int) * (2199023255552 : Int) = (1109720233787 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P04LogValue.lo) = N3.frac (1109720233787) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1109720235273 : Int) * (2199023255552 : Int) = (1109720235273 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P04LogValue.hi) = N3.frac (1109720235273) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G003082P04AtanValue.lo = N3.frac (1723028180993) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G003082P04AtanValue.hi = N3.frac (1723028180995) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1109720233787 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1089303021765 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1089303021765) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2199039102582826416417336721408000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8281967564014809931771 : Int) * (-1089303021765 : Int) * (2199039102582826416417336721408000 : Int) = (-1804314458728209706778056755599163 : Int) * 5000036031976438645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G003082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P04LogValue.lo) - (1 : Rat))) = N3.frac (-1804314458728209706778056755599163) (2199039102582826416417336721408000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000007206395287729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8589996494464165689130221568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6147443170000000 : Int) * (1723028180993 : Int) * (8589996494464165689130221568 : Int) = (82751701741897981779765625 : Int) * 1000007206395287729 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G003082Y * q11EdgeS000G003082P04AtanValue.lo) = N3.frac (82751701741897981779765625) (8589996494464165689130221568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2199039102582826416417336721408000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8589996494464165689130221568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2199039102582826416417336721408000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1804314458728209706778056755599163 : Int) * 8589996494464165689130221568 + (82751701741897981779765625 : Int) * 2199039102582826416417336721408000) * (2199039102582826416417336721408000 : Int) = (-1783130023082283823442436755599163 : Int) * 2199039102582826416417336721408000 * 8589996494464165689130221568 := rfl
  have hBridge57 : ((q11EdgeS000G003082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G003082Y * q11EdgeS000G003082P04AtanValue.lo)) = N3.frac (-1783130023082283823442436755599163) (2199039102582826416417336721408000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1109720235273 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1089303020279 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1089303020279) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (10995195512914132082086683607040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8281967564014809931771 : Int) * (-1089303020279 : Int) * (10995195512914132082086683607040000 : Int) = (-9021572281334044733764276219384109 : Int) * 5000036031976438645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G003082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P04LogValue.hi) - (1 : Rat))) = N3.frac (-9021572281334044733764276219384109) (10995195512914132082086683607040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000007206395287729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8589996494464165689130221568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (6147443170000000 : Int) * (1723028180995 : Int) * (8589996494464165689130221568 : Int) = (82751701741994035579296875 : Int) * 1000007206395287729 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G003082Y * q11EdgeS000G003082P04AtanValue.hi) = N3.frac (82751701741994035579296875) (8589996494464165689130221568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (10995195512914132082086683607040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8589996494464165689130221568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (10995195512914132082086683607040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-9021572281334044733764276219384109 : Int) * 8589996494464165689130221568 + (82751701741994035579296875 : Int) * 10995195512914132082086683607040000) * (10995195512914132082086683607040000 : Int) = (-8915650103104292368222776219384109 : Int) * 10995195512914132082086683607040000 * 8589996494464165689130221568 := rfl
  have hBridge77 : ((q11EdgeS000G003082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G003082Y * q11EdgeS000G003082P04AtanValue.hi)) = N3.frac (-8915650103104292368222776219384109) (10995195512914132082086683607040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2199039102582826416417336721408000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-891558586618 : Int) * 2199039102582826416417336721408000 ≤ (-1783130023082283823442436755599163 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1001493599848013585538510604992512 rfl
  have hInt80 : (-1783130023082283823442436755599163 : Int) * 1099511627776 < ((-891558586618 : Int)+1) * 2199039102582826416417336721408000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1197545502734812830878826116415487 rfl
  have hBridge81 : (rdn ((q11EdgeS000G003082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G003082Y * q11EdgeS000G003082P04AtanValue.lo))) = N3.frac (-891558586618) 1099511627776 := root129_rdn_cert (-891558586618 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (10995195512914132082086683607040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-891558585386 : Int)-1) * 10995195512914132082086683607040000 < (-8915650103104292368222776219384109 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1750756628837942630020023547068415 rfl
  have hInt84 : (-8915650103104292368222776219384109 : Int) * 1099511627776 ≤ (-891558585386 : Int) * 10995195512914132082086683607040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9244438884076189452066660059971584 rfl
  have hBridge85 : (rup ((q11EdgeS000G003082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G003082Y * q11EdgeS000G003082P04AtanValue.hi))) = N3.frac (-891558585386) 1099511627776 := root129_rup_cert (-891558585386 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G003082P04.g.lo = N3.frac (-445779293309) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-891558586618 : Int) * 549755813888 = (-445779293309 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G003082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G003082Y * q11EdgeS000G003082P04AtanValue.lo))) = q11EdgeS000G003082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G003082P04.g.hi = N3.frac (-445779292693) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-891558585386 : Int) * 549755813888 = (-445779292693 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G003082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G003082Y * q11EdgeS000G003082P04AtanValue.hi))) = q11EdgeS000G003082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G003082P04.l.lo = N3.frac (1109720233787) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1109720233787 : Int) * 2199023255552 = (1109720233787 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P04LogValue.lo) = q11EdgeS000G003082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G003082P04.l.hi = N3.frac (1109720235273) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1109720235273 : Int) * 2199023255552 = (1109720235273 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P04LogValue.hi) = q11EdgeS000G003082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G003082P04.a.lo = N3.frac (1723028180993) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1723028180993 : Int) * 1099511627776 = (1723028180993 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G003082P04AtanValue.lo = q11EdgeS000G003082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G003082P04.a.hi = N3.frac (1723028180995) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1723028180995 : Int) * 1099511627776 = (1723028180995 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G003082P04AtanValue.hi = q11EdgeS000G003082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G003082P04_exact : edge (q11EdgeS000G003082X - pinnedEdge 4) q11EdgeS000G003082Y = q11EdgeS000G003082P04 := by
  rw [q11EdgeS000G003082P04U_exact]
  exact q11EdgeS000G003082P04AtU_exact

end Li2Lean.P0.Q11Data
end
