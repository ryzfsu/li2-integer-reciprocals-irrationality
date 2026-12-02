/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G034.Coordinates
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
def q11EdgeS000G034082P06U : Rat := ((1756992826788741087321 : Rat) / 1250875650505354645000)
def q11EdgeS000G034082P06LogArgument : Rat := ((3092763791906004007916610621120313346957041 : Rat) / 1564689893027194140345171817223076025000000)
def q11EdgeS000G034082P06AtanArgument : Rat := ((1756992826788741087321 : Rat) / 75762777925000000000)
theorem q11EdgeS000G034082P06U_exact : q11EdgeS000G034082X - pinnedEdge 6 = q11EdgeS000G034082P06U := by
  have hBridge1 : q11EdgeS000G034082X = N3.frac (3007868477294095732321) (1250875650505354645000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007868477294095732321 : Int) * 32 - (32 : Int) * 1250875650505354645000) * (1250875650505354645000 : Int) = (1756992826788741087321 : Int) * 1250875650505354645000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G034082X - pinnedEdge 6) = N3.frac (1756992826788741087321) (1250875650505354645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G034082P06U = N3.frac (1756992826788741087321) (1250875650505354645000) := rfl
  have hInt9 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1756992826788741087321 : Int) * 1250875650505354645000 = (1756992826788741087321 : Int) * 1250875650505354645000 := rfl
  have hBridge12 : (q11EdgeS000G034082X - pinnedEdge 6) = q11EdgeS000G034082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G034082P06LogArgument_exact : q11EdgeS000G034082P06U ^ 2 + q11EdgeS000G034082Y ^ 2 = q11EdgeS000G034082P06LogArgument := by
  have hBridge1 : q11EdgeS000G034082P06U = N3.frac (1756992826788741087321) (1250875650505354645000) := rfl
  have hInt2 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1564689893027194140345171817223076025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1756992826788741087321 : Int) * (1756992826788741087321 : Int) * (1564689893027194140345171817223076025000000 : Int) = (3087023793387091140610985621120313346957041 : Int) * 1250875650505354645000 * 1250875650505354645000 := rfl
  have hBridge6 : (q11EdgeS000G034082P06U * q11EdgeS000G034082P06U) = N3.frac (3087023793387091140610985621120313346957041) (1564689893027194140345171817223076025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P06U ^ 2) = (q11EdgeS000G034082P06U * q11EdgeS000G034082P06U) := pow_two q11EdgeS000G034082P06U
  have hBridge8 : (q11EdgeS000G034082P06U ^ 2) = N3.frac (3087023793387091140610985621120313346957041) (1564689893027194140345171817223076025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082Y = N3.frac (15152555585000000) (250175130101070929) := rfl
  have hInt10 : (250175130101070929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250175130101070929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62587595721087765613806872688923041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15152555585000000 : Int) * (15152555585000000 : Int) * (62587595721087765613806872688923041 : Int) = (229599940756514692225000000000000 : Int) * 250175130101070929 * 250175130101070929 := rfl
  have hBridge14 : (q11EdgeS000G034082Y * q11EdgeS000G034082Y) = N3.frac (229599940756514692225000000000000) (62587595721087765613806872688923041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G034082Y ^ 2) = (q11EdgeS000G034082Y * q11EdgeS000G034082Y) := pow_two q11EdgeS000G034082Y
  have hBridge16 : (q11EdgeS000G034082Y ^ 2) = N3.frac (229599940756514692225000000000000) (62587595721087765613806872688923041) := hBridge15.trans hBridge14
  have hInt17 : (1564689893027194140345171817223076025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62587595721087765613806872688923041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1564689893027194140345171817223076025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((3087023793387091140610985621120313346957041 : Int) * 62587595721087765613806872688923041 + (229599940756514692225000000000000 : Int) * 1564689893027194140345171817223076025000000) * (1564689893027194140345171817223076025000000 : Int) = (3092763791906004007916610621120313346957041 : Int) * 1564689893027194140345171817223076025000000 * 62587595721087765613806872688923041 := rfl
  have hBridge21 : ((q11EdgeS000G034082P06U ^ 2) + (q11EdgeS000G034082Y ^ 2)) = N3.frac (3092763791906004007916610621120313346957041) (1564689893027194140345171817223076025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G034082P06LogArgument = N3.frac (3092763791906004007916610621120313346957041) (1564689893027194140345171817223076025000000) := rfl
  have hInt23 : (1564689893027194140345171817223076025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1564689893027194140345171817223076025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3092763791906004007916610621120313346957041 : Int) * 1564689893027194140345171817223076025000000 = (3092763791906004007916610621120313346957041 : Int) * 1564689893027194140345171817223076025000000 := rfl
  have hBridge26 : ((q11EdgeS000G034082P06U ^ 2) + (q11EdgeS000G034082Y ^ 2)) = q11EdgeS000G034082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G034082P06AtanArgument_exact : q11EdgeS000G034082P06U / q11EdgeS000G034082Y = q11EdgeS000G034082P06AtanArgument := by
  have hBridge1 : q11EdgeS000G034082P06U = N3.frac (1756992826788741087321) (1250875650505354645000) := rfl
  have hBridge2 : q11EdgeS000G034082Y = N3.frac (15152555585000000) (250175130101070929) := rfl
  have hInt3 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250175130101070929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (75762777925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15152555585000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1756992826788741087321 : Int) * 250175130101070929 * (75762777925000000000 : Int) = (1756992826788741087321 : Int) * 1250875650505354645000 * (15152555585000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G034082P06U / q11EdgeS000G034082Y) = N3.frac (1756992826788741087321) (75762777925000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G034082P06AtanArgument = N3.frac (1756992826788741087321) (75762777925000000000) := rfl
  have hInt10 : (75762777925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (75762777925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1756992826788741087321 : Int) * 75762777925000000000 = (1756992826788741087321 : Int) * 75762777925000000000 := rfl
  have hBridge13 : (q11EdgeS000G034082P06U / q11EdgeS000G034082Y) = q11EdgeS000G034082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G034082P06LogK : Int := 1
def q11EdgeS000G034082P06LogDown : Rat := ((1086646550961 : Rat) / 1099511627776)
def q11EdgeS000G034082P06LogUp : Rat := ((543323275481 : Rat) / 549755813888)
def q11EdgeS000G034082P06LogY : Rat := ((-12865076815 : Rat) / 2186158178737)
theorem q11EdgeS000G034082P06LogK_exact : logRed q11EdgeS000G034082P06LogArgument = q11EdgeS000G034082P06LogK := by
  have hBridge1 : q11EdgeS000G034082P06LogArgument = N3.frac (3092763791906004007916610621120313346957041) (1564689893027194140345171817223076025000000) := rfl
  have hInt2 : (1564689893027194140345171817223076025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-550215772534906489201736166758520766899439 : Int) * 3092763791906004007916610621120313346957041 + (1087555704561564280550115473869979613642524 : Int) * 1564689893027194140345171817223076025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G034082P06LogArgument.num = (3092763791906004007916610621120313346957041 : Int) ∧ q11EdgeS000G034082P06LogArgument.den = (1564689893027194140345171817223076025000000 : Nat) := N3.canonical hInt2 (-550215772534906489201736166758520766899439) (1087555704561564280550115473869979613642524) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 3092763791906004007916610621120313346957041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3092763791906004007916610621120313346957041 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3092763791906004007916610621120313346957041 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1564689893027194140345171817223076025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1564689893027194140345171817223076025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1564689893027194140345171817223076025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1564689893027194140345171817223076025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3129379786054388280690343634446152050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3092763791906004007916610621120313346957041 : Int) * 1 * (3129379786054388280690343634446152050000000 : Int) = (3092763791906004007916610621120313346957041 : Int) * 1564689893027194140345171817223076025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G034082P06LogArgument / pow2z (1 : Int)) = N3.frac (3092763791906004007916610621120313346957041) (3129379786054388280690343634446152050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3129379786054388280690343634446152050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3129379786054388280690343634446152049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (3092763791906004007916610621120313346957041 : Int) * 3 ≤ (4 : Int) * 3129379786054388280690343634446152050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3239227768499541099011542674423668159128877 rfl
  have hBridge42 : (q11EdgeS000G034082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (3129379786054388280690343634446152050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3129379786054388280690343634446152049999999 rfl
  have hInt45 : (2 : Int) * 3129379786054388280690343634446152050000000 ≤ (3092763791906004007916610621120313346957041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3019531803609235462369144594468635940871123 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G034082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G034082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G034082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3092763791906004007916610621120313346957041 : Int) - (Nat.log2 1564689893027194140345171817223076025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G034082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS000G034082P06LogDown_exact : rdn (q11EdgeS000G034082P06LogArgument / pow2z q11EdgeS000G034082P06LogK) = q11EdgeS000G034082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G034082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G034082P06LogK]
  have hBridge8 : pow2z q11EdgeS000G034082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082P06LogArgument = N3.frac (3092763791906004007916610621120313346957041) (1564689893027194140345171817223076025000000) := rfl
  have hInt10 : (1564689893027194140345171817223076025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3129379786054388280690343634446152050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3092763791906004007916610621120313346957041 : Int) * 1 * (3129379786054388280690343634446152050000000 : Int) = (3092763791906004007916610621120313346957041 : Int) * 1564689893027194140345171817223076025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082P06LogArgument / pow2z q11EdgeS000G034082P06LogK) = N3.frac (3092763791906004007916610621120313346957041) (3129379786054388280690343634446152050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3129379786054388280690343634446152050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1086646550961 : Int) * 3129379786054388280690343634446152050000000 ≤ (3092763791906004007916610621120313346957041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2171488361111868067973614241235186204370816 rfl
  have hInt18 : (3092763791906004007916610621120313346957041 : Int) * 1099511627776 < ((1086646550961 : Int)+1) * 3129379786054388280690343634446152050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 957891424942520212716729393210965845629183 rfl
  have hBridge19 : (rdn (q11EdgeS000G034082P06LogArgument / pow2z q11EdgeS000G034082P06LogK)) = N3.frac (1086646550961) 1099511627776 := root129_rdn_cert (1086646550961 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G034082P06LogDown = N3.frac (1086646550961) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1086646550961 : Int) * 1099511627776 = (1086646550961 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G034082P06LogArgument / pow2z q11EdgeS000G034082P06LogK)) = q11EdgeS000G034082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G034082P06LogUp_exact : rup (q11EdgeS000G034082P06LogArgument / pow2z q11EdgeS000G034082P06LogK) = q11EdgeS000G034082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G034082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G034082P06LogK]
  have hBridge8 : pow2z q11EdgeS000G034082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082P06LogArgument = N3.frac (3092763791906004007916610621120313346957041) (1564689893027194140345171817223076025000000) := rfl
  have hInt10 : (1564689893027194140345171817223076025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3129379786054388280690343634446152050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3092763791906004007916610621120313346957041 : Int) * 1 * (3129379786054388280690343634446152050000000 : Int) = (3092763791906004007916610621120313346957041 : Int) * 1564689893027194140345171817223076025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082P06LogArgument / pow2z q11EdgeS000G034082P06LogK) = N3.frac (3092763791906004007916610621120313346957041) (3129379786054388280690343634446152050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3129379786054388280690343634446152050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1086646550962 : Int)-1) * 3129379786054388280690343634446152050000000 < (3092763791906004007916610621120313346957041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2171488361111868067973614241235186204370815 rfl
  have hInt18 : (3092763791906004007916610621120313346957041 : Int) * 1099511627776 ≤ (1086646550962 : Int) * 3129379786054388280690343634446152050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 957891424942520212716729393210965845629184 rfl
  have hBridge19 : (rup (q11EdgeS000G034082P06LogArgument / pow2z q11EdgeS000G034082P06LogK)) = N3.frac (1086646550962) 1099511627776 := root129_rup_cert (1086646550962 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G034082P06LogUp = N3.frac (543323275481) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1086646550962 : Int) * 549755813888 = (543323275481 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G034082P06LogArgument / pow2z q11EdgeS000G034082P06LogK)) = q11EdgeS000G034082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G034082P06LogY_exact : logCoordinate q11EdgeS000G034082P06LogDown = q11EdgeS000G034082P06LogY := by
  have hBridge1 : q11EdgeS000G034082P06LogDown = N3.frac (1086646550961) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1086646550961 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-12865076815 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G034082P06LogDown - (1 : Rat)) = N3.frac (-12865076815) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1086646550961 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2186158178737 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G034082P06LogDown + (1 : Rat)) = N3.frac (2186158178737) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2186158178737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2186158178737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-12865076815 : Int) * 1099511627776 * (2186158178737 : Int) = (-12865076815 : Int) * 1099511627776 * (2186158178737 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G034082P06LogDown - (1 : Rat)) / (q11EdgeS000G034082P06LogDown + (1 : Rat))) = N3.frac (-12865076815) (2186158178737) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G034082P06LogDown = ((q11EdgeS000G034082P06LogDown - (1 : Rat)) / (q11EdgeS000G034082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G034082P06LogDown = N3.frac (-12865076815) (2186158178737) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G034082P06LogY = N3.frac (-12865076815) (2186158178737) := rfl
  have hInt23 : (2186158178737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2186158178737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-12865076815 : Int) * 2186158178737 = (-12865076815 : Int) * 2186158178737 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G034082P06LogDown = q11EdgeS000G034082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G034082P06LogH0 : Rat := ((1728041100860530549099706706746419797478468484999008545428702211294770691240630506056824081497883202789049971668671697472398332 : Rat) / 1728021152903358507667265520320637426419714035593052217166563611572419294221424509005461291869694128062291257863381352917326357)
def q11EdgeS000G034082P06LogH1 : Rat := ((120524034147602091805867169806156518112454406476340701174427606033274639929081551246662359191240805191 : Rat) / 361564589510302710360529043571600229259690782834286526059696408488205927041569592586494521295886809653)
def q11EdgeS000G034082P06LogH2 : Rat := ((75654274252989314918040370476680459321530970203781612327507911314655418012512 : Rat) / 378262014235496056581811952147495162213260859411553622957288774958829019318185)
def q11EdgeS000G034082P06LogH3 : Rat := ((2261378300119820450147262532636654032359574799521839 : Rat) / 15829221728519686709122094651332210028566103360902773)
def q11EdgeS000G034082P06LogH4 : Rat := ((52573652998858547882964884 : Rat) / 473149470663409007052601731)
def q11EdgeS000G034082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G034082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G034082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G034082P06LogP1 : Rat := ((165510201455850544225 : Rat) / 4779287582458676838915169)
def q11EdgeS000G034082P06LogP2 : Rat := ((27393626785956231609077997120228680850625 : Rat) / 22841589795843703764966947548819927891148778298561)
def q11EdgeS000G034082P06LogP3 : Rat := ((4533924687949999549495738494074822571281021647836242181390625 : Rat) / 109166526474890636820147749537516641331388415414589790175263715716833771809)
def q11EdgeS000G034082P06LogP4 : Rat := ((750410788488258739864119721023898409654348527407495232106798095331442573562890625 : Rat) / 521738224401591212641456051329870460692194491824367281471423388871870024591009513111824706054670721)
def q11EdgeS000G034082P06LogP5 : Rat := ((124200640777335356499601279304401028964770829567315315129071836124700827049382842397743913670400390625 : Rat) / 2493537017176563503127367273189952996276643630004404353775705067204068245629761196256076900244868871662757947854807147066849)
def q11EdgeS000G034082P06LogP6 : Rat := ((20556473076002500790097713463206188654983480411863871848056428214203067566374478146970686755503583361655700965058837890625 : Rat) / 11917330502592998328687550186903066258993674531258225100419723830273653315705141209181879337855932272661806272553381355273585503265877275917483132481)
theorem q11EdgeS000G034082P06LogH6_exact : hsum (q11EdgeS000G034082P06LogY ^ 2) 6 0 = q11EdgeS000G034082P06LogH6 := by
  have hBridge1 : q11EdgeS000G034082P06LogY = N3.frac (-12865076815) (2186158178737) := rfl
  have hInt2 : (2186158178737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186158178737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4779287582458676838915169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12865076815 : Int) * (-12865076815 : Int) * (4779287582458676838915169 : Int) = (165510201455850544225 : Int) * 2186158178737 * 2186158178737 := rfl
  have hBridge6 : (q11EdgeS000G034082P06LogY * q11EdgeS000G034082P06LogY) = N3.frac (165510201455850544225) (4779287582458676838915169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P06LogY ^ 2) = (q11EdgeS000G034082P06LogY * q11EdgeS000G034082P06LogY) := pow_two q11EdgeS000G034082P06LogY
  have hBridge8 : (q11EdgeS000G034082P06LogY ^ 2) = N3.frac (165510201455850544225) (4779287582458676838915169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G034082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G034082P06LogH5_exact : hsum (q11EdgeS000G034082P06LogY ^ 2) 5 1 = q11EdgeS000G034082P06LogH5 := by
  have hBridge1 : q11EdgeS000G034082P06LogY = N3.frac (-12865076815) (2186158178737) := rfl
  have hInt2 : (2186158178737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186158178737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4779287582458676838915169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12865076815 : Int) * (-12865076815 : Int) * (4779287582458676838915169 : Int) = (165510201455850544225 : Int) * 2186158178737 * 2186158178737 := rfl
  have hBridge6 : (q11EdgeS000G034082P06LogY * q11EdgeS000G034082P06LogY) = N3.frac (165510201455850544225) (4779287582458676838915169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P06LogY ^ 2) = (q11EdgeS000G034082P06LogY * q11EdgeS000G034082P06LogY) := pow_two q11EdgeS000G034082P06LogY
  have hBridge8 : (q11EdgeS000G034082P06LogY ^ 2) = N3.frac (165510201455850544225) (4779287582458676838915169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G034082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4779287582458676838915169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (165510201455850544225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4779287582458676838915169 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G034082P06LogY ^ 2) * q11EdgeS000G034082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G034082P06LogY ^ 2) * q11EdgeS000G034082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G034082P06LogY ^ 2) * q11EdgeS000G034082P06LogH6)) = q11EdgeS000G034082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G034082P06LogY ^ 2) 5 0 q11EdgeS000G034082P06LogH6 q11EdgeS000G034082P06LogH5 q11EdgeS000G034082P06LogH6_exact hBridge32
theorem q11EdgeS000G034082P06LogH4_exact : hsum (q11EdgeS000G034082P06LogY ^ 2) 4 2 = q11EdgeS000G034082P06LogH4 := by
  have hBridge1 : q11EdgeS000G034082P06LogY = N3.frac (-12865076815) (2186158178737) := rfl
  have hInt2 : (2186158178737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186158178737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4779287582458676838915169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12865076815 : Int) * (-12865076815 : Int) * (4779287582458676838915169 : Int) = (165510201455850544225 : Int) * 2186158178737 * 2186158178737 := rfl
  have hBridge6 : (q11EdgeS000G034082P06LogY * q11EdgeS000G034082P06LogY) = N3.frac (165510201455850544225) (4779287582458676838915169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P06LogY ^ 2) = (q11EdgeS000G034082P06LogY * q11EdgeS000G034082P06LogY) := pow_two q11EdgeS000G034082P06LogY
  have hBridge8 : (q11EdgeS000G034082P06LogY ^ 2) = N3.frac (165510201455850544225) (4779287582458676838915169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082P06LogH4 = N3.frac (52573652998858547882964884) (473149470663409007052601731) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G034082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4779287582458676838915169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52572163407045445228066859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (165510201455850544225 : Int) * (1 : Int) * (52572163407045445228066859 : Int) = (165510201455850544225 : Int) * 4779287582458676838915169 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G034082P06LogY ^ 2) * q11EdgeS000G034082P06LogH5) = N3.frac (165510201455850544225) (52572163407045445228066859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52572163407045445228066859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (473149470663409007052601731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52572163407045445228066859 + (165510201455850544225 : Int) * 9) * (473149470663409007052601731 : Int) = (52573652998858547882964884 : Int) * 9 * 52572163407045445228066859 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G034082P06LogY ^ 2) * q11EdgeS000G034082P06LogH5)) = N3.frac (52573652998858547882964884) (473149470663409007052601731) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (473149470663409007052601731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (473149470663409007052601731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52573652998858547882964884 : Int) * 473149470663409007052601731 = (52573652998858547882964884 : Int) * 473149470663409007052601731 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G034082P06LogY ^ 2) * q11EdgeS000G034082P06LogH5)) = q11EdgeS000G034082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G034082P06LogY ^ 2) 4 1 q11EdgeS000G034082P06LogH5 q11EdgeS000G034082P06LogH4 q11EdgeS000G034082P06LogH5_exact hBridge32
theorem q11EdgeS000G034082P06LogH3_exact : hsum (q11EdgeS000G034082P06LogY ^ 2) 3 3 = q11EdgeS000G034082P06LogH3 := by
  have hBridge1 : q11EdgeS000G034082P06LogY = N3.frac (-12865076815) (2186158178737) := rfl
  have hInt2 : (2186158178737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186158178737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4779287582458676838915169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12865076815 : Int) * (-12865076815 : Int) * (4779287582458676838915169 : Int) = (165510201455850544225 : Int) * 2186158178737 * 2186158178737 := rfl
  have hBridge6 : (q11EdgeS000G034082P06LogY * q11EdgeS000G034082P06LogY) = N3.frac (165510201455850544225) (4779287582458676838915169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P06LogY ^ 2) = (q11EdgeS000G034082P06LogY * q11EdgeS000G034082P06LogY) := pow_two q11EdgeS000G034082P06LogY
  have hBridge8 : (q11EdgeS000G034082P06LogY ^ 2) = N3.frac (165510201455850544225) (4779287582458676838915169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082P06LogH3 = N3.frac (2261378300119820450147262532636654032359574799521839) (15829221728519686709122094651332210028566103360902773) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G034082P06LogH4 = N3.frac (52573652998858547882964884) (473149470663409007052601731) := rfl
  have hInt19 : (4779287582458676838915169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (473149470663409007052601731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2261317389788526672731727807333172861223729051557539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (165510201455850544225 : Int) * (52573652998858547882964884 : Int) * (2261317389788526672731727807333172861223729051557539 : Int) = (8701475899111059362103614783024447977963994900 : Int) * 4779287582458676838915169 * 473149470663409007052601731 := rfl
  have hBridge23 : ((q11EdgeS000G034082P06LogY ^ 2) * q11EdgeS000G034082P06LogH4) = N3.frac (8701475899111059362103614783024447977963994900) (2261317389788526672731727807333172861223729051557539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2261317389788526672731727807333172861223729051557539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15829221728519686709122094651332210028566103360902773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2261317389788526672731727807333172861223729051557539 + (8701475899111059362103614783024447977963994900 : Int) * 7) * (15829221728519686709122094651332210028566103360902773 : Int) = (2261378300119820450147262532636654032359574799521839 : Int) * 7 * 2261317389788526672731727807333172861223729051557539 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G034082P06LogY ^ 2) * q11EdgeS000G034082P06LogH4)) = N3.frac (2261378300119820450147262532636654032359574799521839) (15829221728519686709122094651332210028566103360902773) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15829221728519686709122094651332210028566103360902773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15829221728519686709122094651332210028566103360902773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2261378300119820450147262532636654032359574799521839 : Int) * 15829221728519686709122094651332210028566103360902773 = (2261378300119820450147262532636654032359574799521839 : Int) * 15829221728519686709122094651332210028566103360902773 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G034082P06LogY ^ 2) * q11EdgeS000G034082P06LogH4)) = q11EdgeS000G034082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G034082P06LogY ^ 2) 3 2 q11EdgeS000G034082P06LogH4 q11EdgeS000G034082P06LogH3 q11EdgeS000G034082P06LogH4_exact hBridge32
theorem q11EdgeS000G034082P06LogH2_exact : hsum (q11EdgeS000G034082P06LogY ^ 2) 2 4 = q11EdgeS000G034082P06LogH2 := by
  have hBridge1 : q11EdgeS000G034082P06LogY = N3.frac (-12865076815) (2186158178737) := rfl
  have hInt2 : (2186158178737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186158178737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4779287582458676838915169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12865076815 : Int) * (-12865076815 : Int) * (4779287582458676838915169 : Int) = (165510201455850544225 : Int) * 2186158178737 * 2186158178737 := rfl
  have hBridge6 : (q11EdgeS000G034082P06LogY * q11EdgeS000G034082P06LogY) = N3.frac (165510201455850544225) (4779287582458676838915169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P06LogY ^ 2) = (q11EdgeS000G034082P06LogY * q11EdgeS000G034082P06LogY) := pow_two q11EdgeS000G034082P06LogY
  have hBridge8 : (q11EdgeS000G034082P06LogY ^ 2) = N3.frac (165510201455850544225) (4779287582458676838915169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082P06LogH2 = N3.frac (75654274252989314918040370476680459321530970203781612327507911314655418012512) (378262014235496056581811952147495162213260859411553622957288774958829019318185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G034082P06LogH3 = N3.frac (2261378300119820450147262532636654032359574799521839) (15829221728519686709122094651332210028566103360902773) := rfl
  have hInt19 : (4779287582458676838915169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15829221728519686709122094651332210028566103360902773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (75652402847099211316362390429499032442652171882310724591457754991765803863637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (165510201455850544225 : Int) * (2261378300119820450147262532636654032359574799521839 : Int) * (75652402847099211316362390429499032442652171882310724591457754991765803863637 : Int) = (374281178020720335596009436285375775759664294177547210031264577922829775 : Int) * 4779287582458676838915169 * 15829221728519686709122094651332210028566103360902773 := rfl
  have hBridge23 : ((q11EdgeS000G034082P06LogY ^ 2) * q11EdgeS000G034082P06LogH3) = N3.frac (374281178020720335596009436285375775759664294177547210031264577922829775) (75652402847099211316362390429499032442652171882310724591457754991765803863637) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (75652402847099211316362390429499032442652171882310724591457754991765803863637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (378262014235496056581811952147495162213260859411553622957288774958829019318185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 75652402847099211316362390429499032442652171882310724591457754991765803863637 + (374281178020720335596009436285375775759664294177547210031264577922829775 : Int) * 5) * (378262014235496056581811952147495162213260859411553622957288774958829019318185 : Int) = (75654274252989314918040370476680459321530970203781612327507911314655418012512 : Int) * 5 * 75652402847099211316362390429499032442652171882310724591457754991765803863637 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G034082P06LogY ^ 2) * q11EdgeS000G034082P06LogH3)) = N3.frac (75654274252989314918040370476680459321530970203781612327507911314655418012512) (378262014235496056581811952147495162213260859411553622957288774958829019318185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (378262014235496056581811952147495162213260859411553622957288774958829019318185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (378262014235496056581811952147495162213260859411553622957288774958829019318185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (75654274252989314918040370476680459321530970203781612327507911314655418012512 : Int) * 378262014235496056581811952147495162213260859411553622957288774958829019318185 = (75654274252989314918040370476680459321530970203781612327507911314655418012512 : Int) * 378262014235496056581811952147495162213260859411553622957288774958829019318185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G034082P06LogY ^ 2) * q11EdgeS000G034082P06LogH3)) = q11EdgeS000G034082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G034082P06LogY ^ 2) 2 3 q11EdgeS000G034082P06LogH3 q11EdgeS000G034082P06LogH2 q11EdgeS000G034082P06LogH3_exact hBridge32
theorem q11EdgeS000G034082P06LogH1_exact : hsum (q11EdgeS000G034082P06LogY ^ 2) 1 5 = q11EdgeS000G034082P06LogH1 := by
  have hBridge1 : q11EdgeS000G034082P06LogY = N3.frac (-12865076815) (2186158178737) := rfl
  have hInt2 : (2186158178737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186158178737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4779287582458676838915169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12865076815 : Int) * (-12865076815 : Int) * (4779287582458676838915169 : Int) = (165510201455850544225 : Int) * 2186158178737 * 2186158178737 := rfl
  have hBridge6 : (q11EdgeS000G034082P06LogY * q11EdgeS000G034082P06LogY) = N3.frac (165510201455850544225) (4779287582458676838915169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P06LogY ^ 2) = (q11EdgeS000G034082P06LogY * q11EdgeS000G034082P06LogY) := pow_two q11EdgeS000G034082P06LogY
  have hBridge8 : (q11EdgeS000G034082P06LogY ^ 2) = N3.frac (165510201455850544225) (4779287582458676838915169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082P06LogH1 = N3.frac (120524034147602091805867169806156518112454406476340701174427606033274639929081551246662359191240805191) (361564589510302710360529043571600229259690782834286526059696408488205927041569592586494521295886809653) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G034082P06LogH2 = N3.frac (75654274252989314918040370476680459321530970203781612327507911314655418012512) (378262014235496056581811952147495162213260859411553622957288774958829019318185) := rfl
  have hInt19 : (4779287582458676838915169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (378262014235496056581811952147495162213260859411553622957288774958829019318185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (361564589510302710360529043571600229259690782834286526059696408488205927041569592586494521295886809653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (165510201455850544225 : Int) * (75654274252989314918040370476680459321530970203781612327507911314655418012512 : Int) * (361564589510302710360529043571600229259690782834286526059696408488205927041569592586494521295886809653 : Int) = (2504310834521685690821948956441692557478864911859154528803203872664248558353717830852092611868640 : Int) * 4779287582458676838915169 * 378262014235496056581811952147495162213260859411553622957288774958829019318185 := rfl
  have hBridge23 : ((q11EdgeS000G034082P06LogY ^ 2) * q11EdgeS000G034082P06LogH2) = N3.frac (2504310834521685690821948956441692557478864911859154528803203872664248558353717830852092611868640) (361564589510302710360529043571600229259690782834286526059696408488205927041569592586494521295886809653) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (361564589510302710360529043571600229259690782834286526059696408488205927041569592586494521295886809653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (361564589510302710360529043571600229259690782834286526059696408488205927041569592586494521295886809653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 361564589510302710360529043571600229259690782834286526059696408488205927041569592586494521295886809653 + (2504310834521685690821948956441692557478864911859154528803203872664248558353717830852092611868640 : Int) * 3) * (361564589510302710360529043571600229259690782834286526059696408488205927041569592586494521295886809653 : Int) = (120524034147602091805867169806156518112454406476340701174427606033274639929081551246662359191240805191 : Int) * 3 * 361564589510302710360529043571600229259690782834286526059696408488205927041569592586494521295886809653 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G034082P06LogY ^ 2) * q11EdgeS000G034082P06LogH2)) = N3.frac (120524034147602091805867169806156518112454406476340701174427606033274639929081551246662359191240805191) (361564589510302710360529043571600229259690782834286526059696408488205927041569592586494521295886809653) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (361564589510302710360529043571600229259690782834286526059696408488205927041569592586494521295886809653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (361564589510302710360529043571600229259690782834286526059696408488205927041569592586494521295886809653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (120524034147602091805867169806156518112454406476340701174427606033274639929081551246662359191240805191 : Int) * 361564589510302710360529043571600229259690782834286526059696408488205927041569592586494521295886809653 = (120524034147602091805867169806156518112454406476340701174427606033274639929081551246662359191240805191 : Int) * 361564589510302710360529043571600229259690782834286526059696408488205927041569592586494521295886809653 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G034082P06LogY ^ 2) * q11EdgeS000G034082P06LogH2)) = q11EdgeS000G034082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G034082P06LogY ^ 2) 1 4 q11EdgeS000G034082P06LogH2 q11EdgeS000G034082P06LogH1 q11EdgeS000G034082P06LogH2_exact hBridge32
theorem q11EdgeS000G034082P06LogH0_exact : hsum (q11EdgeS000G034082P06LogY ^ 2) 0 6 = q11EdgeS000G034082P06LogH0 := by
  have hBridge1 : q11EdgeS000G034082P06LogY = N3.frac (-12865076815) (2186158178737) := rfl
  have hInt2 : (2186158178737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186158178737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4779287582458676838915169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12865076815 : Int) * (-12865076815 : Int) * (4779287582458676838915169 : Int) = (165510201455850544225 : Int) * 2186158178737 * 2186158178737 := rfl
  have hBridge6 : (q11EdgeS000G034082P06LogY * q11EdgeS000G034082P06LogY) = N3.frac (165510201455850544225) (4779287582458676838915169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P06LogY ^ 2) = (q11EdgeS000G034082P06LogY * q11EdgeS000G034082P06LogY) := pow_two q11EdgeS000G034082P06LogY
  have hBridge8 : (q11EdgeS000G034082P06LogY ^ 2) = N3.frac (165510201455850544225) (4779287582458676838915169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082P06LogH0 = N3.frac (1728041100860530549099706706746419797478468484999008545428702211294770691240630506056824081497883202789049971668671697472398332) (1728021152903358507667265520320637426419714035593052217166563611572419294221424509005461291869694128062291257863381352917326357) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G034082P06LogH1 = N3.frac (120524034147602091805867169806156518112454406476340701174427606033274639929081551246662359191240805191) (361564589510302710360529043571600229259690782834286526059696408488205927041569592586494521295886809653) := rfl
  have hInt19 : (4779287582458676838915169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (361564589510302710360529043571600229259690782834286526059696408488205927041569592586494521295886809653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1728021152903358507667265520320637426419714035593052217166563611572419294221424509005461291869694128062291257863381352917326357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (165510201455850544225 : Int) * (120524034147602091805867169806156518112454406476340701174427606033274639929081551246662359191240805191 : Int) * (1728021152903358507667265520320637426419714035593052217166563611572419294221424509005461291869694128062291257863381352917326357 : Int) = (19947957172041432441186425782371058754449405956328262138599722351397019205997051362789628189074726758713805290344555071975 : Int) * 4779287582458676838915169 * 361564589510302710360529043571600229259690782834286526059696408488205927041569592586494521295886809653 := rfl
  have hBridge23 : ((q11EdgeS000G034082P06LogY ^ 2) * q11EdgeS000G034082P06LogH1) = N3.frac (19947957172041432441186425782371058754449405956328262138599722351397019205997051362789628189074726758713805290344555071975) (1728021152903358507667265520320637426419714035593052217166563611572419294221424509005461291869694128062291257863381352917326357) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1728021152903358507667265520320637426419714035593052217166563611572419294221424509005461291869694128062291257863381352917326357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1728021152903358507667265520320637426419714035593052217166563611572419294221424509005461291869694128062291257863381352917326357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1728021152903358507667265520320637426419714035593052217166563611572419294221424509005461291869694128062291257863381352917326357 + (19947957172041432441186425782371058754449405956328262138599722351397019205997051362789628189074726758713805290344555071975 : Int) * 1) * (1728021152903358507667265520320637426419714035593052217166563611572419294221424509005461291869694128062291257863381352917326357 : Int) = (1728041100860530549099706706746419797478468484999008545428702211294770691240630506056824081497883202789049971668671697472398332 : Int) * 1 * 1728021152903358507667265520320637426419714035593052217166563611572419294221424509005461291869694128062291257863381352917326357 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G034082P06LogY ^ 2) * q11EdgeS000G034082P06LogH1)) = N3.frac (1728041100860530549099706706746419797478468484999008545428702211294770691240630506056824081497883202789049971668671697472398332) (1728021152903358507667265520320637426419714035593052217166563611572419294221424509005461291869694128062291257863381352917326357) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1728021152903358507667265520320637426419714035593052217166563611572419294221424509005461291869694128062291257863381352917326357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1728021152903358507667265520320637426419714035593052217166563611572419294221424509005461291869694128062291257863381352917326357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1728041100860530549099706706746419797478468484999008545428702211294770691240630506056824081497883202789049971668671697472398332 : Int) * 1728021152903358507667265520320637426419714035593052217166563611572419294221424509005461291869694128062291257863381352917326357 = (1728041100860530549099706706746419797478468484999008545428702211294770691240630506056824081497883202789049971668671697472398332 : Int) * 1728021152903358507667265520320637426419714035593052217166563611572419294221424509005461291869694128062291257863381352917326357 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G034082P06LogY ^ 2) * q11EdgeS000G034082P06LogH1)) = q11EdgeS000G034082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G034082P06LogY ^ 2) 0 5 q11EdgeS000G034082P06LogH1 q11EdgeS000G034082P06LogH0 q11EdgeS000G034082P06LogH1_exact hBridge32
theorem q11EdgeS000G034082P06LogP0_exact : (q11EdgeS000G034082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G034082P06LogP0 := by
  have hBridge1 : q11EdgeS000G034082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G034082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G034082P06LogP1_exact : (q11EdgeS000G034082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G034082P06LogP1 := by
  have hBridge1 : q11EdgeS000G034082P06LogP1 = N3.frac (165510201455850544225) (4779287582458676838915169) := rfl
  have hBridge2 : q11EdgeS000G034082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G034082P06LogY = N3.frac (-12865076815) (2186158178737) := rfl
  have hInt4 : (2186158178737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186158178737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4779287582458676838915169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12865076815 : Int) * (-12865076815 : Int) * (4779287582458676838915169 : Int) = (165510201455850544225 : Int) * 2186158178737 * 2186158178737 := rfl
  have hBridge8 : (q11EdgeS000G034082P06LogY * q11EdgeS000G034082P06LogY) = N3.frac (165510201455850544225) (4779287582458676838915169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P06LogY ^ 2) = (q11EdgeS000G034082P06LogY * q11EdgeS000G034082P06LogY) := pow_two q11EdgeS000G034082P06LogY
  have hBridge10 : (q11EdgeS000G034082P06LogY ^ 2) = N3.frac (165510201455850544225) (4779287582458676838915169) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4779287582458676838915169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4779287582458676838915169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (165510201455850544225 : Int) * (4779287582458676838915169 : Int) = (165510201455850544225 : Int) * 1 * 4779287582458676838915169 := rfl
  have hBridge15 : (q11EdgeS000G034082P06LogP0 * (q11EdgeS000G034082P06LogY ^ 2)) = N3.frac (165510201455850544225) (4779287582458676838915169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4779287582458676838915169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4779287582458676838915169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (165510201455850544225 : Int) * 4779287582458676838915169 = (165510201455850544225 : Int) * 4779287582458676838915169 := rfl
  have hBridge19 : (q11EdgeS000G034082P06LogP0 * (q11EdgeS000G034082P06LogY ^ 2)) = q11EdgeS000G034082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P06LogY ^ 2) 0 q11EdgeS000G034082P06LogP0 q11EdgeS000G034082P06LogP1 q11EdgeS000G034082P06LogP0_exact hBridge19
theorem q11EdgeS000G034082P06LogP2_exact : (q11EdgeS000G034082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G034082P06LogP2 := by
  have hBridge1 : q11EdgeS000G034082P06LogP2 = N3.frac (27393626785956231609077997120228680850625) (22841589795843703764966947548819927891148778298561) := rfl
  have hBridge2 : q11EdgeS000G034082P06LogP1 = N3.frac (165510201455850544225) (4779287582458676838915169) := rfl
  have hBridge3 : q11EdgeS000G034082P06LogY = N3.frac (-12865076815) (2186158178737) := rfl
  have hInt4 : (2186158178737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186158178737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4779287582458676838915169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12865076815 : Int) * (-12865076815 : Int) * (4779287582458676838915169 : Int) = (165510201455850544225 : Int) * 2186158178737 * 2186158178737 := rfl
  have hBridge8 : (q11EdgeS000G034082P06LogY * q11EdgeS000G034082P06LogY) = N3.frac (165510201455850544225) (4779287582458676838915169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P06LogY ^ 2) = (q11EdgeS000G034082P06LogY * q11EdgeS000G034082P06LogY) := pow_two q11EdgeS000G034082P06LogY
  have hBridge10 : (q11EdgeS000G034082P06LogY ^ 2) = N3.frac (165510201455850544225) (4779287582458676838915169) := hBridge9.trans hBridge8
  have hInt11 : (4779287582458676838915169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4779287582458676838915169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22841589795843703764966947548819927891148778298561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (165510201455850544225 : Int) * (165510201455850544225 : Int) * (22841589795843703764966947548819927891148778298561 : Int) = (27393626785956231609077997120228680850625 : Int) * 4779287582458676838915169 * 4779287582458676838915169 := rfl
  have hBridge15 : (q11EdgeS000G034082P06LogP1 * (q11EdgeS000G034082P06LogY ^ 2)) = N3.frac (27393626785956231609077997120228680850625) (22841589795843703764966947548819927891148778298561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22841589795843703764966947548819927891148778298561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22841589795843703764966947548819927891148778298561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27393626785956231609077997120228680850625 : Int) * 22841589795843703764966947548819927891148778298561 = (27393626785956231609077997120228680850625 : Int) * 22841589795843703764966947548819927891148778298561 := rfl
  have hBridge19 : (q11EdgeS000G034082P06LogP1 * (q11EdgeS000G034082P06LogY ^ 2)) = q11EdgeS000G034082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P06LogY ^ 2) 1 q11EdgeS000G034082P06LogP1 q11EdgeS000G034082P06LogP2 q11EdgeS000G034082P06LogP1_exact hBridge19
theorem q11EdgeS000G034082P06LogP3_exact : (q11EdgeS000G034082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G034082P06LogP3 := by
  have hBridge1 : q11EdgeS000G034082P06LogP3 = N3.frac (4533924687949999549495738494074822571281021647836242181390625) (109166526474890636820147749537516641331388415414589790175263715716833771809) := rfl
  have hBridge2 : q11EdgeS000G034082P06LogP2 = N3.frac (27393626785956231609077997120228680850625) (22841589795843703764966947548819927891148778298561) := rfl
  have hBridge3 : q11EdgeS000G034082P06LogY = N3.frac (-12865076815) (2186158178737) := rfl
  have hInt4 : (2186158178737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186158178737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4779287582458676838915169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12865076815 : Int) * (-12865076815 : Int) * (4779287582458676838915169 : Int) = (165510201455850544225 : Int) * 2186158178737 * 2186158178737 := rfl
  have hBridge8 : (q11EdgeS000G034082P06LogY * q11EdgeS000G034082P06LogY) = N3.frac (165510201455850544225) (4779287582458676838915169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P06LogY ^ 2) = (q11EdgeS000G034082P06LogY * q11EdgeS000G034082P06LogY) := pow_two q11EdgeS000G034082P06LogY
  have hBridge10 : (q11EdgeS000G034082P06LogY ^ 2) = N3.frac (165510201455850544225) (4779287582458676838915169) := hBridge9.trans hBridge8
  have hInt11 : (22841589795843703764966947548819927891148778298561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4779287582458676838915169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (109166526474890636820147749537516641331388415414589790175263715716833771809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27393626785956231609077997120228680850625 : Int) * (165510201455850544225 : Int) * (109166526474890636820147749537516641331388415414589790175263715716833771809 : Int) = (4533924687949999549495738494074822571281021647836242181390625 : Int) * 22841589795843703764966947548819927891148778298561 * 4779287582458676838915169 := rfl
  have hBridge15 : (q11EdgeS000G034082P06LogP2 * (q11EdgeS000G034082P06LogY ^ 2)) = N3.frac (4533924687949999549495738494074822571281021647836242181390625) (109166526474890636820147749537516641331388415414589790175263715716833771809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (109166526474890636820147749537516641331388415414589790175263715716833771809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (109166526474890636820147749537516641331388415414589790175263715716833771809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4533924687949999549495738494074822571281021647836242181390625 : Int) * 109166526474890636820147749537516641331388415414589790175263715716833771809 = (4533924687949999549495738494074822571281021647836242181390625 : Int) * 109166526474890636820147749537516641331388415414589790175263715716833771809 := rfl
  have hBridge19 : (q11EdgeS000G034082P06LogP2 * (q11EdgeS000G034082P06LogY ^ 2)) = q11EdgeS000G034082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P06LogY ^ 2) 2 q11EdgeS000G034082P06LogP2 q11EdgeS000G034082P06LogP3 q11EdgeS000G034082P06LogP2_exact hBridge19
theorem q11EdgeS000G034082P06LogP4_exact : (q11EdgeS000G034082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G034082P06LogP4 := by
  have hBridge1 : q11EdgeS000G034082P06LogP4 = N3.frac (750410788488258739864119721023898409654348527407495232106798095331442573562890625) (521738224401591212641456051329870460692194491824367281471423388871870024591009513111824706054670721) := rfl
  have hBridge2 : q11EdgeS000G034082P06LogP3 = N3.frac (4533924687949999549495738494074822571281021647836242181390625) (109166526474890636820147749537516641331388415414589790175263715716833771809) := rfl
  have hBridge3 : q11EdgeS000G034082P06LogY = N3.frac (-12865076815) (2186158178737) := rfl
  have hInt4 : (2186158178737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186158178737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4779287582458676838915169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12865076815 : Int) * (-12865076815 : Int) * (4779287582458676838915169 : Int) = (165510201455850544225 : Int) * 2186158178737 * 2186158178737 := rfl
  have hBridge8 : (q11EdgeS000G034082P06LogY * q11EdgeS000G034082P06LogY) = N3.frac (165510201455850544225) (4779287582458676838915169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P06LogY ^ 2) = (q11EdgeS000G034082P06LogY * q11EdgeS000G034082P06LogY) := pow_two q11EdgeS000G034082P06LogY
  have hBridge10 : (q11EdgeS000G034082P06LogY ^ 2) = N3.frac (165510201455850544225) (4779287582458676838915169) := hBridge9.trans hBridge8
  have hInt11 : (109166526474890636820147749537516641331388415414589790175263715716833771809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4779287582458676838915169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (521738224401591212641456051329870460692194491824367281471423388871870024591009513111824706054670721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4533924687949999549495738494074822571281021647836242181390625 : Int) * (165510201455850544225 : Int) * (521738224401591212641456051329870460692194491824367281471423388871870024591009513111824706054670721 : Int) = (750410788488258739864119721023898409654348527407495232106798095331442573562890625 : Int) * 109166526474890636820147749537516641331388415414589790175263715716833771809 * 4779287582458676838915169 := rfl
  have hBridge15 : (q11EdgeS000G034082P06LogP3 * (q11EdgeS000G034082P06LogY ^ 2)) = N3.frac (750410788488258739864119721023898409654348527407495232106798095331442573562890625) (521738224401591212641456051329870460692194491824367281471423388871870024591009513111824706054670721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (521738224401591212641456051329870460692194491824367281471423388871870024591009513111824706054670721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (521738224401591212641456051329870460692194491824367281471423388871870024591009513111824706054670721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (750410788488258739864119721023898409654348527407495232106798095331442573562890625 : Int) * 521738224401591212641456051329870460692194491824367281471423388871870024591009513111824706054670721 = (750410788488258739864119721023898409654348527407495232106798095331442573562890625 : Int) * 521738224401591212641456051329870460692194491824367281471423388871870024591009513111824706054670721 := rfl
  have hBridge19 : (q11EdgeS000G034082P06LogP3 * (q11EdgeS000G034082P06LogY ^ 2)) = q11EdgeS000G034082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P06LogY ^ 2) 3 q11EdgeS000G034082P06LogP3 q11EdgeS000G034082P06LogP4 q11EdgeS000G034082P06LogP3_exact hBridge19
theorem q11EdgeS000G034082P06LogP5_exact : (q11EdgeS000G034082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G034082P06LogP5 := by
  have hBridge1 : q11EdgeS000G034082P06LogP5 = N3.frac (124200640777335356499601279304401028964770829567315315129071836124700827049382842397743913670400390625) (2493537017176563503127367273189952996276643630004404353775705067204068245629761196256076900244868871662757947854807147066849) := rfl
  have hBridge2 : q11EdgeS000G034082P06LogP4 = N3.frac (750410788488258739864119721023898409654348527407495232106798095331442573562890625) (521738224401591212641456051329870460692194491824367281471423388871870024591009513111824706054670721) := rfl
  have hBridge3 : q11EdgeS000G034082P06LogY = N3.frac (-12865076815) (2186158178737) := rfl
  have hInt4 : (2186158178737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186158178737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4779287582458676838915169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12865076815 : Int) * (-12865076815 : Int) * (4779287582458676838915169 : Int) = (165510201455850544225 : Int) * 2186158178737 * 2186158178737 := rfl
  have hBridge8 : (q11EdgeS000G034082P06LogY * q11EdgeS000G034082P06LogY) = N3.frac (165510201455850544225) (4779287582458676838915169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P06LogY ^ 2) = (q11EdgeS000G034082P06LogY * q11EdgeS000G034082P06LogY) := pow_two q11EdgeS000G034082P06LogY
  have hBridge10 : (q11EdgeS000G034082P06LogY ^ 2) = N3.frac (165510201455850544225) (4779287582458676838915169) := hBridge9.trans hBridge8
  have hInt11 : (521738224401591212641456051329870460692194491824367281471423388871870024591009513111824706054670721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4779287582458676838915169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2493537017176563503127367273189952996276643630004404353775705067204068245629761196256076900244868871662757947854807147066849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (750410788488258739864119721023898409654348527407495232106798095331442573562890625 : Int) * (165510201455850544225 : Int) * (2493537017176563503127367273189952996276643630004404353775705067204068245629761196256076900244868871662757947854807147066849 : Int) = (124200640777335356499601279304401028964770829567315315129071836124700827049382842397743913670400390625 : Int) * 521738224401591212641456051329870460692194491824367281471423388871870024591009513111824706054670721 * 4779287582458676838915169 := rfl
  have hBridge15 : (q11EdgeS000G034082P06LogP4 * (q11EdgeS000G034082P06LogY ^ 2)) = N3.frac (124200640777335356499601279304401028964770829567315315129071836124700827049382842397743913670400390625) (2493537017176563503127367273189952996276643630004404353775705067204068245629761196256076900244868871662757947854807147066849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2493537017176563503127367273189952996276643630004404353775705067204068245629761196256076900244868871662757947854807147066849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2493537017176563503127367273189952996276643630004404353775705067204068245629761196256076900244868871662757947854807147066849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (124200640777335356499601279304401028964770829567315315129071836124700827049382842397743913670400390625 : Int) * 2493537017176563503127367273189952996276643630004404353775705067204068245629761196256076900244868871662757947854807147066849 = (124200640777335356499601279304401028964770829567315315129071836124700827049382842397743913670400390625 : Int) * 2493537017176563503127367273189952996276643630004404353775705067204068245629761196256076900244868871662757947854807147066849 := rfl
  have hBridge19 : (q11EdgeS000G034082P06LogP4 * (q11EdgeS000G034082P06LogY ^ 2)) = q11EdgeS000G034082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P06LogY ^ 2) 4 q11EdgeS000G034082P06LogP4 q11EdgeS000G034082P06LogP5 q11EdgeS000G034082P06LogP4_exact hBridge19
theorem q11EdgeS000G034082P06LogP6_exact : (q11EdgeS000G034082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G034082P06LogP6 := by
  have hBridge1 : q11EdgeS000G034082P06LogP6 = N3.frac (20556473076002500790097713463206188654983480411863871848056428214203067566374478146970686755503583361655700965058837890625) (11917330502592998328687550186903066258993674531258225100419723830273653315705141209181879337855932272661806272553381355273585503265877275917483132481) := rfl
  have hBridge2 : q11EdgeS000G034082P06LogP5 = N3.frac (124200640777335356499601279304401028964770829567315315129071836124700827049382842397743913670400390625) (2493537017176563503127367273189952996276643630004404353775705067204068245629761196256076900244868871662757947854807147066849) := rfl
  have hBridge3 : q11EdgeS000G034082P06LogY = N3.frac (-12865076815) (2186158178737) := rfl
  have hInt4 : (2186158178737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186158178737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4779287582458676838915169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12865076815 : Int) * (-12865076815 : Int) * (4779287582458676838915169 : Int) = (165510201455850544225 : Int) * 2186158178737 * 2186158178737 := rfl
  have hBridge8 : (q11EdgeS000G034082P06LogY * q11EdgeS000G034082P06LogY) = N3.frac (165510201455850544225) (4779287582458676838915169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P06LogY ^ 2) = (q11EdgeS000G034082P06LogY * q11EdgeS000G034082P06LogY) := pow_two q11EdgeS000G034082P06LogY
  have hBridge10 : (q11EdgeS000G034082P06LogY ^ 2) = N3.frac (165510201455850544225) (4779287582458676838915169) := hBridge9.trans hBridge8
  have hInt11 : (2493537017176563503127367273189952996276643630004404353775705067204068245629761196256076900244868871662757947854807147066849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4779287582458676838915169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11917330502592998328687550186903066258993674531258225100419723830273653315705141209181879337855932272661806272553381355273585503265877275917483132481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (124200640777335356499601279304401028964770829567315315129071836124700827049382842397743913670400390625 : Int) * (165510201455850544225 : Int) * (11917330502592998328687550186903066258993674531258225100419723830273653315705141209181879337855932272661806272553381355273585503265877275917483132481 : Int) = (20556473076002500790097713463206188654983480411863871848056428214203067566374478146970686755503583361655700965058837890625 : Int) * 2493537017176563503127367273189952996276643630004404353775705067204068245629761196256076900244868871662757947854807147066849 * 4779287582458676838915169 := rfl
  have hBridge15 : (q11EdgeS000G034082P06LogP5 * (q11EdgeS000G034082P06LogY ^ 2)) = N3.frac (20556473076002500790097713463206188654983480411863871848056428214203067566374478146970686755503583361655700965058837890625) (11917330502592998328687550186903066258993674531258225100419723830273653315705141209181879337855932272661806272553381355273585503265877275917483132481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11917330502592998328687550186903066258993674531258225100419723830273653315705141209181879337855932272661806272553381355273585503265877275917483132481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11917330502592998328687550186903066258993674531258225100419723830273653315705141209181879337855932272661806272553381355273585503265877275917483132481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20556473076002500790097713463206188654983480411863871848056428214203067566374478146970686755503583361655700965058837890625 : Int) * 11917330502592998328687550186903066258993674531258225100419723830273653315705141209181879337855932272661806272553381355273585503265877275917483132481 = (20556473076002500790097713463206188654983480411863871848056428214203067566374478146970686755503583361655700965058837890625 : Int) * 11917330502592998328687550186903066258993674531258225100419723830273653315705141209181879337855932272661806272553381355273585503265877275917483132481 := rfl
  have hBridge19 : (q11EdgeS000G034082P06LogP5 * (q11EdgeS000G034082P06LogY ^ 2)) = q11EdgeS000G034082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P06LogY ^ 2) 5 q11EdgeS000G034082P06LogP5 q11EdgeS000G034082P06LogP6 q11EdgeS000G034082P06LogP5_exact hBridge19
def q11EdgeS000G034082P06LogPositive : QI := ⟨((374591225169 : Rat) / 549755813888), ((187295612585 : Rat) / 274877906944)⟩
theorem q11EdgeS000G034082P06LogPositive_exact : logPos q11EdgeS000G034082P06LogArgument q11EdgeS000G034082P06LogK = q11EdgeS000G034082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G034082P06LogArgument q11EdgeS000G034082P06LogK q11EdgeS000G034082P06LogDown q11EdgeS000G034082P06LogUp q11EdgeS000G034082P06LogY q11EdgeS000G034082P06LogH0 q11EdgeS000G034082P06LogP6 q11EdgeS000G034082P06LogPositive
    q11EdgeS000G034082P06LogDown_exact q11EdgeS000G034082P06LogUp_exact q11EdgeS000G034082P06LogY_exact q11EdgeS000G034082P06LogH0_exact q11EdgeS000G034082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082P06LogDown = N3.frac (1086646550961) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G034082P06LogUp = N3.frac (543323275481) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G034082P06LogY = N3.frac (-12865076815) (2186158178737) := rfl
  have hBridge7 : q11EdgeS000G034082P06LogH0 = N3.frac (1728041100860530549099706706746419797478468484999008545428702211294770691240630506056824081497883202789049971668671697472398332) (1728021152903358507667265520320637426419714035593052217166563611572419294221424509005461291869694128062291257863381352917326357) := rfl
  have hBridge8 : q11EdgeS000G034082P06LogP6 = N3.frac (20556473076002500790097713463206188654983480411863871848056428214203067566374478146970686755503583361655700965058837890625) (11917330502592998328687550186903066258993674531258225100419723830273653315705141209181879337855932272661806272553381355273585503265877275917483132481) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1086646550961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1086646550960 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G034082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2186158178737 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2186158178736 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-12865076815 : Int) * 1 < (0 : Int) * 2186158178737 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12865076814 rfl
  have hBridge16 : q11EdgeS000G034082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G034082P06LogY) = N3.frac (12865076815) (2186158178737) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-12865076815) (2186158178737))
  have hInt18 : (2186158178737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1728021152903358507667265520320637426419714035593052217166563611572419294221424509005461291869694128062291257863381352917326357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3777727576450217234892443440297161380416640882604463428771794511648017261036028353013113713020401700529921899177846608458229230350567071109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-12865076815 : Int) * (1728041100860530549099706706746419797478468484999008545428702211294770691240630506056824081497883202789049971668671697472398332 : Int) * (3777727576450217234892443440297161380416640882604463428771794511648017261036028353013113713020401700529921899177846608458229230350567071109 : Int) = (-22231381502047888115821855876263369420797240368068920135781671054067585550621359109453364563412087663779350126391035116998845883457872580 : Int) * 2186158178737 * 1728021152903358507667265520320637426419714035593052217166563611572419294221424509005461291869694128062291257863381352917326357 := rfl
  have hBridge22 : (q11EdgeS000G034082P06LogY * q11EdgeS000G034082P06LogH0) = N3.frac (-22231381502047888115821855876263369420797240368068920135781671054067585550621359109453364563412087663779350126391035116998845883457872580) (3777727576450217234892443440297161380416640882604463428771794511648017261036028353013113713020401700529921899177846608458229230350567071109) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3777727576450217234892443440297161380416640882604463428771794511648017261036028353013113713020401700529921899177846608458229230350567071109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3777727576450217234892443440297161380416640882604463428771794511648017261036028353013113713020401700529921899177846608458229230350567071109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-22231381502047888115821855876263369420797240368068920135781671054067585550621359109453364563412087663779350126391035116998845883457872580 : Int) * (3777727576450217234892443440297161380416640882604463428771794511648017261036028353013113713020401700529921899177846608458229230350567071109 : Int) = (-44462763004095776231643711752526738841594480736137840271563342108135171101242718218906729126824175327558700252782070233997691766915745160 : Int) * 1 * 3777727576450217234892443440297161380416640882604463428771794511648017261036028353013113713020401700529921899177846608458229230350567071109 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G034082P06LogY * q11EdgeS000G034082P06LogH0)) = N3.frac (-44462763004095776231643711752526738841594480736137840271563342108135171101242718218906729126824175327558700252782070233997691766915745160) (3777727576450217234892443440297161380416640882604463428771794511648017261036028353013113713020401700529921899177846608458229230350567071109) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2186158178737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11917330502592998328687550186903066258993674531258225100419723830273653315705141209181879337855932272661806272553381355273585503265877275917483132481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26053169546955606082211659616126291283122447459658823562584762383063567636977292784772463275030016395693555695946022814255914434183575830998319755601580648256497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12865076815 : Int) * (20556473076002500790097713463206188654983480411863871848056428214203067566374478146970686755503583361655700965058837890625 : Int) * (26053169546955606082211659616126291283122447459658823562584762383063567636977292784772463275030016395693555695946022814255914434183575830998319755601580648256497 : Int) = (264460605168251505796705275060007293229744008054676548648561957430255738250042772416316744662856723955456518498151580457523193359375 : Int) * 2186158178737 * 11917330502592998328687550186903066258993674531258225100419723830273653315705141209181879337855932272661806272553381355273585503265877275917483132481 := rfl
  have hBridge32 : ((-q11EdgeS000G034082P06LogY) * q11EdgeS000G034082P06LogP6) = N3.frac (264460605168251505796705275060007293229744008054676548648561957430255738250042772416316744662856723955456518498151580457523193359375) (26053169546955606082211659616126291283122447459658823562584762383063567636977292784772463275030016395693555695946022814255914434183575830998319755601580648256497) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2186158178737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2186158178737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4779287582458676838915169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-12865076815 : Int) * (-12865076815 : Int) * (4779287582458676838915169 : Int) = (165510201455850544225 : Int) * 2186158178737 * 2186158178737 := rfl
  have hBridge37 : (q11EdgeS000G034082P06LogY * q11EdgeS000G034082P06LogY) = N3.frac (165510201455850544225) (4779287582458676838915169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G034082P06LogY ^ 2) = (q11EdgeS000G034082P06LogY * q11EdgeS000G034082P06LogY) := pow_two q11EdgeS000G034082P06LogY
  have hBridge39 : (q11EdgeS000G034082P06LogY ^ 2) = N3.frac (165510201455850544225) (4779287582458676838915169) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4779287582458676838915169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4779287582458676838915169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4779287582458676838915169 - (165510201455850544225 : Int) * 1) * (4779287582458676838915169 : Int) = (4779122072257220988370944 : Int) * 1 * 4779287582458676838915169 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G034082P06LogY ^ 2)) = N3.frac (4779122072257220988370944) (4779287582458676838915169) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (26053169546955606082211659616126291283122447459658823562584762383063567636977292784772463275030016395693555695946022814255914434183575830998319755601580648256497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4779287582458676838915169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (26052267306764807240230852495855973953134854836271795770161710726667935180657537865160581071828960953691827543328761764478785925126507069181237012787999981699072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4779122072257220988370944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (264460605168251505796705275060007293229744008054676548648561957430255738250042772416316744662856723955456518498151580457523193359375 : Int) * 4779287582458676838915169 * (26052267306764807240230852495855973953134854836271795770161710726667935180657537865160581071828960953691827543328761764478785925126507069181237012787999981699072 : Int) = (264460605168251505796705275060007293229744008054676548648561957430255738250042772416316744662856723955456518498151580457523193359375 : Int) * 26053169546955606082211659616126291283122447459658823562584762383063567636977292784772463275030016395693555695946022814255914434183575830998319755601580648256497 * (4779122072257220988370944 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G034082P06LogY) * q11EdgeS000G034082P06LogP6) / ((1 : Rat) - (q11EdgeS000G034082P06LogY ^ 2))) = N3.frac (264460605168251505796705275060007293229744008054676548648561957430255738250042772416316744662856723955456518498151580457523193359375) (26052267306764807240230852495855973953134854836271795770161710726667935180657537865160581071828960953691827543328761764478785925126507069181237012787999981699072) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (26052267306764807240230852495855973953134854836271795770161710726667935180657537865160581071828960953691827543328761764478785925126507069181237012787999981699072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (13026133653382403620115426247927986976567427418135897885080855363333967590328768932580290535914480476845913771664380882239392962563253534590618506393999990849536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (264460605168251505796705275060007293229744008054676548648561957430255738250042772416316744662856723955456518498151580457523193359375 : Int) * (13026133653382403620115426247927986976567427418135897885080855363333967590328768932580290535914480476845913771664380882239392962563253534590618506393999990849536 : Int) = (264460605168251505796705275060007293229744008054676548648561957430255738250042772416316744662856723955456518498151580457523193359375 : Int) * 1 * 26052267306764807240230852495855973953134854836271795770161710726667935180657537865160581071828960953691827543328761764478785925126507069181237012787999981699072 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G034082P06LogY) * q11EdgeS000G034082P06LogP6) / ((1 : Rat) - (q11EdgeS000G034082P06LogY ^ 2)))) = N3.frac (264460605168251505796705275060007293229744008054676548648561957430255738250042772416316744662856723955456518498151580457523193359375) (13026133653382403620115426247927986976567427418135897885080855363333967590328768932580290535914480476845913771664380882239392962563253534590618506393999990849536) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G034082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G034082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G034082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G034082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((543323275481 : Int) * 1099511627776 - (1086646550961 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G034082P06LogUp - q11EdgeS000G034082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1086646550961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1086646550961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1086646550961 : Int) = (1 : Int) * 1099511627776 * (1086646550961 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G034082P06LogUp - q11EdgeS000G034082P06LogDown) / q11EdgeS000G034082P06LogDown) = N3.frac (1) (1086646550961) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (3777727576450217234892443440297161380416640882604463428771794511648017261036028353013113713020401700529921899177846608458229230350567071109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (13026133653382403620115426247927986976567427418135897885080855363333967590328768932580290535914480476845913771664380882239392962563253534590618506393999990849536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (3009036873931335236246663463271364991587075733589392411453677588930146513365945623426047113796244990151406081254471983797299774352111566490432874977013997886242816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-44462763004095776231643711752526738841594480736137840271563342108135171101242718218906729126824175327558700252782070233997691766915745160 : Int) * 13026133653382403620115426247927986976567427418135897885080855363333967590328768932580290535914480476845913771664380882239392962563253534590618506393999990849536 - (264460605168251505796705275060007293229744008054676548648561957430255738250042772416316744662856723955456518498151580457523193359375 : Int) * 3777727576450217234892443440297161380416640882604463428771794511648017261036028353013113713020401700529921899177846608458229230350567071109) * (3009036873931335236246663463271364991587075733589392411453677588930146513365945623426047113796244990151406081254471983797299774352111566490432874977013997886242816 : Int) = (-35415495344402651072706334468628392358447244311211809692093619378754104719426440269888557132452887466422854371996386460599063547237453570634472581954226374787465 : Int) * 3777727576450217234892443440297161380416640882604463428771794511648017261036028353013113713020401700529921899177846608458229230350567071109 * 13026133653382403620115426247927986976567427418135897885080855363333967590328768932580290535914480476845913771664380882239392962563253534590618506393999990849536 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G034082P06LogY * q11EdgeS000G034082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G034082P06LogY) * q11EdgeS000G034082P06LogP6) / ((1 : Rat) - (q11EdgeS000G034082P06LogY ^ 2))))) = N3.frac (-35415495344402651072706334468628392358447244311211809692093619378754104719426440269888557132452887466422854371996386460599063547237453570634472581954226374787465) (3009036873931335236246663463271364991587075733589392411453677588930146513365945623426047113796244990151406081254471983797299774352111566490432874977013997886242816) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G034082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (3009036873931335236246663463271364991587075733589392411453677588930146513365945623426047113796244990151406081254471983797299774352111566490432874977013997886242816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1434820591893832796214420062671358581346071116251655774809683603730271584208462535584472233675119872165396729113803855799341094184928687329498708237177847808000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-35415495344402651072706334468628392358447244311211809692093619378754104719426440269888557132452887466422854371996386460599063547237453570634472581954226374787465 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 3009036873931335236246663463271364991587075733589392411453677588930146513365945623426047113796244990151406081254471983797299774352111566490432874977013997886242816) * (1434820591893832796214420062671358581346071116251655774809683603730271584208462535584472233675119872165396729113803855799341094184928687329498708237177847808000000000000000000000 : Int) = (977654423724181158536408500470659538739305167256771822816537521304053039695291757615592997838329475783352973169067825004175055094672126076836091753695295348100988156705521379811 : Int) * 3009036873931335236246663463271364991587075733589392411453677588930146513365945623426047113796244990151406081254471983797299774352111566490432874977013997886242816 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G034082P06LogY * q11EdgeS000G034082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G034082P06LogY) * q11EdgeS000G034082P06LogP6) / ((1 : Rat) - (q11EdgeS000G034082P06LogY ^ 2))))) + ((q11EdgeS000G034082P06LogK : Rat) * L2.lo)) = N3.frac (977654423724181158536408500470659538739305167256771822816537521304053039695291757615592997838329475783352973169067825004175055094672126076836091753695295348100988156705521379811) (1434820591893832796214420062671358581346071116251655774809683603730271584208462535584472233675119872165396729113803855799341094184928687329498708237177847808000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (3777727576450217234892443440297161380416640882604463428771794511648017261036028353013113713020401700529921899177846608458229230350567071109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (13026133653382403620115426247927986976567427418135897885080855363333967590328768932580290535914480476845913771664380882239392962563253534590618506393999990849536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (3009036873931335236246663463271364991587075733589392411453677588930146513365945623426047113796244990151406081254471983797299774352111566490432874977013997886242816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-44462763004095776231643711752526738841594480736137840271563342108135171101242718218906729126824175327558700252782070233997691766915745160 : Int) * 13026133653382403620115426247927986976567427418135897885080855363333967590328768932580290535914480476845913771664380882239392962563253534590618506393999990849536 + (264460605168251505796705275060007293229744008054676548648561957430255738250042772416316744662856723955456518498151580457523193359375 : Int) * 3777727576450217234892443440297161380416640882604463428771794511648017261036028353013113713020401700529921899177846608458229230350567071109) * (3009036873931335236246663463271364991587075733589392411453677588930146513365945623426047113796244990151406081254471983797299774352111566490432874977013997886242816 : Int) = (-35415495344402651072706334346447592770715048633133972614370249906612372998165874794252932799674736394903093515658050426359257079816542024488442410578511042756215 : Int) * 3777727576450217234892443440297161380416640882604463428771794511648017261036028353013113713020401700529921899177846608458229230350567071109 * 13026133653382403620115426247927986976567427418135897885080855363333967590328768932580290535914480476845913771664380882239392962563253534590618506393999990849536 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G034082P06LogY * q11EdgeS000G034082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G034082P06LogY) * q11EdgeS000G034082P06LogP6) / ((1 : Rat) - (q11EdgeS000G034082P06LogY ^ 2))))) = N3.frac (-35415495344402651072706334346447592770715048633133972614370249906612372998165874794252932799674736394903093515658050426359257079816542024488442410578511042756215) (3009036873931335236246663463271364991587075733589392411453677588930146513365945623426047113796244990151406081254471983797299774352111566490432874977013997886242816) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (3009036873931335236246663463271364991587075733589392411453677588930146513365945623426047113796244990151406081254471983797299774352111566490432874977013997886242816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1086646550961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (3009036873931335236246663463271364991587075733589392411453677588930146513365945623426047113796244990151406081254471983797299774352111566490432874977013997886242816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-35415495344402651072706334346447592770715048633133972614370249906612372998165874794252932799674736394903093515658050426359257079816542024488442410578511042756215 : Int) * 1086646550961 + (1 : Int) * 3009036873931335236246663463271364991587075733589392411453677588930146513365945623426047113796244990151406081254471983797299774352111566490432874977013997886242816) * (3009036873931335236246663463271364991587075733589392411453677588930146513365945623426047113796244990151406081254471983797299774352111566490432874977013997886242816 : Int) = (-35415495341633547474788293122603992616499618378111263290429941301991080987540078493556487043272378386318260716160015153586468092760309657311578634925363488407159 : Int) * 3009036873931335236246663463271364991587075733589392411453677588930146513365945623426047113796244990151406081254471983797299774352111566490432874977013997886242816 * 1086646550961 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G034082P06LogY * q11EdgeS000G034082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G034082P06LogY) * q11EdgeS000G034082P06LogP6) / ((1 : Rat) - (q11EdgeS000G034082P06LogY ^ 2))))) + ((q11EdgeS000G034082P06LogUp - q11EdgeS000G034082P06LogDown) / q11EdgeS000G034082P06LogDown)) = N3.frac (-35415495341633547474788293122603992616499618378111263290429941301991080987540078493556487043272378386318260716160015153586468092760309657311578634925363488407159) (3009036873931335236246663463271364991587075733589392411453677588930146513365945623426047113796244990151406081254471983797299774352111566490432874977013997886242816) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G034082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (3009036873931335236246663463271364991587075733589392411453677588930146513365945623426047113796244990151406081254471983797299774352111566490432874977013997886242816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1434820591893832796214420062671358581346071116251655774809683603730271584208462535584472233675119872165396729113803855799341094184928687329498708237177847808000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-35415495341633547474788293122603992616499618378111263290429941301991080987540078493556487043272378386318260716160015153586468092760309657311578634925363488407159 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 3009036873931335236246663463271364991587075733589392411453677588930146513365945623426047113796244990151406081254471983797299774352111566490432874977013997886242816) * (1434820591893832796214420062671358581346071116251655774809683603730271584208462535584472233675119872165396729113803855799341094184928687329498708237177847808000000000000000000000 : Int) = (977654423725501570028244608783245243055537032851813055589961075634093216155243177143248702623937030554552505091233035869750846232239463063911989791310582391133986658949046883869 : Int) * 3009036873931335236246663463271364991587075733589392411453677588930146513365945623426047113796244990151406081254471983797299774352111566490432874977013997886242816 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G034082P06LogY * q11EdgeS000G034082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G034082P06LogY) * q11EdgeS000G034082P06LogP6) / ((1 : Rat) - (q11EdgeS000G034082P06LogY ^ 2))))) + ((q11EdgeS000G034082P06LogUp - q11EdgeS000G034082P06LogDown) / q11EdgeS000G034082P06LogDown)) + ((q11EdgeS000G034082P06LogK : Rat) * L2.hi)) = N3.frac (977654423725501570028244608783245243055537032851813055589961075634093216155243177143248702623937030554552505091233035869750846232239463063911989791310582391133986658949046883869) (1434820591893832796214420062671358581346071116251655774809683603730271584208462535584472233675119872165396729113803855799341094184928687329498708237177847808000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1434820591893832796214420062671358581346071116251655774809683603730271584208462535584472233675119872165396729113803855799341094184928687329498708237177847808000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (749182450338 : Int) * 1434820591893832796214420062671358581346071116251655774809683603730271584208462535584472233675119872165396729113803855799341094184928687329498708237177847808000000000000000000000 ≤ (977654423724181158536408500470659538739305167256771822816537521304053039695291757615592997838329475783352973169067825004175055094672126076836091753695295348100988156705521379811 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 940503456690595111622183583261698119078796242395129208052573218101914854309274523478866348405956720921021575225656235874514244453052265716960160612915879509385581802762153230336 rfl
  have hInt115 : (977654423724181158536408500470659538739305167256771822816537521304053039695291757615592997838329475783352973169067825004175055094672126076836091753695295348100988156705521379811 : Int) * 1099511627776 < ((749182450338 : Int)+1) * 1434820591893832796214420062671358581346071116251655774809683603730271584208462535584472233675119872165396729113803855799341094184928687329498708237177847808000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 494317135203237684592236479409660462267274873856526566757110385628356729899188012105605885269163151244375153888147619924826849731876421612538547624261968298614418197237846769663 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G034082P06LogY * q11EdgeS000G034082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G034082P06LogY) * q11EdgeS000G034082P06LogP6) / ((1 : Rat) - (q11EdgeS000G034082P06LogY ^ 2))))) + ((q11EdgeS000G034082P06LogK : Rat) * L2.lo))) = N3.frac (749182450338) 1099511627776 := root129_rdn_cert (749182450338 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1434820591893832796214420062671358581346071116251655774809683603730271584208462535584472233675119872165396729113803855799341094184928687329498708237177847808000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((749182450340 : Int)-1) * 1434820591893832796214420062671358581346071116251655774809683603730271584208462535584472233675119872165396729113803855799341094184928687329498708237177847808000000000000000000000 < (977654423725501570028244608783245243055537032851813055589961075634093216155243177143248702623937030554552505091233035869750846232239463063911989791310582391133986658949046883869 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 957490653519618301191915900837867136777761806688124646964937169331105828835409006010269758335509436584769979319372417240830585737475704182849786322431974985334296726544626745343 rfl
  have hInt119 : (977654423725501570028244608783245243055537032851813055589961075634093216155243177143248702623937030554552505091233035869750846232239463063911989791310582391133986658949046883869 : Int) * 1099511627776 ≤ (749182450340 : Int) * 1434820591893832796214420062671358581346071116251655774809683603730271584208462535584472233675119872165396729113803855799341094184928687329498708237177847808000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 477329938374214495022504161833491444568309309563531127844746434399165755373053529574202475339610435580626749794431438558510508447452983146648921914745872822665703273455373254656 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G034082P06LogY * q11EdgeS000G034082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G034082P06LogY) * q11EdgeS000G034082P06LogP6) / ((1 : Rat) - (q11EdgeS000G034082P06LogY ^ 2))))) + ((q11EdgeS000G034082P06LogUp - q11EdgeS000G034082P06LogDown) / q11EdgeS000G034082P06LogDown)) + ((q11EdgeS000G034082P06LogK : Rat) * L2.hi))) = N3.frac (749182450340) 1099511627776 := root129_rup_cert (749182450340 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G034082P06LogPositive.lo = N3.frac (374591225169) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G034082P06LogPositive.hi = N3.frac (187295612585) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (749182450338 : Int) * 549755813888 = (374591225169 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G034082P06LogY * q11EdgeS000G034082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G034082P06LogY) * q11EdgeS000G034082P06LogP6) / ((1 : Rat) - (q11EdgeS000G034082P06LogY ^ 2))))) + ((q11EdgeS000G034082P06LogK : Rat) * L2.lo))) = q11EdgeS000G034082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (749182450340 : Int) * 274877906944 = (187295612585 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G034082P06LogY * q11EdgeS000G034082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G034082P06LogY) * q11EdgeS000G034082P06LogP6) / ((1 : Rat) - (q11EdgeS000G034082P06LogY ^ 2))))) + ((q11EdgeS000G034082P06LogUp - q11EdgeS000G034082P06LogDown) / q11EdgeS000G034082P06LogDown)) + ((q11EdgeS000G034082P06LogK : Rat) * L2.hi))) = q11EdgeS000G034082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G034082P06LogValue : QI := ⟨((374591225169 : Rat) / 549755813888), ((187295612585 : Rat) / 274877906944)⟩
theorem q11EdgeS000G034082P06LogValue_exact : logI q11EdgeS000G034082P06LogArgument = q11EdgeS000G034082P06LogValue := by
  refine q11LogI082_exact q11EdgeS000G034082P06LogArgument q11EdgeS000G034082P06LogK q11EdgeS000G034082P06LogPositive q11EdgeS000G034082P06LogValue q11EdgeS000G034082P06LogK_exact q11EdgeS000G034082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082P06LogArgument = N3.frac (3092763791906004007916610621120313346957041) (1564689893027194140345171817223076025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1564689893027194140345171817223076025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1564689893027194140345171817223076024999999 rfl
  have hInt7 : (0 : Int) * 1564689893027194140345171817223076025000000 < (3092763791906004007916610621120313346957041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3092763791906004007916610621120313346957040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G034082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G034082P06LogPositive.lo = N3.frac (374591225169) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G034082P06LogPositive.hi = N3.frac (187295612585) (274877906944) := rfl
  have hBridge11 : q11EdgeS000G034082P06LogValue.lo = N3.frac (374591225169) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G034082P06LogValue.hi = N3.frac (187295612585) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (374591225169 : Int) * 549755813888 = (374591225169 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G034082P06LogPositive.lo = q11EdgeS000G034082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (187295612585 : Int) * 274877906944 = (187295612585 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS000G034082P06LogPositive.hi = q11EdgeS000G034082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G034082P06AtanMagnitude : Rat := ((1756992826788741087321 : Rat) / 75762777925000000000)
def q11EdgeS000G034082P06AtanReduced : Rat := ((75762777925000000000 : Rat) / 1756992826788741087321)
def q11EdgeS000G034082P06AtanRatio : Rat := ((75762777925000000000 : Rat) / 1756992826788741087321)
def q11EdgeS000G034082P06AtanDown : Rat := ((23705860949 : Rat) / 549755813888)
def q11EdgeS000G034082P06AtanUp : Rat := ((47411721899 : Rat) / 1099511627776)
def q11EdgeS000G034082P06AtanIndex : Nat := 0
theorem q11EdgeS000G034082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G034082P06AtanArgument = q11EdgeS000G034082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS000G034082P06AtanArgument = N3.frac (1756992826788741087321) (75762777925000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (75762777925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75762777924999999999 rfl
  have hInt5 : (0 : Int) * 75762777925000000000 ≤ (1756992826788741087321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1756992826788741087321 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G034082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G034082P06AtanMagnitude = N3.frac (1756992826788741087321) (75762777925000000000) := rfl
  have hInt8 : (75762777925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (75762777925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1756992826788741087321 : Int) * 75762777925000000000 = (1756992826788741087321 : Int) * 75762777925000000000 := rfl
  have hBridge11 : q11EdgeS000G034082P06AtanArgument = q11EdgeS000G034082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G034082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS000G034082P06AtanMagnitude = q11EdgeS000G034082P06AtanReduced := by
  have hBridge1 : q11EdgeS000G034082P06AtanMagnitude = N3.frac (1756992826788741087321) (75762777925000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (75762777925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75762777924999999999 rfl
  have hInt5 : (1 : Int) * 75762777925000000000 < (1756992826788741087321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1681230048863741087320 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G034082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (75762777925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1756992826788741087321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1756992826788741087321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 75762777925000000000 * (1756992826788741087321 : Int) = (75762777925000000000 : Int) * 1 * (1756992826788741087321 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G034082P06AtanMagnitude) = N3.frac (75762777925000000000) (1756992826788741087321) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G034082P06AtanReduced = N3.frac (75762777925000000000) (1756992826788741087321) := rfl
  have hInt14 : (1756992826788741087321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1756992826788741087321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (75762777925000000000 : Int) * 1756992826788741087321 = (75762777925000000000 : Int) * 1756992826788741087321 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G034082P06AtanMagnitude) = q11EdgeS000G034082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G034082P06AtanIndex_exact : atIdx q11EdgeS000G034082P06AtanReduced = q11EdgeS000G034082P06AtanIndex := by
  have hBridge1 : q11EdgeS000G034082P06AtanReduced = N3.frac (75762777925000000000) (1756992826788741087321) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1756992826788741087321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1756992826788741087320 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (75762777925000000000 : Int) * 8 < (1 : Int) * 1756992826788741087321 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1150890603388741087320 rfl
  have hBridge13 : q11EdgeS000G034082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G034082P06AtanIndex]
theorem q11EdgeS000G034082P06AtanRatio_exact : (q11EdgeS000G034082P06AtanReduced - (q11EdgeS000G034082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS000G034082P06AtanReduced * ((q11EdgeS000G034082P06AtanIndex : Rat) / 4)) = q11EdgeS000G034082P06AtanRatio := by
  have hBridge1 : q11EdgeS000G034082P06AtanReduced = N3.frac (75762777925000000000) (1756992826788741087321) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G034082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G034082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G034082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G034082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1756992826788741087321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1756992826788741087321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((75762777925000000000 : Int) * 1 - (0 : Int) * 1756992826788741087321) * (1756992826788741087321 : Int) = (75762777925000000000 : Int) * 1756992826788741087321 * 1 := rfl
  have hBridge16 : (q11EdgeS000G034082P06AtanReduced - ((q11EdgeS000G034082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (75762777925000000000) (1756992826788741087321) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1756992826788741087321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (75762777925000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1756992826788741087321 * 1 := rfl
  have hBridge22 : (q11EdgeS000G034082P06AtanReduced * ((q11EdgeS000G034082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G034082P06AtanReduced * ((q11EdgeS000G034082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1756992826788741087321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1756992826788741087321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (75762777925000000000 : Int) * 1 * (1756992826788741087321 : Int) = (75762777925000000000 : Int) * 1756992826788741087321 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G034082P06AtanReduced - ((q11EdgeS000G034082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G034082P06AtanReduced * ((q11EdgeS000G034082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (75762777925000000000) (1756992826788741087321) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G034082P06AtanRatio = N3.frac (75762777925000000000) (1756992826788741087321) := rfl
  have hInt35 : (1756992826788741087321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1756992826788741087321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (75762777925000000000 : Int) * 1756992826788741087321 = (75762777925000000000 : Int) * 1756992826788741087321 := rfl
  have hBridge38 : ((q11EdgeS000G034082P06AtanReduced - ((q11EdgeS000G034082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G034082P06AtanReduced * ((q11EdgeS000G034082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G034082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G034082P06AtanDown_exact : rdn q11EdgeS000G034082P06AtanRatio = q11EdgeS000G034082P06AtanDown := by
  have hBridge1 : q11EdgeS000G034082P06AtanRatio = N3.frac (75762777925000000000) (1756992826788741087321) := rfl
  have hInt2 : 0 < (1756992826788741087321 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (47411721898 : Int) * 1756992826788741087321 ≤ (75762777925000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 659672815210614144742 rfl
  have hInt4 : (75762777925000000000 : Int) * 1099511627776 < ((47411721898 : Int)+1) * 1756992826788741087321 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1097320011578126942578 rfl
  have hBridge5 : (rdn q11EdgeS000G034082P06AtanRatio) = N3.frac (47411721898) 1099511627776 := root129_rdn_cert (47411721898 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G034082P06AtanDown = N3.frac (23705860949) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (47411721898 : Int) * 549755813888 = (23705860949 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G034082P06AtanRatio) = q11EdgeS000G034082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G034082P06AtanUp_exact : rup q11EdgeS000G034082P06AtanRatio = q11EdgeS000G034082P06AtanUp := by
  have hBridge1 : q11EdgeS000G034082P06AtanRatio = N3.frac (75762777925000000000) (1756992826788741087321) := rfl
  have hInt2 : 0 < (1756992826788741087321 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((47411721899 : Int)-1) * 1756992826788741087321 < (75762777925000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 659672815210614144741 rfl
  have hInt4 : (75762777925000000000 : Int) * 1099511627776 ≤ (47411721899 : Int) * 1756992826788741087321 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1097320011578126942579 rfl
  have hBridge5 : (rup q11EdgeS000G034082P06AtanRatio) = N3.frac (47411721899) 1099511627776 := root129_rup_cert (47411721899 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G034082P06AtanUp = N3.frac (47411721899) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (47411721899 : Int) * 1099511627776 = (47411721899 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G034082P06AtanRatio) = q11EdgeS000G034082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G034082P06AtanH0 : Rat := ((8732379259223971170425862807806800484159507167193368830872580738127442820004006039735974859713565561680837650068560375997 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS000G034082P06AtanH1 : Rat := ((9626235651458605265031513963719173974320437827542512921682356959149236597449821130725765575382363 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS000G034082P06AtanH2 : Rat := ((19106268072210154435662165186915613449277023382797897760216016952071738317 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS000G034082P06AtanH3 : Rat := ((9029983261244672108371417718348890421067240778639 : Rat) / (693 * 2 ^ 156))
def q11EdgeS000G034082P06AtanH4 : Rat := ((3319488293350230321816575 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G034082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G034082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G034082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G034082P06AtanP1 : Rat := ((561967843333323180601 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G034082P06AtanP2 : Rat := ((315807856940706466759591170011966862721201 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G034082P06AtanP3 : Rat := ((177473860272687471355300522341707112841734162253489255234621801 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G034082P06AtanP4 : Rat := ((99734602505481721670292166279335305388561422949397018482728108593728070202654882401 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G034082P06AtanP5 : Rat := ((56047639475711813726084076868606608160118543940150288288713256417656443280304898816351371079222939503001 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G034082P06AtanP6 : Rat := ((31496971080089396304487687354145843501872943761324212352768218632877282544090109298850615789991216622734760139543899504483601 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G034082P06AtanH6_exact : hsum (-q11EdgeS000G034082P06AtanDown ^ 2) 6 0 = q11EdgeS000G034082P06AtanH6 := by
  have hBridge1 : q11EdgeS000G034082P06AtanDown = N3.frac (23705860949) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23705860949 : Int) * (23705860949 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (561967843333323180601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G034082P06AtanDown * q11EdgeS000G034082P06AtanDown) = N3.frac (561967843333323180601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P06AtanDown ^ 2) = (q11EdgeS000G034082P06AtanDown * q11EdgeS000G034082P06AtanDown) := pow_two q11EdgeS000G034082P06AtanDown
  have hBridge8 : (q11EdgeS000G034082P06AtanDown ^ 2) = N3.frac (561967843333323180601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082P06AtanDown ^ 2)) = N3.frac (-561967843333323180601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (561967843333323180601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G034082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G034082P06AtanH5_exact : hsum (-q11EdgeS000G034082P06AtanDown ^ 2) 5 1 = q11EdgeS000G034082P06AtanH5 := by
  have hBridge1 : q11EdgeS000G034082P06AtanDown = N3.frac (23705860949) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23705860949 : Int) * (23705860949 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (561967843333323180601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G034082P06AtanDown * q11EdgeS000G034082P06AtanDown) = N3.frac (561967843333323180601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P06AtanDown ^ 2) = (q11EdgeS000G034082P06AtanDown * q11EdgeS000G034082P06AtanDown) := pow_two q11EdgeS000G034082P06AtanDown
  have hBridge8 : (q11EdgeS000G034082P06AtanDown ^ 2) = N3.frac (561967843333323180601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082P06AtanDown ^ 2)) = N3.frac (-561967843333323180601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (561967843333323180601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G034082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-561967843333323180601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G034082P06AtanDown ^ 2)) * q11EdgeS000G034082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G034082P06AtanDown ^ 2)) * q11EdgeS000G034082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G034082P06AtanDown ^ 2)) * q11EdgeS000G034082P06AtanH6)) = q11EdgeS000G034082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G034082P06AtanDown ^ 2) 5 0 q11EdgeS000G034082P06AtanH6 q11EdgeS000G034082P06AtanH5 q11EdgeS000G034082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_97a55a82a9a18514 : q11EdgeS000G034082P06AtanH4 = N3.frac (3319488293350230321816575) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G034082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P06AtanH4_exact : hsum (-q11EdgeS000G034082P06AtanDown ^ 2) 4 2 = q11EdgeS000G034082P06AtanH4 := by
  have hBridge1 : q11EdgeS000G034082P06AtanDown = N3.frac (23705860949) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23705860949 : Int) * (23705860949 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (561967843333323180601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G034082P06AtanDown * q11EdgeS000G034082P06AtanDown) = N3.frac (561967843333323180601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P06AtanDown ^ 2) = (q11EdgeS000G034082P06AtanDown * q11EdgeS000G034082P06AtanDown) := pow_two q11EdgeS000G034082P06AtanDown
  have hBridge8 : (q11EdgeS000G034082P06AtanDown ^ 2) = N3.frac (561967843333323180601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082P06AtanDown ^ 2)) = N3.frac (-561967843333323180601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (561967843333323180601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082P06AtanH4 = N3.frac (3319488293350230321816575) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_97a55a82a9a18514
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G034082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-561967843333323180601 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-561967843333323180601 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G034082P06AtanDown ^ 2)) * q11EdgeS000G034082P06AtanH5) = N3.frac (-561967843333323180601) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-561967843333323180601 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3319488293350230321816575 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G034082P06AtanDown ^ 2)) * q11EdgeS000G034082P06AtanH5)) = N3.frac (3319488293350230321816575) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3319488293350230321816575 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3319488293350230321816575 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G034082P06AtanDown ^ 2)) * q11EdgeS000G034082P06AtanH5)) = q11EdgeS000G034082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G034082P06AtanDown ^ 2) 4 1 q11EdgeS000G034082P06AtanH5 q11EdgeS000G034082P06AtanH4 q11EdgeS000G034082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6ba213e8f23864ed : q11EdgeS000G034082P06AtanH3 = N3.frac (9029983261244672108371417718348890421067240778639) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G034082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P06AtanH3_exact : hsum (-q11EdgeS000G034082P06AtanDown ^ 2) 3 3 = q11EdgeS000G034082P06AtanH3 := by
  have hBridge1 : q11EdgeS000G034082P06AtanDown = N3.frac (23705860949) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23705860949 : Int) * (23705860949 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (561967843333323180601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G034082P06AtanDown * q11EdgeS000G034082P06AtanDown) = N3.frac (561967843333323180601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P06AtanDown ^ 2) = (q11EdgeS000G034082P06AtanDown * q11EdgeS000G034082P06AtanDown) := pow_two q11EdgeS000G034082P06AtanDown
  have hBridge8 : (q11EdgeS000G034082P06AtanDown ^ 2) = N3.frac (561967843333323180601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082P06AtanDown ^ 2)) = N3.frac (-561967843333323180601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (561967843333323180601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082P06AtanH3 = N3.frac (9029983261244672108371417718348890421067240778639) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6ba213e8f23864ed
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G034082P06AtanH4 = N3.frac (3319488293350230321816575) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_97a55a82a9a18514
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-561967843333323180601 : Int) * (3319488293350230321816575 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-1865445677184242573411740583301537579120261575 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G034082P06AtanDown ^ 2)) * q11EdgeS000G034082P06AtanH4) = N3.frac (-1865445677184242573411740583301537579120261575) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-1865445677184242573411740583301537579120261575 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9029983261244672108371417718348890421067240778639 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G034082P06AtanDown ^ 2)) * q11EdgeS000G034082P06AtanH4)) = N3.frac (9029983261244672108371417718348890421067240778639) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9029983261244672108371417718348890421067240778639 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9029983261244672108371417718348890421067240778639 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G034082P06AtanDown ^ 2)) * q11EdgeS000G034082P06AtanH4)) = q11EdgeS000G034082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G034082P06AtanDown ^ 2) 3 2 q11EdgeS000G034082P06AtanH4 q11EdgeS000G034082P06AtanH3 q11EdgeS000G034082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4e2a5a8c01261221 : q11EdgeS000G034082P06AtanH2 = N3.frac (19106268072210154435662165186915613449277023382797897760216016952071738317) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G034082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P06AtanH2_exact : hsum (-q11EdgeS000G034082P06AtanDown ^ 2) 2 4 = q11EdgeS000G034082P06AtanH2 := by
  have hBridge1 : q11EdgeS000G034082P06AtanDown = N3.frac (23705860949) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23705860949 : Int) * (23705860949 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (561967843333323180601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G034082P06AtanDown * q11EdgeS000G034082P06AtanDown) = N3.frac (561967843333323180601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P06AtanDown ^ 2) = (q11EdgeS000G034082P06AtanDown * q11EdgeS000G034082P06AtanDown) := pow_two q11EdgeS000G034082P06AtanDown
  have hBridge8 : (q11EdgeS000G034082P06AtanDown ^ 2) = N3.frac (561967843333323180601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082P06AtanDown ^ 2)) = N3.frac (-561967843333323180601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (561967843333323180601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082P06AtanH2 = N3.frac (19106268072210154435662165186915613449277023382797897760216016952071738317) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_4e2a5a8c01261221
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G034082P06AtanH3 = N3.frac (9029983261244672108371417718348890421067240778639) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6ba213e8f23864ed
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-561967843333323180601 : Int) * (9029983261244672108371417718348890421067240778639 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-5074560218657676621395612663260220983490137611682754138900039259982039 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G034082P06AtanDown ^ 2)) * q11EdgeS000G034082P06AtanH3) = N3.frac (-5074560218657676621395612663260220983490137611682754138900039259982039) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-5074560218657676621395612663260220983490137611682754138900039259982039 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19106268072210154435662165186915613449277023382797897760216016952071738317 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G034082P06AtanDown ^ 2)) * q11EdgeS000G034082P06AtanH3)) = N3.frac (19106268072210154435662165186915613449277023382797897760216016952071738317) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19106268072210154435662165186915613449277023382797897760216016952071738317 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19106268072210154435662165186915613449277023382797897760216016952071738317 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G034082P06AtanDown ^ 2)) * q11EdgeS000G034082P06AtanH3)) = q11EdgeS000G034082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G034082P06AtanDown ^ 2) 2 3 q11EdgeS000G034082P06AtanH3 q11EdgeS000G034082P06AtanH2 q11EdgeS000G034082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e2c2d53a83de8272 : q11EdgeS000G034082P06AtanH1 = N3.frac (9626235651458605265031513963719173974320437827542512921682356959149236597449821130725765575382363) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G034082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P06AtanH1_exact : hsum (-q11EdgeS000G034082P06AtanDown ^ 2) 1 5 = q11EdgeS000G034082P06AtanH1 := by
  have hBridge1 : q11EdgeS000G034082P06AtanDown = N3.frac (23705860949) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23705860949 : Int) * (23705860949 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (561967843333323180601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G034082P06AtanDown * q11EdgeS000G034082P06AtanDown) = N3.frac (561967843333323180601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P06AtanDown ^ 2) = (q11EdgeS000G034082P06AtanDown * q11EdgeS000G034082P06AtanDown) := pow_two q11EdgeS000G034082P06AtanDown
  have hBridge8 : (q11EdgeS000G034082P06AtanDown ^ 2) = N3.frac (561967843333323180601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082P06AtanDown ^ 2)) = N3.frac (-561967843333323180601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (561967843333323180601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082P06AtanH1 = N3.frac (9626235651458605265031513963719173974320437827542512921682356959149236597449821130725765575382363) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e2c2d53a83de8272
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G034082P06AtanH2 = N3.frac (19106268072210154435662165186915613449277023382797897760216016952071738317) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_4e2a5a8c01261221
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-561967843333323180601 : Int) * (19106268072210154435662165186915613449277023382797897760216016952071738317 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-10737108262688270774150374662984980234732966683791567727147169892418805974553225823145402788517 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G034082P06AtanDown ^ 2)) * q11EdgeS000G034082P06AtanH2) = N3.frac (-10737108262688270774150374662984980234732966683791567727147169892418805974553225823145402788517) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-10737108262688270774150374662984980234732966683791567727147169892418805974553225823145402788517 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9626235651458605265031513963719173974320437827542512921682356959149236597449821130725765575382363 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G034082P06AtanDown ^ 2)) * q11EdgeS000G034082P06AtanH2)) = N3.frac (9626235651458605265031513963719173974320437827542512921682356959149236597449821130725765575382363) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9626235651458605265031513963719173974320437827542512921682356959149236597449821130725765575382363 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9626235651458605265031513963719173974320437827542512921682356959149236597449821130725765575382363 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G034082P06AtanDown ^ 2)) * q11EdgeS000G034082P06AtanH2)) = q11EdgeS000G034082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G034082P06AtanDown ^ 2) 1 4 q11EdgeS000G034082P06AtanH2 q11EdgeS000G034082P06AtanH1 q11EdgeS000G034082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e71371c1690ef9e0 : q11EdgeS000G034082P06AtanH0 = N3.frac (8732379259223971170425862807806800484159507167193368830872580738127442820004006039735974859713565561680837650068560375997) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G034082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P06AtanH0_exact : hsum (-q11EdgeS000G034082P06AtanDown ^ 2) 0 6 = q11EdgeS000G034082P06AtanH0 := by
  have hBridge1 : q11EdgeS000G034082P06AtanDown = N3.frac (23705860949) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23705860949 : Int) * (23705860949 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (561967843333323180601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G034082P06AtanDown * q11EdgeS000G034082P06AtanDown) = N3.frac (561967843333323180601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P06AtanDown ^ 2) = (q11EdgeS000G034082P06AtanDown * q11EdgeS000G034082P06AtanDown) := pow_two q11EdgeS000G034082P06AtanDown
  have hBridge8 : (q11EdgeS000G034082P06AtanDown ^ 2) = N3.frac (561967843333323180601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082P06AtanDown ^ 2)) = N3.frac (-561967843333323180601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (561967843333323180601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082P06AtanH0 = N3.frac (8732379259223971170425862807806800484159507167193368830872580738127442820004006039735974859713565561680837650068560375997) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e71371c1690ef9e0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G034082P06AtanH1 = N3.frac (9626235651458605265031513963719173974320437827542512921682356959149236597449821130725765575382363) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e2c2d53a83de8272
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-561967843333323180601 : Int) * (9626235651458605265031513963719173974320437827542512921682356959149236597449821130725765575382363 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-5409634888468539689137124801047313254975813425048622211632807198088440043215385451252824969713330824440173061879140163 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G034082P06AtanDown ^ 2)) * q11EdgeS000G034082P06AtanH1) = N3.frac (-5409634888468539689137124801047313254975813425048622211632807198088440043215385451252824969713330824440173061879140163) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-5409634888468539689137124801047313254975813425048622211632807198088440043215385451252824969713330824440173061879140163 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8732379259223971170425862807806800484159507167193368830872580738127442820004006039735974859713565561680837650068560375997 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G034082P06AtanDown ^ 2)) * q11EdgeS000G034082P06AtanH1)) = N3.frac (8732379259223971170425862807806800484159507167193368830872580738127442820004006039735974859713565561680837650068560375997) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8732379259223971170425862807806800484159507167193368830872580738127442820004006039735974859713565561680837650068560375997 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8732379259223971170425862807806800484159507167193368830872580738127442820004006039735974859713565561680837650068560375997 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G034082P06AtanDown ^ 2)) * q11EdgeS000G034082P06AtanH1)) = q11EdgeS000G034082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G034082P06AtanDown ^ 2) 0 5 q11EdgeS000G034082P06AtanH1 q11EdgeS000G034082P06AtanH0 q11EdgeS000G034082P06AtanH1_exact hBridge33
theorem q11EdgeS000G034082P06AtanP0_exact : (q11EdgeS000G034082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G034082P06AtanP0 := by
  have hBridge1 : q11EdgeS000G034082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G034082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a9e2a44a7830f27e : q11EdgeS000G034082P06AtanP1 = N3.frac (561967843333323180601) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G034082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P06AtanP1_exact : (q11EdgeS000G034082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G034082P06AtanP1 := by
  have hBridge1 : q11EdgeS000G034082P06AtanP1 = N3.frac (561967843333323180601) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a9e2a44a7830f27e
  have hBridge2 : q11EdgeS000G034082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G034082P06AtanDown = N3.frac (23705860949) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23705860949 : Int) * (23705860949 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (561967843333323180601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G034082P06AtanDown * q11EdgeS000G034082P06AtanDown) = N3.frac (561967843333323180601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P06AtanDown ^ 2) = (q11EdgeS000G034082P06AtanDown * q11EdgeS000G034082P06AtanDown) := pow_two q11EdgeS000G034082P06AtanDown
  have hBridge10 : (q11EdgeS000G034082P06AtanDown ^ 2) = N3.frac (561967843333323180601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (561967843333323180601 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (561967843333323180601 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082P06AtanP0 * (q11EdgeS000G034082P06AtanDown ^ 2)) = N3.frac (561967843333323180601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (561967843333323180601 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (561967843333323180601 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G034082P06AtanP0 * (q11EdgeS000G034082P06AtanDown ^ 2)) = q11EdgeS000G034082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P06AtanDown ^ 2) 0 q11EdgeS000G034082P06AtanP0 q11EdgeS000G034082P06AtanP1 q11EdgeS000G034082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9d95da92ff53a183 : q11EdgeS000G034082P06AtanP2 = N3.frac (315807856940706466759591170011966862721201) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G034082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P06AtanP2_exact : (q11EdgeS000G034082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G034082P06AtanP2 := by
  have hBridge1 : q11EdgeS000G034082P06AtanP2 = N3.frac (315807856940706466759591170011966862721201) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9d95da92ff53a183
  have hBridge2 : q11EdgeS000G034082P06AtanP1 = N3.frac (561967843333323180601) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a9e2a44a7830f27e
  have hBridge3 : q11EdgeS000G034082P06AtanDown = N3.frac (23705860949) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23705860949 : Int) * (23705860949 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (561967843333323180601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G034082P06AtanDown * q11EdgeS000G034082P06AtanDown) = N3.frac (561967843333323180601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P06AtanDown ^ 2) = (q11EdgeS000G034082P06AtanDown * q11EdgeS000G034082P06AtanDown) := pow_two q11EdgeS000G034082P06AtanDown
  have hBridge10 : (q11EdgeS000G034082P06AtanDown ^ 2) = N3.frac (561967843333323180601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (561967843333323180601 : Int) * (561967843333323180601 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (315807856940706466759591170011966862721201 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082P06AtanP1 * (q11EdgeS000G034082P06AtanDown ^ 2)) = N3.frac (315807856940706466759591170011966862721201) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (315807856940706466759591170011966862721201 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (315807856940706466759591170011966862721201 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G034082P06AtanP1 * (q11EdgeS000G034082P06AtanDown ^ 2)) = q11EdgeS000G034082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P06AtanDown ^ 2) 1 q11EdgeS000G034082P06AtanP1 q11EdgeS000G034082P06AtanP2 q11EdgeS000G034082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3fdfc7c40d3add2b : q11EdgeS000G034082P06AtanP3 = N3.frac (177473860272687471355300522341707112841734162253489255234621801) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G034082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P06AtanP3_exact : (q11EdgeS000G034082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G034082P06AtanP3 := by
  have hBridge1 : q11EdgeS000G034082P06AtanP3 = N3.frac (177473860272687471355300522341707112841734162253489255234621801) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3fdfc7c40d3add2b
  have hBridge2 : q11EdgeS000G034082P06AtanP2 = N3.frac (315807856940706466759591170011966862721201) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9d95da92ff53a183
  have hBridge3 : q11EdgeS000G034082P06AtanDown = N3.frac (23705860949) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23705860949 : Int) * (23705860949 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (561967843333323180601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G034082P06AtanDown * q11EdgeS000G034082P06AtanDown) = N3.frac (561967843333323180601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P06AtanDown ^ 2) = (q11EdgeS000G034082P06AtanDown * q11EdgeS000G034082P06AtanDown) := pow_two q11EdgeS000G034082P06AtanDown
  have hBridge10 : (q11EdgeS000G034082P06AtanDown ^ 2) = N3.frac (561967843333323180601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (315807856940706466759591170011966862721201 : Int) * (561967843333323180601 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (177473860272687471355300522341707112841734162253489255234621801 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082P06AtanP2 * (q11EdgeS000G034082P06AtanDown ^ 2)) = N3.frac (177473860272687471355300522341707112841734162253489255234621801) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (177473860272687471355300522341707112841734162253489255234621801 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (177473860272687471355300522341707112841734162253489255234621801 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G034082P06AtanP2 * (q11EdgeS000G034082P06AtanDown ^ 2)) = q11EdgeS000G034082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P06AtanDown ^ 2) 2 q11EdgeS000G034082P06AtanP2 q11EdgeS000G034082P06AtanP3 q11EdgeS000G034082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9b6e52d25973d147 : q11EdgeS000G034082P06AtanP4 = N3.frac (99734602505481721670292166279335305388561422949397018482728108593728070202654882401) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G034082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P06AtanP4_exact : (q11EdgeS000G034082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G034082P06AtanP4 := by
  have hBridge1 : q11EdgeS000G034082P06AtanP4 = N3.frac (99734602505481721670292166279335305388561422949397018482728108593728070202654882401) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9b6e52d25973d147
  have hBridge2 : q11EdgeS000G034082P06AtanP3 = N3.frac (177473860272687471355300522341707112841734162253489255234621801) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3fdfc7c40d3add2b
  have hBridge3 : q11EdgeS000G034082P06AtanDown = N3.frac (23705860949) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23705860949 : Int) * (23705860949 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (561967843333323180601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G034082P06AtanDown * q11EdgeS000G034082P06AtanDown) = N3.frac (561967843333323180601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P06AtanDown ^ 2) = (q11EdgeS000G034082P06AtanDown * q11EdgeS000G034082P06AtanDown) := pow_two q11EdgeS000G034082P06AtanDown
  have hBridge10 : (q11EdgeS000G034082P06AtanDown ^ 2) = N3.frac (561967843333323180601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (177473860272687471355300522341707112841734162253489255234621801 : Int) * (561967843333323180601 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (99734602505481721670292166279335305388561422949397018482728108593728070202654882401 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082P06AtanP3 * (q11EdgeS000G034082P06AtanDown ^ 2)) = N3.frac (99734602505481721670292166279335305388561422949397018482728108593728070202654882401) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (99734602505481721670292166279335305388561422949397018482728108593728070202654882401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (99734602505481721670292166279335305388561422949397018482728108593728070202654882401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G034082P06AtanP3 * (q11EdgeS000G034082P06AtanDown ^ 2)) = q11EdgeS000G034082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P06AtanDown ^ 2) 3 q11EdgeS000G034082P06AtanP3 q11EdgeS000G034082P06AtanP4 q11EdgeS000G034082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6e4e46a6db48de44 : q11EdgeS000G034082P06AtanP5 = N3.frac (56047639475711813726084076868606608160118543940150288288713256417656443280304898816351371079222939503001) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G034082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P06AtanP5_exact : (q11EdgeS000G034082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G034082P06AtanP5 := by
  have hBridge1 : q11EdgeS000G034082P06AtanP5 = N3.frac (56047639475711813726084076868606608160118543940150288288713256417656443280304898816351371079222939503001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6e4e46a6db48de44
  have hBridge2 : q11EdgeS000G034082P06AtanP4 = N3.frac (99734602505481721670292166279335305388561422949397018482728108593728070202654882401) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9b6e52d25973d147
  have hBridge3 : q11EdgeS000G034082P06AtanDown = N3.frac (23705860949) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23705860949 : Int) * (23705860949 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (561967843333323180601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G034082P06AtanDown * q11EdgeS000G034082P06AtanDown) = N3.frac (561967843333323180601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P06AtanDown ^ 2) = (q11EdgeS000G034082P06AtanDown * q11EdgeS000G034082P06AtanDown) := pow_two q11EdgeS000G034082P06AtanDown
  have hBridge10 : (q11EdgeS000G034082P06AtanDown ^ 2) = N3.frac (561967843333323180601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (99734602505481721670292166279335305388561422949397018482728108593728070202654882401 : Int) * (561967843333323180601 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (56047639475711813726084076868606608160118543940150288288713256417656443280304898816351371079222939503001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082P06AtanP4 * (q11EdgeS000G034082P06AtanDown ^ 2)) = N3.frac (56047639475711813726084076868606608160118543940150288288713256417656443280304898816351371079222939503001) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (56047639475711813726084076868606608160118543940150288288713256417656443280304898816351371079222939503001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (56047639475711813726084076868606608160118543940150288288713256417656443280304898816351371079222939503001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G034082P06AtanP4 * (q11EdgeS000G034082P06AtanDown ^ 2)) = q11EdgeS000G034082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P06AtanDown ^ 2) 4 q11EdgeS000G034082P06AtanP4 q11EdgeS000G034082P06AtanP5 q11EdgeS000G034082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9212e370b6013ff2 : q11EdgeS000G034082P06AtanP6 = N3.frac (31496971080089396304487687354145843501872943761324212352768218632877282544090109298850615789991216622734760139543899504483601) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G034082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P06AtanP6_exact : (q11EdgeS000G034082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G034082P06AtanP6 := by
  have hBridge1 : q11EdgeS000G034082P06AtanP6 = N3.frac (31496971080089396304487687354145843501872943761324212352768218632877282544090109298850615789991216622734760139543899504483601) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9212e370b6013ff2
  have hBridge2 : q11EdgeS000G034082P06AtanP5 = N3.frac (56047639475711813726084076868606608160118543940150288288713256417656443280304898816351371079222939503001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6e4e46a6db48de44
  have hBridge3 : q11EdgeS000G034082P06AtanDown = N3.frac (23705860949) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23705860949 : Int) * (23705860949 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (561967843333323180601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G034082P06AtanDown * q11EdgeS000G034082P06AtanDown) = N3.frac (561967843333323180601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P06AtanDown ^ 2) = (q11EdgeS000G034082P06AtanDown * q11EdgeS000G034082P06AtanDown) := pow_two q11EdgeS000G034082P06AtanDown
  have hBridge10 : (q11EdgeS000G034082P06AtanDown ^ 2) = N3.frac (561967843333323180601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (56047639475711813726084076868606608160118543940150288288713256417656443280304898816351371079222939503001 : Int) * (561967843333323180601 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (31496971080089396304487687354145843501872943761324212352768218632877282544090109298850615789991216622734760139543899504483601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082P06AtanP5 * (q11EdgeS000G034082P06AtanDown ^ 2)) = N3.frac (31496971080089396304487687354145843501872943761324212352768218632877282544090109298850615789991216622734760139543899504483601) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31496971080089396304487687354145843501872943761324212352768218632877282544090109298850615789991216622734760139543899504483601 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (31496971080089396304487687354145843501872943761324212352768218632877282544090109298850615789991216622734760139543899504483601 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G034082P06AtanP5 * (q11EdgeS000G034082P06AtanDown ^ 2)) = q11EdgeS000G034082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P06AtanDown ^ 2) 5 q11EdgeS000G034082P06AtanP5 q11EdgeS000G034082P06AtanP6 q11EdgeS000G034082P06AtanP5_exact hBridge19
def q11EdgeS000G034082P06AtanSeries : QI := ⟨((813338510752909574444183734026890636850077909098033675455930053102952777554056960445898649026082667040945181983957827181018600674754759531189142074240183731 : Rat) / (45045 * 2 ^ 507)), ((813338510770075004844263092856055515046183130955088483140935077361709400792511152932604206182182370205023388273992087996437308853664802096755276531701994061 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G034082P06AtanShifted : QI := ⟨((813338510752909574444183734026890636850077909098033675455930053102952777554056960445898649026082667040945181983957827181018600674754759531189142074240183731 : Rat) / (45045 * 2 ^ 507)), ((813338510770075004844263092856055515046183130955088483140935077361709400792511152932604206182182370205023388273992087996437308853664802096755276531701994061 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G034082P06AtanPositive : QI := ⟨((549950006516635152159140334144814577290029351632648039073093915954193888789442195175293186318849057001074274997773358780835267771430821991430998832720282257893766350882471 : Rat) / (859165191650390625 * 2 ^ 507)), ((549950006516962556762992554336504663138615271298727718526455964188670415611370412160600410194770130628010177080744536579699445288716867949772152109220446884001092809931097 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS000G034082P06AtanValue : QI := ⟨((1679726457255 : Rat) / 1099511627776), ((1679726457257 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_6f30e85cc45af6fc : q11EdgeS000G034082P06AtanSeries.lo = N3.frac (813338510752909574444183734026890636850077909098033675455930053102952777554056960445898649026082667040945181983957827181018600674754759531189142074240183731) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G034082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_16057e8f833930fd : q11EdgeS000G034082P06AtanSeries.hi = N3.frac (813338510770075004844263092856055515046183130955088483140935077361709400792511152932604206182182370205023388273992087996437308853664802096755276531701994061) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G034082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P06AtanSeries_exact : atser q11EdgeS000G034082P06AtanRatio = q11EdgeS000G034082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G034082P06AtanRatio q11EdgeS000G034082P06AtanDown q11EdgeS000G034082P06AtanUp q11EdgeS000G034082P06AtanH0 q11EdgeS000G034082P06AtanP6 q11EdgeS000G034082P06AtanSeries
    q11EdgeS000G034082P06AtanDown_exact q11EdgeS000G034082P06AtanUp_exact q11EdgeS000G034082P06AtanH0_exact q11EdgeS000G034082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082P06AtanDown = N3.frac (23705860949) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G034082P06AtanUp = N3.frac (47411721899) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G034082P06AtanH0 = N3.frac (8732379259223971170425862807806800484159507167193368830872580738127442820004006039735974859713565561680837650068560375997) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e71371c1690ef9e0
  have hBridge7 : q11EdgeS000G034082P06AtanP6 = N3.frac (31496971080089396304487687354145843501872943761324212352768218632877282544090109298850615789991216622734760139543899504483601) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9212e370b6013ff2
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (23705860949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23705860949 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G034082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (23705860949 : Int) * (8732379259223971170425862807806800484159507167193368830872580738127442820004006039735974859713565561680837650068560375997 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (207008568473095086213700284835218723934071154041854896099536097314824942131963402800937188697329567174201020050369212589996039241153 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G034082P06AtanDown * q11EdgeS000G034082P06AtanH0) = N3.frac (207008568473095086213700284835218723934071154041854896099536097314824942131963402800937188697329567174201020050369212589996039241153) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (23705860949 : Int) * (31496971080089396304487687354145843501872943761324212352768218632877282544090109298850615789991216622734760139543899504483601 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (746662816739273571283539581099967084721715225871248822141671526137419739771185092764764583440555567189887615976895517934518247356797349 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G034082P06AtanDown * q11EdgeS000G034082P06AtanP6) = N3.frac (746662816739273571283539581099967084721715225871248822141671526137419739771185092764764583440555567189887615976895517934518247356797349) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (746662816739273571283539581099967084721715225871248822141671526137419739771185092764764583440555567189887615976895517934518247356797349 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (746662816739273571283539581099967084721715225871248822141671526137419739771185092764764583440555567189887615976895517934518247356797349 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G034082P06AtanDown * q11EdgeS000G034082P06AtanP6) / (13 : Rat)) = N3.frac (746662816739273571283539581099967084721715225871248822141671526137419739771185092764764583440555567189887615976895517934518247356797349) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((207008568473095086213700284835218723934071154041854896099536097314824942131963402800937188697329567174201020050369212589996039241153 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (746662816739273571283539581099967084721715225871248822141671526137419739771185092764764583440555567189887615976895517934518247356797349 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (813338510752909574444183734026890636850077909098033675455930053102952777554056960445898649026082667040945181983957827181018600674754759531189142074240183731 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G034082P06AtanDown * q11EdgeS000G034082P06AtanH0) - ((q11EdgeS000G034082P06AtanDown * q11EdgeS000G034082P06AtanP6) / (13 : Rat))) = N3.frac (813338510752909574444183734026890636850077909098033675455930053102952777554056960445898649026082667040945181983957827181018600674754759531189142074240183731) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((207008568473095086213700284835218723934071154041854896099536097314824942131963402800937188697329567174201020050369212589996039241153 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (746662816739273571283539581099967084721715225871248822141671526137419739771185092764764583440555567189887615976895517934518247356797349 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (813338510752909579618557054030056485845007206120805572577416568390707114995840636578217445640395359900763745227007907806939779394640698817400596256845812301 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G034082P06AtanDown * q11EdgeS000G034082P06AtanH0) + ((q11EdgeS000G034082P06AtanDown * q11EdgeS000G034082P06AtanP6) / (13 : Rat))) = N3.frac (813338510752909579618557054030056485845007206120805572577416568390707114995840636578217445640395359900763745227007907806939779394640698817400596256845812301) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((47411721899 : Int) * 549755813888 - (23705860949 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G034082P06AtanUp - q11EdgeS000G034082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((813338510752909579618557054030056485845007206120805572577416568390707114995840636578217445640395359900763745227007907806939779394640698817400596256845812301 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (813338510770075004844263092856055515046183130955088483140935077361709400792511152932604206182182370205023388273992087996437308853664802096755276531701994061 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G034082P06AtanDown * q11EdgeS000G034082P06AtanH0) + ((q11EdgeS000G034082P06AtanDown * q11EdgeS000G034082P06AtanP6) / (13 : Rat))) + (q11EdgeS000G034082P06AtanUp - q11EdgeS000G034082P06AtanDown)) = N3.frac (813338510770075004844263092856055515046183130955088483140935077361709400792511152932604206182182370205023388273992087996437308853664802096755276531701994061) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G034082P06AtanSeries.lo = N3.frac (813338510752909574444183734026890636850077909098033675455930053102952777554056960445898649026082667040945181983957827181018600674754759531189142074240183731) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6f30e85cc45af6fc
  have hBridge52 : q11EdgeS000G034082P06AtanSeries.hi = N3.frac (813338510770075004844263092856055515046183130955088483140935077361709400792511152932604206182182370205023388273992087996437308853664802096755276531701994061) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_16057e8f833930fd
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (813338510752909574444183734026890636850077909098033675455930053102952777554056960445898649026082667040945181983957827181018600674754759531189142074240183731 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (813338510752909574444183734026890636850077909098033675455930053102952777554056960445898649026082667040945181983957827181018600674754759531189142074240183731 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G034082P06AtanDown * q11EdgeS000G034082P06AtanH0) - ((q11EdgeS000G034082P06AtanDown * q11EdgeS000G034082P06AtanP6) / (13 : Rat))) = q11EdgeS000G034082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (813338510770075004844263092856055515046183130955088483140935077361709400792511152932604206182182370205023388273992087996437308853664802096755276531701994061 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (813338510770075004844263092856055515046183130955088483140935077361709400792511152932604206182182370205023388273992087996437308853664802096755276531701994061 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G034082P06AtanDown * q11EdgeS000G034082P06AtanH0) + ((q11EdgeS000G034082P06AtanDown * q11EdgeS000G034082P06AtanP6) / (13 : Rat))) + (q11EdgeS000G034082P06AtanUp - q11EdgeS000G034082P06AtanDown)) = q11EdgeS000G034082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e337d7c2ac772952 : q11EdgeS000G034082P06AtanShifted.lo = N3.frac (813338510752909574444183734026890636850077909098033675455930053102952777554056960445898649026082667040945181983957827181018600674754759531189142074240183731) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G034082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5b96d104ef2035e8 : q11EdgeS000G034082P06AtanShifted.hi = N3.frac (813338510770075004844263092856055515046183130955088483140935077361709400792511152932604206182182370205023388273992087996437308853664802096755276531701994061) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G034082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P06AtanShifted_exact : atanS q11EdgeS000G034082P06AtanReduced = q11EdgeS000G034082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G034082P06AtanReduced q11EdgeS000G034082P06AtanRatio q11EdgeS000G034082P06AtanIndex q11EdgeS000G034082P06AtanSeries q11EdgeS000G034082P06AtanShifted
    q11EdgeS000G034082P06AtanIndex_exact q11EdgeS000G034082P06AtanRatio_exact q11EdgeS000G034082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082P06AtanSeries.lo = N3.frac (813338510752909574444183734026890636850077909098033675455930053102952777554056960445898649026082667040945181983957827181018600674754759531189142074240183731) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6f30e85cc45af6fc
  have hBridge5 : q11EdgeS000G034082P06AtanSeries.hi = N3.frac (813338510770075004844263092856055515046183130955088483140935077361709400792511152932604206182182370205023388273992087996437308853664802096755276531701994061) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_16057e8f833930fd
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (813338510752909574444183734026890636850077909098033675455930053102952777554056960445898649026082667040945181983957827181018600674754759531189142074240183731 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (813338510752909574444183734026890636850077909098033675455930053102952777554056960445898649026082667040945181983957827181018600674754759531189142074240183731 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G034082P06AtanSeries.lo) = N3.frac (813338510752909574444183734026890636850077909098033675455930053102952777554056960445898649026082667040945181983957827181018600674754759531189142074240183731) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (813338510770075004844263092856055515046183130955088483140935077361709400792511152932604206182182370205023388273992087996437308853664802096755276531701994061 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (813338510770075004844263092856055515046183130955088483140935077361709400792511152932604206182182370205023388273992087996437308853664802096755276531701994061 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G034082P06AtanSeries.hi) = N3.frac (813338510770075004844263092856055515046183130955088483140935077361709400792511152932604206182182370205023388273992087996437308853664802096755276531701994061) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G034082P06AtanShifted.lo = N3.frac (813338510752909574444183734026890636850077909098033675455930053102952777554056960445898649026082667040945181983957827181018600674754759531189142074240183731) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e337d7c2ac772952
  have hBridge17 : q11EdgeS000G034082P06AtanShifted.hi = N3.frac (813338510770075004844263092856055515046183130955088483140935077361709400792511152932604206182182370205023388273992087996437308853664802096755276531701994061) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5b96d104ef2035e8
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (813338510752909574444183734026890636850077909098033675455930053102952777554056960445898649026082667040945181983957827181018600674754759531189142074240183731 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (813338510752909574444183734026890636850077909098033675455930053102952777554056960445898649026082667040945181983957827181018600674754759531189142074240183731 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G034082P06AtanSeries.lo) = q11EdgeS000G034082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (813338510770075004844263092856055515046183130955088483140935077361709400792511152932604206182182370205023388273992087996437308853664802096755276531701994061 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (813338510770075004844263092856055515046183130955088483140935077361709400792511152932604206182182370205023388273992087996437308853664802096755276531701994061 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G034082P06AtanSeries.hi) = q11EdgeS000G034082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G034082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_928619c73b4b489c : q11EdgeS000G034082P06AtanPositive.lo = N3.frac (549950006516635152159140334144814577290029351632648039073093915954193888789442195175293186318849057001074274997773358780835267771430821991430998832720282257893766350882471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G034082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bdc55d4c3a45d90d : q11EdgeS000G034082P06AtanPositive.hi = N3.frac (549950006516962556762992554336504663138615271298727718526455964188670415611370412160600410194770130628010177080744536579699445288716867949772152109220446884001092809931097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G034082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P06AtanPositive_exact : atanP q11EdgeS000G034082P06AtanMagnitude = q11EdgeS000G034082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G034082P06AtanMagnitude q11EdgeS000G034082P06AtanReduced q11EdgeS000G034082P06AtanShifted q11EdgeS000G034082P06AtanPositive
    q11EdgeS000G034082P06AtanReduced_exact q11EdgeS000G034082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082P06AtanMagnitude = N3.frac (1756992826788741087321) (75762777925000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (75762777925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75762777924999999999 rfl
  have hInt7 : (1 : Int) * 75762777925000000000 < (1756992826788741087321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1681230048863741087320 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G034082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G034082P06AtanShifted.lo = N3.frac (813338510752909574444183734026890636850077909098033675455930053102952777554056960445898649026082667040945181983957827181018600674754759531189142074240183731) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e337d7c2ac772952
  have hBridge24 : q11EdgeS000G034082P06AtanShifted.hi = N3.frac (813338510770075004844263092856055515046183130955088483140935077361709400792511152932604206182182370205023388273992087996437308853664802096755276531701994061) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5b96d104ef2035e8
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (813338510770075004844263092856055515046183130955088483140935077361709400792511152932604206182182370205023388273992087996437308853664802096755276531701994061 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (549950006516635152159140334144814577290029351632648039073093915954193888789442195175293186318849057001074274997773358780835267771430821991430998832720282257893766350882471 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G034082P06AtanShifted.hi) = N3.frac (549950006516635152159140334144814577290029351632648039073093915954193888789442195175293186318849057001074274997773358780835267771430821991430998832720282257893766350882471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (813338510752909574444183734026890636850077909098033675455930053102952777554056960445898649026082667040945181983957827181018600674754759531189142074240183731 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (549950006516962556762992554336504663138615271298727718526455964188670415611370412160600410194770130628010177080744536579699445288716867949772152109220446884001092809931097 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G034082P06AtanShifted.lo) = N3.frac (549950006516962556762992554336504663138615271298727718526455964188670415611370412160600410194770130628010177080744536579699445288716867949772152109220446884001092809931097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G034082P06AtanPositive.lo = N3.frac (549950006516635152159140334144814577290029351632648039073093915954193888789442195175293186318849057001074274997773358780835267771430821991430998832720282257893766350882471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_928619c73b4b489c
  have hBridge46 : q11EdgeS000G034082P06AtanPositive.hi = N3.frac (549950006516962556762992554336504663138615271298727718526455964188670415611370412160600410194770130628010177080744536579699445288716867949772152109220446884001092809931097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bdc55d4c3a45d90d
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (549950006516635152159140334144814577290029351632648039073093915954193888789442195175293186318849057001074274997773358780835267771430821991430998832720282257893766350882471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (549950006516635152159140334144814577290029351632648039073093915954193888789442195175293186318849057001074274997773358780835267771430821991430998832720282257893766350882471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G034082P06AtanShifted.hi) = q11EdgeS000G034082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (549950006516962556762992554336504663138615271298727718526455964188670415611370412160600410194770130628010177080744536579699445288716867949772152109220446884001092809931097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (549950006516962556762992554336504663138615271298727718526455964188670415611370412160600410194770130628010177080744536579699445288716867949772152109220446884001092809931097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G034082P06AtanShifted.lo) = q11EdgeS000G034082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G034082P06AtanValue_exact : atanI q11EdgeS000G034082P06AtanArgument = q11EdgeS000G034082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G034082P06AtanArgument q11EdgeS000G034082P06AtanMagnitude q11EdgeS000G034082P06AtanPositive q11EdgeS000G034082P06AtanValue
    q11EdgeS000G034082P06AtanMagnitude_exact q11EdgeS000G034082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082P06AtanArgument = N3.frac (1756992826788741087321) (75762777925000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (75762777925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75762777924999999999 rfl
  have hInt7 : (0 : Int) * 75762777925000000000 ≤ (1756992826788741087321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1756992826788741087321 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G034082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G034082P06AtanPositive.lo = N3.frac (549950006516635152159140334144814577290029351632648039073093915954193888789442195175293186318849057001074274997773358780835267771430821991430998832720282257893766350882471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_928619c73b4b489c
  have hBridge10 : q11EdgeS000G034082P06AtanPositive.hi = N3.frac (549950006516962556762992554336504663138615271298727718526455964188670415611370412160600410194770130628010177080744536579699445288716867949772152109220446884001092809931097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bdc55d4c3a45d90d
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1679726457255 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (549950006516635152159140334144814577290029351632648039073093915954193888789442195175293186318849057001074274997773358780835267771430821991430998832720282257893766350882471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 179258518747124484561973709326978470459563876786031884361926623327328130291302698245288649635501383730230063364359236639839472046492021996115001714371665742201263275114496 rfl
  have hInt13 : (549950006516635152159140334144814577290029351632648039073093915954193888789442195175293186318849057001074274997773358780835267771430821991430998832720282257893766350882471 : Int) * 1099511627776 < ((1679726457255 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 180726539682274222798241451546066460721096867755007796893627233303263536845046338192008472700485805622459611163291992360673690358560242481636911189103534257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS000G034082P06AtanPositive.lo) = N3.frac (1679726457255) 1099511627776 := root129_rdn_cert (1679726457255 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1679726457257 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (549950006516962556762992554336504663138615271298727718526455964188670415611370412160600410194770130628010177080744536579699445288716867949772152109220446884001092809931097 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 179258629240636840318499588353820339124141860527399733257085695937954411695430861073623042153352052840129100957772553605929079107867081292174905194137407210190240871350271 rfl
  have hInt17 : (549950006516962556762992554336504663138615271298727718526455964188670415611370412160600410194770130628010177080744536579699445288716867949772152109220446884001092809931097 : Int) * 1099511627776 ≤ (1679726457257 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 180726429188761867041715572519224592056518884013639947998468160692637255440918175363674080182635136512560573569878675394584083297185183185577007709337792789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS000G034082P06AtanPositive.hi) = N3.frac (1679726457257) 1099511627776 := root129_rup_cert (1679726457257 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G034082P06AtanValue.lo = N3.frac (1679726457255) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G034082P06AtanValue.hi = N3.frac (1679726457257) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1679726457255 : Int) * 1099511627776 = (1679726457255 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G034082P06AtanPositive.lo) = q11EdgeS000G034082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1679726457257 : Int) * 1099511627776 = (1679726457257 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G034082P06AtanPositive.hi) = q11EdgeS000G034082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G034082P06 : EV := ⟨⟨((-7160104231 : Rat) / 8589934592), ((-458246670783 : Rat) / 549755813888)⟩, ⟨((374591225169 : Rat) / 1099511627776), ((187295612585 : Rat) / 549755813888)⟩, ⟨((1679726457255 : Rat) / 1099511627776), ((1679726457257 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G034082P06AtU_exact : edge q11EdgeS000G034082P06U q11EdgeS000G034082Y = q11EdgeS000G034082P06 := by
  refine q11Edge082_exact q11EdgeS000G034082P06U q11EdgeS000G034082Y q11EdgeS000G034082P06LogArgument q11EdgeS000G034082P06AtanArgument q11EdgeS000G034082P06LogValue q11EdgeS000G034082P06AtanValue q11EdgeS000G034082P06
    q11EdgeS000G034082P06LogArgument_exact q11EdgeS000G034082P06AtanArgument_exact q11EdgeS000G034082P06LogValue_exact q11EdgeS000G034082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082P06U = N3.frac (1756992826788741087321) (1250875650505354645000) := rfl
  have hBridge5 : q11EdgeS000G034082Y = N3.frac (15152555585000000) (250175130101070929) := rfl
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
  have hInt17 : 0 < (1250875650505354645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1250875650505354644999 rfl
  have hInt18 : (0 : Int) * 1250875650505354645000 ≤ (1756992826788741087321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1756992826788741087321 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G034082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250175130101070929 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250175130101070928 rfl
  have hInt22 : (0 : Int) * 250175130101070929 ≤ (15152555585000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15152555585000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G034082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G034082P06LogValue.lo = N3.frac (374591225169) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G034082P06LogValue.hi = N3.frac (187295612585) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (374591225169 : Int) * (1099511627776 : Int) = (374591225169 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P06LogValue.lo) = N3.frac (374591225169) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (187295612585 : Int) * (549755813888 : Int) = (187295612585 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P06LogValue.hi) = N3.frac (187295612585) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G034082P06AtanValue.lo = N3.frac (1679726457255) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G034082P06AtanValue.hi = N3.frac (1679726457257) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((374591225169 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-724920402607 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P06LogValue.lo) - (1 : Rat)) = N3.frac (-724920402607) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (15453396883511296210428231680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1756992826788741087321 : Int) * (-724920402607 : Int) * (15453396883511296210428231680000 : Int) = (-14311010644643878696128340034223 : Int) * 1250875650505354645000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G034082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P06LogValue.lo) - (1 : Rat))) = N3.frac (-14311010644643878696128340034223) (15453396883511296210428231680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250175130101070929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4297976008226579258525351936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (15152555585000000 : Int) * (1679726457255 : Int) * (4297976008226579258525351936 : Int) = (397689820486742406549609375 : Int) * 250175130101070929 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G034082Y * q11EdgeS000G034082P06AtanValue.lo) = N3.frac (397689820486742406549609375) (4297976008226579258525351936) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (15453396883511296210428231680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4297976008226579258525351936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1375352322632505362728112619520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-14311010644643878696128340034223 : Int) * 4297976008226579258525351936 + (397689820486742406549609375 : Int) * 15453396883511296210428231680000) * (1375352322632505362728112619520000 : Int) = (-1146419204817547633859547263045847 : Int) * 15453396883511296210428231680000 * 4297976008226579258525351936 := rfl
  have hBridge57 : ((q11EdgeS000G034082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G034082Y * q11EdgeS000G034082P06AtanValue.lo)) = N3.frac (-1146419204817547633859547263045847) (1375352322632505362728112619520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((187295612585 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-362460201303 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P06LogValue.hi) - (1 : Rat)) = N3.frac (-362460201303) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (687676161316252681364056309760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1756992826788741087321 : Int) * (-362460201303 : Int) * (687676161316252681364056309760000 : Int) = (-636839973685774105564316760979263 : Int) * 1250875650505354645000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS000G034082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P06LogValue.hi) - (1 : Rat))) = N3.frac (-636839973685774105564316760979263) (687676161316252681364056309760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250175130101070929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4297976008226579258525351936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (15152555585000000 : Int) * (1679726457257 : Int) * (4297976008226579258525351936 : Int) = (397689820487215923911640625 : Int) * 250175130101070929 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G034082Y * q11EdgeS000G034082P06AtanValue.hi) = N3.frac (397689820487215923911640625) (4297976008226579258525351936) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (687676161316252681364056309760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4297976008226579258525351936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (687676161316252681364056309760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-636839973685774105564316760979263 : Int) * 4297976008226579258525351936 + (397689820487215923911640625 : Int) * 687676161316252681364056309760000) * (687676161316252681364056309760000 : Int) = (-573209602407819557738454260979263 : Int) * 687676161316252681364056309760000 * 4297976008226579258525351936 := rfl
  have hBridge77 : ((q11EdgeS000G034082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G034082Y * q11EdgeS000G034082P06AtanValue.hi)) = N3.frac (-573209602407819557738454260979263) (687676161316252681364056309760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1375352322632505362728112619520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-916493341568 : Int) * 1375352322632505362728112619520000 ≤ (-1146419204817547633859547263045847 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 165534349039790767769697520713728 rfl
  have hInt80 : (-1146419204817547633859547263045847 : Int) * 1099511627776 < ((-916493341568 : Int)+1) * 1375352322632505362728112619520000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1209817973592714594958415098806271 rfl
  have hBridge81 : (rdn ((q11EdgeS000G034082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G034082Y * q11EdgeS000G034082P06AtanValue.lo))) = N3.frac (-916493341568) 1099511627776 := root129_rdn_cert (-916493341568 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (687676161316252681364056309760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-916493341566 : Int)-1) * 687676161316252681364056309760000 < (-573209602407819557738454260979263 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 444310089971413218060654883110911 rfl
  have hInt84 : (-573209602407819557738454260979263 : Int) * 1099511627776 ≤ (-916493341566 : Int) * 687676161316252681364056309760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 243366071344839463303401426649088 rfl
  have hBridge85 : (rup ((q11EdgeS000G034082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G034082Y * q11EdgeS000G034082P06AtanValue.hi))) = N3.frac (-916493341566) 1099511627776 := root129_rup_cert (-916493341566 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G034082P06.g.lo = N3.frac (-7160104231) (8589934592) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-916493341568 : Int) * 8589934592 = (-7160104231 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G034082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G034082Y * q11EdgeS000G034082P06AtanValue.lo))) = q11EdgeS000G034082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G034082P06.g.hi = N3.frac (-458246670783) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-916493341566 : Int) * 549755813888 = (-458246670783 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G034082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G034082Y * q11EdgeS000G034082P06AtanValue.hi))) = q11EdgeS000G034082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G034082P06.l.lo = N3.frac (374591225169) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (374591225169 : Int) * 1099511627776 = (374591225169 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P06LogValue.lo) = q11EdgeS000G034082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G034082P06.l.hi = N3.frac (187295612585) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (187295612585 : Int) * 549755813888 = (187295612585 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P06LogValue.hi) = q11EdgeS000G034082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G034082P06.a.lo = N3.frac (1679726457255) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1679726457255 : Int) * 1099511627776 = (1679726457255 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G034082P06AtanValue.lo = q11EdgeS000G034082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G034082P06.a.hi = N3.frac (1679726457257) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1679726457257 : Int) * 1099511627776 = (1679726457257 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G034082P06AtanValue.hi = q11EdgeS000G034082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G034082P06_exact : edge (q11EdgeS000G034082X - pinnedEdge 6) q11EdgeS000G034082Y = q11EdgeS000G034082P06 := by
  rw [q11EdgeS000G034082P06U_exact]
  exact q11EdgeS000G034082P06AtU_exact

end Li2Lean.P0.Q11Data
end
