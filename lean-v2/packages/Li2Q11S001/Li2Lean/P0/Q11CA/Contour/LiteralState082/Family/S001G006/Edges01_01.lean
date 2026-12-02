/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G006.Coordinates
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
def q11EdgeS001G006082P01U : Rat := ((5076828451922446588943 : Rat) / 2503182688647283722500)
def q11EdgeS001G006082P01LogArgument : Rat := ((25815912974087316999303981544038576009857249 : Rat) / 6265923572743444161191368377413457006250000)
def q11EdgeS001G006082P01AtanArgument : Rat := ((725261207417492369849 : Rat) / 29181292525000000000)
theorem q11EdgeS001G006082P01U_exact : q11EdgeS001G006082X - pinnedEdge 1 = q11EdgeS001G006082P01U := by
  have hBridge1 : q11EdgeS001G006082X = N3.frac (12031043920330355969761) (5006365377294567445000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2503182688647283722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031043920330355969761 : Int) * 32 - (12 : Int) * 5006365377294567445000) * (2503182688647283722500 : Int) = (5076828451922446588943 : Int) * 5006365377294567445000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G006082X - pinnedEdge 1) = N3.frac (5076828451922446588943) (2503182688647283722500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G006082P01U = N3.frac (5076828451922446588943) (2503182688647283722500) := rfl
  have hInt9 : (2503182688647283722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2503182688647283722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5076828451922446588943 : Int) * 2503182688647283722500 = (5076828451922446588943 : Int) * 2503182688647283722500 := rfl
  have hBridge12 : (q11EdgeS001G006082X - pinnedEdge 1) = q11EdgeS001G006082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G006082P01LogArgument_exact : q11EdgeS001G006082P01U ^ 2 + q11EdgeS001G006082Y ^ 2 = q11EdgeS001G006082P01LogArgument := by
  have hBridge1 : q11EdgeS001G006082P01U = N3.frac (5076828451922446588943) (2503182688647283722500) := rfl
  have hInt2 : (2503182688647283722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2503182688647283722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6265923572743444161191368377413457006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5076828451922446588943 : Int) * (5076828451922446588943 : Int) * (6265923572743444161191368377413457006250000 : Int) = (25774187130249265576398356544038576009857249 : Int) * 2503182688647283722500 * 2503182688647283722500 := rfl
  have hBridge6 : (q11EdgeS001G006082P01U * q11EdgeS001G006082P01U) = N3.frac (25774187130249265576398356544038576009857249) (6265923572743444161191368377413457006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P01U ^ 2) = (q11EdgeS001G006082P01U * q11EdgeS001G006082P01U) := pow_two q11EdgeS001G006082P01U
  have hBridge8 : (q11EdgeS001G006082P01U ^ 2) = N3.frac (25774187130249265576398356544038576009857249) (6265923572743444161191368377413457006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082Y = N3.frac (81707619070000000) (1001273075458913489) := rfl
  have hInt10 : (1001273075458913489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1001273075458913489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1002547771638951065790618940386153121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (81707619070000000 : Int) * (81707619070000000 : Int) * (1002547771638951065790618940386153121 : Int) = (6676135014088227664900000000000000 : Int) * 1001273075458913489 * 1001273075458913489 := rfl
  have hBridge14 : (q11EdgeS001G006082Y * q11EdgeS001G006082Y) = N3.frac (6676135014088227664900000000000000) (1002547771638951065790618940386153121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G006082Y ^ 2) = (q11EdgeS001G006082Y * q11EdgeS001G006082Y) := pow_two q11EdgeS001G006082Y
  have hBridge16 : (q11EdgeS001G006082Y ^ 2) = N3.frac (6676135014088227664900000000000000) (1002547771638951065790618940386153121) := hBridge15.trans hBridge14
  have hInt17 : (6265923572743444161191368377413457006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1002547771638951065790618940386153121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6265923572743444161191368377413457006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((25774187130249265576398356544038576009857249 : Int) * 1002547771638951065790618940386153121 + (6676135014088227664900000000000000 : Int) * 6265923572743444161191368377413457006250000) * (6265923572743444161191368377413457006250000 : Int) = (25815912974087316999303981544038576009857249 : Int) * 6265923572743444161191368377413457006250000 * 1002547771638951065790618940386153121 := rfl
  have hBridge21 : ((q11EdgeS001G006082P01U ^ 2) + (q11EdgeS001G006082Y ^ 2)) = N3.frac (25815912974087316999303981544038576009857249) (6265923572743444161191368377413457006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G006082P01LogArgument = N3.frac (25815912974087316999303981544038576009857249) (6265923572743444161191368377413457006250000) := rfl
  have hInt23 : (6265923572743444161191368377413457006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6265923572743444161191368377413457006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25815912974087316999303981544038576009857249 : Int) * 6265923572743444161191368377413457006250000 = (25815912974087316999303981544038576009857249 : Int) * 6265923572743444161191368377413457006250000 := rfl
  have hBridge26 : ((q11EdgeS001G006082P01U ^ 2) + (q11EdgeS001G006082Y ^ 2)) = q11EdgeS001G006082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G006082P01AtanArgument_exact : q11EdgeS001G006082P01U / q11EdgeS001G006082Y = q11EdgeS001G006082P01AtanArgument := by
  have hBridge1 : q11EdgeS001G006082P01U = N3.frac (5076828451922446588943) (2503182688647283722500) := rfl
  have hBridge2 : q11EdgeS001G006082Y = N3.frac (81707619070000000) (1001273075458913489) := rfl
  have hInt3 : (2503182688647283722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001273075458913489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29181292525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (81707619070000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5076828451922446588943 : Int) * 1001273075458913489 * (29181292525000000000 : Int) = (725261207417492369849 : Int) * 2503182688647283722500 * (81707619070000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G006082P01U / q11EdgeS001G006082Y) = N3.frac (725261207417492369849) (29181292525000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G006082P01AtanArgument = N3.frac (725261207417492369849) (29181292525000000000) := rfl
  have hInt10 : (29181292525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (29181292525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (725261207417492369849 : Int) * 29181292525000000000 = (725261207417492369849 : Int) * 29181292525000000000 := rfl
  have hBridge13 : (q11EdgeS001G006082P01U / q11EdgeS001G006082Y) = q11EdgeS001G006082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G006082P01LogK : Int := 2
def q11EdgeS001G006082P01LogDown : Rat := ((283127620445 : Rat) / 274877906944)
def q11EdgeS001G006082P01LogUp : Rat := ((1132510481781 : Rat) / 1099511627776)
def q11EdgeS001G006082P01LogY : Rat := ((8249713501 : Rat) / 558005527389)
theorem q11EdgeS001G006082P01LogK_exact : logRed q11EdgeS001G006082P01LogArgument = q11EdgeS001G006082P01LogK := by
  have hBridge1 : q11EdgeS001G006082P01LogArgument = N3.frac (25815912974087316999303981544038576009857249) (6265923572743444161191368377413457006250000) := rfl
  have hInt2 : (6265923572743444161191368377413457006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (278677210250436211201587232349268909455249 : Int) * 25815912974087316999303981544038576009857249 + (-1148163798068282528347245351626244051287655 : Int) * 6265923572743444161191368377413457006250000 = 1 := rfl
  have hBridge4 : q11EdgeS001G006082P01LogArgument.num = (25815912974087316999303981544038576009857249 : Int) ∧ q11EdgeS001G006082P01LogArgument.den = (6265923572743444161191368377413457006250000 : Nat) := N3.canonical hInt2 (278677210250436211201587232349268909455249) (-1148163798068282528347245351626244051287655) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 25815912974087316999303981544038576009857249 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (25815912974087316999303981544038576009857249 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 25815912974087316999303981544038576009857249 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6265923572743444161191368377413457006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6265923572743444161191368377413457006250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6265923572743444161191368377413457006250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (6265923572743444161191368377413457006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25063694290973776644765473509653828025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25815912974087316999303981544038576009857249 : Int) * 1 * (25063694290973776644765473509653828025000000 : Int) = (25815912974087316999303981544038576009857249 : Int) * 6265923572743444161191368377413457006250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G006082P01LogArgument / pow2z (2 : Int)) = N3.frac (25815912974087316999303981544038576009857249) (25063694290973776644765473509653828025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25063694290973776644765473509653828025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25063694290973776644765473509653828024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (25815912974087316999303981544038576009857249 : Int) * 3 ≤ (4 : Int) * 25063694290973776644765473509653828025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22807038241633155581149949406499584070428253 rfl
  have hBridge42 : (q11EdgeS001G006082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25063694290973776644765473509653828025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25063694290973776644765473509653828024999999 rfl
  have hInt45 : (2 : Int) * 25063694290973776644765473509653828025000000 ≤ (25815912974087316999303981544038576009857249 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27320350340314397708380997612808071979571747 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G006082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 142 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G006082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G006082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 25815912974087316999303981544038576009857249 : Int) - (Nat.log2 6265923572743444161191368377413457006250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G006082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G006082P01LogDown_exact : rdn (q11EdgeS001G006082P01LogArgument / pow2z q11EdgeS001G006082P01LogK) = q11EdgeS001G006082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G006082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G006082P01LogK]
  have hBridge8 : pow2z q11EdgeS001G006082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082P01LogArgument = N3.frac (25815912974087316999303981544038576009857249) (6265923572743444161191368377413457006250000) := rfl
  have hInt10 : (6265923572743444161191368377413457006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25063694290973776644765473509653828025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25815912974087316999303981544038576009857249 : Int) * 1 * (25063694290973776644765473509653828025000000 : Int) = (25815912974087316999303981544038576009857249 : Int) * 6265923572743444161191368377413457006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082P01LogArgument / pow2z q11EdgeS001G006082P01LogK) = N3.frac (25815912974087316999303981544038576009857249) (25063694290973776644765473509653828025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25063694290973776644765473509653828025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1132510481780 : Int) * 25063694290973776644765473509653828025000000 ≤ (25815912974087316999303981544038576009857249 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4955928551778286995832279921230984883348224 rfl
  have hInt18 : (25815912974087316999303981544038576009857249 : Int) * 1099511627776 < ((1132510481780 : Int)+1) * 25063694290973776644765473509653828025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20107765739195489648933193588422843141651775 rfl
  have hBridge19 : (rdn (q11EdgeS001G006082P01LogArgument / pow2z q11EdgeS001G006082P01LogK)) = N3.frac (1132510481780) 1099511627776 := root129_rdn_cert (1132510481780 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G006082P01LogDown = N3.frac (283127620445) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1132510481780 : Int) * 274877906944 = (283127620445 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G006082P01LogArgument / pow2z q11EdgeS001G006082P01LogK)) = q11EdgeS001G006082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G006082P01LogUp_exact : rup (q11EdgeS001G006082P01LogArgument / pow2z q11EdgeS001G006082P01LogK) = q11EdgeS001G006082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G006082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G006082P01LogK]
  have hBridge8 : pow2z q11EdgeS001G006082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082P01LogArgument = N3.frac (25815912974087316999303981544038576009857249) (6265923572743444161191368377413457006250000) := rfl
  have hInt10 : (6265923572743444161191368377413457006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25063694290973776644765473509653828025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25815912974087316999303981544038576009857249 : Int) * 1 * (25063694290973776644765473509653828025000000 : Int) = (25815912974087316999303981544038576009857249 : Int) * 6265923572743444161191368377413457006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082P01LogArgument / pow2z q11EdgeS001G006082P01LogK) = N3.frac (25815912974087316999303981544038576009857249) (25063694290973776644765473509653828025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25063694290973776644765473509653828025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1132510481781 : Int)-1) * 25063694290973776644765473509653828025000000 < (25815912974087316999303981544038576009857249 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4955928551778286995832279921230984883348223 rfl
  have hInt18 : (25815912974087316999303981544038576009857249 : Int) * 1099511627776 ≤ (1132510481781 : Int) * 25063694290973776644765473509653828025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20107765739195489648933193588422843141651776 rfl
  have hBridge19 : (rup (q11EdgeS001G006082P01LogArgument / pow2z q11EdgeS001G006082P01LogK)) = N3.frac (1132510481781) 1099511627776 := root129_rup_cert (1132510481781 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G006082P01LogUp = N3.frac (1132510481781) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1132510481781 : Int) * 1099511627776 = (1132510481781 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G006082P01LogArgument / pow2z q11EdgeS001G006082P01LogK)) = q11EdgeS001G006082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G006082P01LogY_exact : logCoordinate q11EdgeS001G006082P01LogDown = q11EdgeS001G006082P01LogY := by
  have hBridge1 : q11EdgeS001G006082P01LogDown = N3.frac (283127620445) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((283127620445 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (8249713501 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS001G006082P01LogDown - (1 : Rat)) = N3.frac (8249713501) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((283127620445 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (558005527389 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS001G006082P01LogDown + (1 : Rat)) = N3.frac (558005527389) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (558005527389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (558005527389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8249713501 : Int) * 274877906944 * (558005527389 : Int) = (8249713501 : Int) * 274877906944 * (558005527389 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G006082P01LogDown - (1 : Rat)) / (q11EdgeS001G006082P01LogDown + (1 : Rat))) = N3.frac (8249713501) (558005527389) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G006082P01LogDown = ((q11EdgeS001G006082P01LogDown - (1 : Rat)) / (q11EdgeS001G006082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G006082P01LogDown = N3.frac (8249713501) (558005527389) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G006082P01LogY = N3.frac (8249713501) (558005527389) := rfl
  have hInt23 : (558005527389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (558005527389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8249713501 : Int) * 558005527389 = (8249713501 : Int) * 558005527389 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G006082P01LogDown = q11EdgeS001G006082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G006082P01LogH0 : Rat := ((375626418077221434927087299756444294639007354869643738123659291710459828303488575059876631733374812024508873351878215844 : Rat) / 375599048951718507633799244890560777968810117142639082638243104830355019328760092159208557888112791386391412535712293795)
def q11EdgeS001G006082P01LogH1 : Rat := ((402145476664649120479589063446086500551599841030226214006425480587952914791575086481129590749049 : Rat) / 1206278207846684967317837988386575622265619446786632508847054648412134557617250617803662991312395)
def q11EdgeS001G006082P01LogH2 : Rat := ((774940371197152529130841751065867955876327523713468631386027609149943584 : Rat) / 3874096909422306014984347991409613014095341435384238302470691536988018995)
def q11EdgeS001G006082P01LogH3 : Rat := ((355548845127533583384705583390685750975379578957 : Rat) / 2488418801892676351072686111050640623628442690719)
def q11EdgeS001G006082P01LogH4 : Rat := ((126877199056261983549020 : Rat) / 1141690618187812106910177)
def q11EdgeS001G006082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G006082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G006082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G006082P01LogP1 : Rat := ((68057772848581677001 : Rat) / 311370168596676029157321)
def q11EdgeS001G006082P01LogP2 : Rat := ((4631860445109141313514266085829492354001 : Rat) / 96951381891922455236598160170804180141367897041)
def q11EdgeS001G006082P01LogP3 : Rat := ((315234106039568358776247884313743841355274169674675732031001 : Rat) / 30187768125368618298579334997996984525418244951046012746524869119387161)
def q11EdgeS001G006082P01LogP4 : Rat := ((21454131182966652690976057878632820618796411367202646683173114277516120300708001 : Rat) / 9399570450753389355723412896518771082589242442493240328678347909704944604809745073794776555681)
def q11EdgeS001G006082P01LogP5 : Rat := ((1460120386714017350286925111330788791581222525064355305941433180641868483360602444219827896198385001 : Rat) / 2926745835987416942601033077069304763393325588124460384194102115561207942821507211630196554972307465348504513265290601)
def q11EdgeS001G006082P01LogP6 : Rat := ((99372541610565828411001166708314799654369741696222259559618685726052886413003802135584251168430468417905068736425062001 : Rat) / 911301344391021543073425843122508140371280887182946206443856074989528179074628095186706628797739243784448804460170919821994465867112211639921)
theorem q11EdgeS001G006082P01LogH6_exact : hsum (q11EdgeS001G006082P01LogY ^ 2) 6 0 = q11EdgeS001G006082P01LogH6 := by
  have hBridge1 : q11EdgeS001G006082P01LogY = N3.frac (8249713501) (558005527389) := rfl
  have hInt2 : (558005527389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (558005527389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (311370168596676029157321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8249713501 : Int) * (8249713501 : Int) * (311370168596676029157321 : Int) = (68057772848581677001 : Int) * 558005527389 * 558005527389 := rfl
  have hBridge6 : (q11EdgeS001G006082P01LogY * q11EdgeS001G006082P01LogY) = N3.frac (68057772848581677001) (311370168596676029157321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P01LogY ^ 2) = (q11EdgeS001G006082P01LogY * q11EdgeS001G006082P01LogY) := pow_two q11EdgeS001G006082P01LogY
  have hBridge8 : (q11EdgeS001G006082P01LogY ^ 2) = N3.frac (68057772848581677001) (311370168596676029157321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G006082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G006082P01LogH5_exact : hsum (q11EdgeS001G006082P01LogY ^ 2) 5 1 = q11EdgeS001G006082P01LogH5 := by
  have hBridge1 : q11EdgeS001G006082P01LogY = N3.frac (8249713501) (558005527389) := rfl
  have hInt2 : (558005527389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (558005527389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (311370168596676029157321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8249713501 : Int) * (8249713501 : Int) * (311370168596676029157321 : Int) = (68057772848581677001 : Int) * 558005527389 * 558005527389 := rfl
  have hBridge6 : (q11EdgeS001G006082P01LogY * q11EdgeS001G006082P01LogY) = N3.frac (68057772848581677001) (311370168596676029157321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P01LogY ^ 2) = (q11EdgeS001G006082P01LogY * q11EdgeS001G006082P01LogY) := pow_two q11EdgeS001G006082P01LogY
  have hBridge8 : (q11EdgeS001G006082P01LogY ^ 2) = N3.frac (68057772848581677001) (311370168596676029157321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G006082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (311370168596676029157321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68057772848581677001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 311370168596676029157321 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G006082P01LogY ^ 2) * q11EdgeS001G006082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G006082P01LogY ^ 2) * q11EdgeS001G006082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G006082P01LogY ^ 2) * q11EdgeS001G006082P01LogH6)) = q11EdgeS001G006082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G006082P01LogY ^ 2) 5 0 q11EdgeS001G006082P01LogH6 q11EdgeS001G006082P01LogH5 q11EdgeS001G006082P01LogH6_exact hBridge32
theorem q11EdgeS001G006082P01LogH4_exact : hsum (q11EdgeS001G006082P01LogY ^ 2) 4 2 = q11EdgeS001G006082P01LogH4 := by
  have hBridge1 : q11EdgeS001G006082P01LogY = N3.frac (8249713501) (558005527389) := rfl
  have hInt2 : (558005527389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (558005527389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (311370168596676029157321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8249713501 : Int) * (8249713501 : Int) * (311370168596676029157321 : Int) = (68057772848581677001 : Int) * 558005527389 * 558005527389 := rfl
  have hBridge6 : (q11EdgeS001G006082P01LogY * q11EdgeS001G006082P01LogY) = N3.frac (68057772848581677001) (311370168596676029157321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P01LogY ^ 2) = (q11EdgeS001G006082P01LogY * q11EdgeS001G006082P01LogY) := pow_two q11EdgeS001G006082P01LogY
  have hBridge8 : (q11EdgeS001G006082P01LogY ^ 2) = N3.frac (68057772848581677001) (311370168596676029157321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082P01LogH4 = N3.frac (126877199056261983549020) (1141690618187812106910177) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G006082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (311370168596676029157321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3425071854563436320730531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68057772848581677001 : Int) * (1 : Int) * (3425071854563436320730531 : Int) = (68057772848581677001 : Int) * 311370168596676029157321 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G006082P01LogY ^ 2) * q11EdgeS001G006082P01LogH5) = N3.frac (68057772848581677001) (3425071854563436320730531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3425071854563436320730531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1141690618187812106910177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3425071854563436320730531 + (68057772848581677001 : Int) * 9) * (1141690618187812106910177 : Int) = (126877199056261983549020 : Int) * 9 * 3425071854563436320730531 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G006082P01LogY ^ 2) * q11EdgeS001G006082P01LogH5)) = N3.frac (126877199056261983549020) (1141690618187812106910177) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1141690618187812106910177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1141690618187812106910177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (126877199056261983549020 : Int) * 1141690618187812106910177 = (126877199056261983549020 : Int) * 1141690618187812106910177 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G006082P01LogY ^ 2) * q11EdgeS001G006082P01LogH5)) = q11EdgeS001G006082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G006082P01LogY ^ 2) 4 1 q11EdgeS001G006082P01LogH5 q11EdgeS001G006082P01LogH4 q11EdgeS001G006082P01LogH5_exact hBridge32
theorem q11EdgeS001G006082P01LogH3_exact : hsum (q11EdgeS001G006082P01LogY ^ 2) 3 3 = q11EdgeS001G006082P01LogH3 := by
  have hBridge1 : q11EdgeS001G006082P01LogY = N3.frac (8249713501) (558005527389) := rfl
  have hInt2 : (558005527389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (558005527389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (311370168596676029157321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8249713501 : Int) * (8249713501 : Int) * (311370168596676029157321 : Int) = (68057772848581677001 : Int) * 558005527389 * 558005527389 := rfl
  have hBridge6 : (q11EdgeS001G006082P01LogY * q11EdgeS001G006082P01LogY) = N3.frac (68057772848581677001) (311370168596676029157321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P01LogY ^ 2) = (q11EdgeS001G006082P01LogY * q11EdgeS001G006082P01LogY) := pow_two q11EdgeS001G006082P01LogY
  have hBridge8 : (q11EdgeS001G006082P01LogY ^ 2) = N3.frac (68057772848581677001) (311370168596676029157321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082P01LogH3 = N3.frac (355548845127533583384705583390685750975379578957) (2488418801892676351072686111050640623628442690719) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G006082P01LogH4 = N3.frac (126877199056261983549020) (1141690618187812106910177) := rfl
  have hInt19 : (311370168596676029157321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1141690618187812106910177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (355488400270382335867526587292948660518348955817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68057772848581677001 : Int) * (126877199056261983549020 : Int) * (355488400270382335867526587292948660518348955817 : Int) = (8634979593035359596999442533870065290089020 : Int) * 311370168596676029157321 * 1141690618187812106910177 := rfl
  have hBridge23 : ((q11EdgeS001G006082P01LogY ^ 2) * q11EdgeS001G006082P01LogH4) = N3.frac (8634979593035359596999442533870065290089020) (355488400270382335867526587292948660518348955817) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (355488400270382335867526587292948660518348955817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2488418801892676351072686111050640623628442690719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 355488400270382335867526587292948660518348955817 + (8634979593035359596999442533870065290089020 : Int) * 7) * (2488418801892676351072686111050640623628442690719 : Int) = (355548845127533583384705583390685750975379578957 : Int) * 7 * 355488400270382335867526587292948660518348955817 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G006082P01LogY ^ 2) * q11EdgeS001G006082P01LogH4)) = N3.frac (355548845127533583384705583390685750975379578957) (2488418801892676351072686111050640623628442690719) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2488418801892676351072686111050640623628442690719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2488418801892676351072686111050640623628442690719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (355548845127533583384705583390685750975379578957 : Int) * 2488418801892676351072686111050640623628442690719 = (355548845127533583384705583390685750975379578957 : Int) * 2488418801892676351072686111050640623628442690719 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G006082P01LogY ^ 2) * q11EdgeS001G006082P01LogH4)) = q11EdgeS001G006082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G006082P01LogY ^ 2) 3 2 q11EdgeS001G006082P01LogH4 q11EdgeS001G006082P01LogH3 q11EdgeS001G006082P01LogH4_exact hBridge32
theorem q11EdgeS001G006082P01LogH2_exact : hsum (q11EdgeS001G006082P01LogY ^ 2) 2 4 = q11EdgeS001G006082P01LogH2 := by
  have hBridge1 : q11EdgeS001G006082P01LogY = N3.frac (8249713501) (558005527389) := rfl
  have hInt2 : (558005527389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (558005527389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (311370168596676029157321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8249713501 : Int) * (8249713501 : Int) * (311370168596676029157321 : Int) = (68057772848581677001 : Int) * 558005527389 * 558005527389 := rfl
  have hBridge6 : (q11EdgeS001G006082P01LogY * q11EdgeS001G006082P01LogY) = N3.frac (68057772848581677001) (311370168596676029157321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P01LogY ^ 2) = (q11EdgeS001G006082P01LogY * q11EdgeS001G006082P01LogY) := pow_two q11EdgeS001G006082P01LogY
  have hBridge8 : (q11EdgeS001G006082P01LogY ^ 2) = N3.frac (68057772848581677001) (311370168596676029157321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082P01LogH2 = N3.frac (774940371197152529130841751065867955876327523713468631386027609149943584) (3874096909422306014984347991409613014095341435384238302470691536988018995) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G006082P01LogH3 = N3.frac (355548845127533583384705583390685750975379578957) (2488418801892676351072686111050640623628442690719) := rfl
  have hInt19 : (311370168596676029157321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2488418801892676351072686111050640623628442690719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (774819381884461202996869598281922602819068287076847660494138307397603799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68057772848581677001 : Int) * (355548845127533583384705583390685750975379578957 : Int) * (774819381884461202996869598281922602819068287076847660494138307397603799 : Int) = (24197862538265226794430556789070611451847327324194178377860350467957 : Int) * 311370168596676029157321 * 2488418801892676351072686111050640623628442690719 := rfl
  have hBridge23 : ((q11EdgeS001G006082P01LogY ^ 2) * q11EdgeS001G006082P01LogH3) = N3.frac (24197862538265226794430556789070611451847327324194178377860350467957) (774819381884461202996869598281922602819068287076847660494138307397603799) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (774819381884461202996869598281922602819068287076847660494138307397603799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3874096909422306014984347991409613014095341435384238302470691536988018995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 774819381884461202996869598281922602819068287076847660494138307397603799 + (24197862538265226794430556789070611451847327324194178377860350467957 : Int) * 5) * (3874096909422306014984347991409613014095341435384238302470691536988018995 : Int) = (774940371197152529130841751065867955876327523713468631386027609149943584 : Int) * 5 * 774819381884461202996869598281922602819068287076847660494138307397603799 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G006082P01LogY ^ 2) * q11EdgeS001G006082P01LogH3)) = N3.frac (774940371197152529130841751065867955876327523713468631386027609149943584) (3874096909422306014984347991409613014095341435384238302470691536988018995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3874096909422306014984347991409613014095341435384238302470691536988018995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3874096909422306014984347991409613014095341435384238302470691536988018995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (774940371197152529130841751065867955876327523713468631386027609149943584 : Int) * 3874096909422306014984347991409613014095341435384238302470691536988018995 = (774940371197152529130841751065867955876327523713468631386027609149943584 : Int) * 3874096909422306014984347991409613014095341435384238302470691536988018995 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G006082P01LogY ^ 2) * q11EdgeS001G006082P01LogH3)) = q11EdgeS001G006082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G006082P01LogY ^ 2) 2 3 q11EdgeS001G006082P01LogH3 q11EdgeS001G006082P01LogH2 q11EdgeS001G006082P01LogH3_exact hBridge32
theorem q11EdgeS001G006082P01LogH1_exact : hsum (q11EdgeS001G006082P01LogY ^ 2) 1 5 = q11EdgeS001G006082P01LogH1 := by
  have hBridge1 : q11EdgeS001G006082P01LogY = N3.frac (8249713501) (558005527389) := rfl
  have hInt2 : (558005527389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (558005527389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (311370168596676029157321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8249713501 : Int) * (8249713501 : Int) * (311370168596676029157321 : Int) = (68057772848581677001 : Int) * 558005527389 * 558005527389 := rfl
  have hBridge6 : (q11EdgeS001G006082P01LogY * q11EdgeS001G006082P01LogY) = N3.frac (68057772848581677001) (311370168596676029157321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P01LogY ^ 2) = (q11EdgeS001G006082P01LogY * q11EdgeS001G006082P01LogY) := pow_two q11EdgeS001G006082P01LogY
  have hBridge8 : (q11EdgeS001G006082P01LogY ^ 2) = N3.frac (68057772848581677001) (311370168596676029157321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082P01LogH1 = N3.frac (402145476664649120479589063446086500551599841030226214006425480587952914791575086481129590749049) (1206278207846684967317837988386575622265619446786632508847054648412134557617250617803662991312395) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G006082P01LogH2 = N3.frac (774940371197152529130841751065867955876327523713468631386027609149943584) (3874096909422306014984347991409613014095341435384238302470691536988018995) := rfl
  have hInt19 : (311370168596676029157321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3874096909422306014984347991409613014095341435384238302470691536988018995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1206278207846684967317837988386575622265619446786632508847054648412134557617250617803662991312395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68057772848581677001 : Int) * (774940371197152529130841751065867955876327523713468631386027609149943584 : Int) * (1206278207846684967317837988386575622265619446786632508847054648412134557617250617803662991312395 : Int) = (52740715754131373643067317227959796393358768015377724073931117241395585824880546575260311584 : Int) * 311370168596676029157321 * 3874096909422306014984347991409613014095341435384238302470691536988018995 := rfl
  have hBridge23 : ((q11EdgeS001G006082P01LogY ^ 2) * q11EdgeS001G006082P01LogH2) = N3.frac (52740715754131373643067317227959796393358768015377724073931117241395585824880546575260311584) (1206278207846684967317837988386575622265619446786632508847054648412134557617250617803662991312395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1206278207846684967317837988386575622265619446786632508847054648412134557617250617803662991312395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1206278207846684967317837988386575622265619446786632508847054648412134557617250617803662991312395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1206278207846684967317837988386575622265619446786632508847054648412134557617250617803662991312395 + (52740715754131373643067317227959796393358768015377724073931117241395585824880546575260311584 : Int) * 3) * (1206278207846684967317837988386575622265619446786632508847054648412134557617250617803662991312395 : Int) = (402145476664649120479589063446086500551599841030226214006425480587952914791575086481129590749049 : Int) * 3 * 1206278207846684967317837988386575622265619446786632508847054648412134557617250617803662991312395 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G006082P01LogY ^ 2) * q11EdgeS001G006082P01LogH2)) = N3.frac (402145476664649120479589063446086500551599841030226214006425480587952914791575086481129590749049) (1206278207846684967317837988386575622265619446786632508847054648412134557617250617803662991312395) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1206278207846684967317837988386575622265619446786632508847054648412134557617250617803662991312395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1206278207846684967317837988386575622265619446786632508847054648412134557617250617803662991312395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (402145476664649120479589063446086500551599841030226214006425480587952914791575086481129590749049 : Int) * 1206278207846684967317837988386575622265619446786632508847054648412134557617250617803662991312395 = (402145476664649120479589063446086500551599841030226214006425480587952914791575086481129590749049 : Int) * 1206278207846684967317837988386575622265619446786632508847054648412134557617250617803662991312395 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G006082P01LogY ^ 2) * q11EdgeS001G006082P01LogH2)) = q11EdgeS001G006082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G006082P01LogY ^ 2) 1 4 q11EdgeS001G006082P01LogH2 q11EdgeS001G006082P01LogH1 q11EdgeS001G006082P01LogH2_exact hBridge32
theorem q11EdgeS001G006082P01LogH0_exact : hsum (q11EdgeS001G006082P01LogY ^ 2) 0 6 = q11EdgeS001G006082P01LogH0 := by
  have hBridge1 : q11EdgeS001G006082P01LogY = N3.frac (8249713501) (558005527389) := rfl
  have hInt2 : (558005527389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (558005527389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (311370168596676029157321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8249713501 : Int) * (8249713501 : Int) * (311370168596676029157321 : Int) = (68057772848581677001 : Int) * 558005527389 * 558005527389 := rfl
  have hBridge6 : (q11EdgeS001G006082P01LogY * q11EdgeS001G006082P01LogY) = N3.frac (68057772848581677001) (311370168596676029157321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P01LogY ^ 2) = (q11EdgeS001G006082P01LogY * q11EdgeS001G006082P01LogY) := pow_two q11EdgeS001G006082P01LogY
  have hBridge8 : (q11EdgeS001G006082P01LogY ^ 2) = N3.frac (68057772848581677001) (311370168596676029157321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082P01LogH0 = N3.frac (375626418077221434927087299756444294639007354869643738123659291710459828303488575059876631733374812024508873351878215844) (375599048951718507633799244890560777968810117142639082638243104830355019328760092159208557888112791386391412535712293795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G006082P01LogH1 = N3.frac (402145476664649120479589063446086500551599841030226214006425480587952914791575086481129590749049) (1206278207846684967317837988386575622265619446786632508847054648412134557617250617803662991312395) := rfl
  have hInt19 : (311370168596676029157321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1206278207846684967317837988386575622265619446786632508847054648412134557617250617803662991312395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (375599048951718507633799244890560777968810117142639082638243104830355019328760092159208557888112791386391412535712293795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68057772848581677001 : Int) * (402145476664649120479589063446086500551599841030226214006425480587952914791575086481129590749049 : Int) * (375599048951718507633799244890560777968810117142639082638243104830355019328760092159208557888112791386391412535712293795 : Int) = (27369125502927293288054865883516670197237727004655485416186880104808974728482900668073845262020638117460816165922049 : Int) * 311370168596676029157321 * 1206278207846684967317837988386575622265619446786632508847054648412134557617250617803662991312395 := rfl
  have hBridge23 : ((q11EdgeS001G006082P01LogY ^ 2) * q11EdgeS001G006082P01LogH1) = N3.frac (27369125502927293288054865883516670197237727004655485416186880104808974728482900668073845262020638117460816165922049) (375599048951718507633799244890560777968810117142639082638243104830355019328760092159208557888112791386391412535712293795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (375599048951718507633799244890560777968810117142639082638243104830355019328760092159208557888112791386391412535712293795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (375599048951718507633799244890560777968810117142639082638243104830355019328760092159208557888112791386391412535712293795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 375599048951718507633799244890560777968810117142639082638243104830355019328760092159208557888112791386391412535712293795 + (27369125502927293288054865883516670197237727004655485416186880104808974728482900668073845262020638117460816165922049 : Int) * 1) * (375599048951718507633799244890560777968810117142639082638243104830355019328760092159208557888112791386391412535712293795 : Int) = (375626418077221434927087299756444294639007354869643738123659291710459828303488575059876631733374812024508873351878215844 : Int) * 1 * 375599048951718507633799244890560777968810117142639082638243104830355019328760092159208557888112791386391412535712293795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G006082P01LogY ^ 2) * q11EdgeS001G006082P01LogH1)) = N3.frac (375626418077221434927087299756444294639007354869643738123659291710459828303488575059876631733374812024508873351878215844) (375599048951718507633799244890560777968810117142639082638243104830355019328760092159208557888112791386391412535712293795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (375599048951718507633799244890560777968810117142639082638243104830355019328760092159208557888112791386391412535712293795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (375599048951718507633799244890560777968810117142639082638243104830355019328760092159208557888112791386391412535712293795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (375626418077221434927087299756444294639007354869643738123659291710459828303488575059876631733374812024508873351878215844 : Int) * 375599048951718507633799244890560777968810117142639082638243104830355019328760092159208557888112791386391412535712293795 = (375626418077221434927087299756444294639007354869643738123659291710459828303488575059876631733374812024508873351878215844 : Int) * 375599048951718507633799244890560777968810117142639082638243104830355019328760092159208557888112791386391412535712293795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G006082P01LogY ^ 2) * q11EdgeS001G006082P01LogH1)) = q11EdgeS001G006082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G006082P01LogY ^ 2) 0 5 q11EdgeS001G006082P01LogH1 q11EdgeS001G006082P01LogH0 q11EdgeS001G006082P01LogH1_exact hBridge32
theorem q11EdgeS001G006082P01LogP0_exact : (q11EdgeS001G006082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G006082P01LogP0 := by
  have hBridge1 : q11EdgeS001G006082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G006082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G006082P01LogP1_exact : (q11EdgeS001G006082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G006082P01LogP1 := by
  have hBridge1 : q11EdgeS001G006082P01LogP1 = N3.frac (68057772848581677001) (311370168596676029157321) := rfl
  have hBridge2 : q11EdgeS001G006082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G006082P01LogY = N3.frac (8249713501) (558005527389) := rfl
  have hInt4 : (558005527389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (558005527389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (311370168596676029157321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8249713501 : Int) * (8249713501 : Int) * (311370168596676029157321 : Int) = (68057772848581677001 : Int) * 558005527389 * 558005527389 := rfl
  have hBridge8 : (q11EdgeS001G006082P01LogY * q11EdgeS001G006082P01LogY) = N3.frac (68057772848581677001) (311370168596676029157321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P01LogY ^ 2) = (q11EdgeS001G006082P01LogY * q11EdgeS001G006082P01LogY) := pow_two q11EdgeS001G006082P01LogY
  have hBridge10 : (q11EdgeS001G006082P01LogY ^ 2) = N3.frac (68057772848581677001) (311370168596676029157321) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (311370168596676029157321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (311370168596676029157321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (68057772848581677001 : Int) * (311370168596676029157321 : Int) = (68057772848581677001 : Int) * 1 * 311370168596676029157321 := rfl
  have hBridge15 : (q11EdgeS001G006082P01LogP0 * (q11EdgeS001G006082P01LogY ^ 2)) = N3.frac (68057772848581677001) (311370168596676029157321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (311370168596676029157321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (311370168596676029157321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68057772848581677001 : Int) * 311370168596676029157321 = (68057772848581677001 : Int) * 311370168596676029157321 := rfl
  have hBridge19 : (q11EdgeS001G006082P01LogP0 * (q11EdgeS001G006082P01LogY ^ 2)) = q11EdgeS001G006082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P01LogY ^ 2) 0 q11EdgeS001G006082P01LogP0 q11EdgeS001G006082P01LogP1 q11EdgeS001G006082P01LogP0_exact hBridge19
theorem q11EdgeS001G006082P01LogP2_exact : (q11EdgeS001G006082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G006082P01LogP2 := by
  have hBridge1 : q11EdgeS001G006082P01LogP2 = N3.frac (4631860445109141313514266085829492354001) (96951381891922455236598160170804180141367897041) := rfl
  have hBridge2 : q11EdgeS001G006082P01LogP1 = N3.frac (68057772848581677001) (311370168596676029157321) := rfl
  have hBridge3 : q11EdgeS001G006082P01LogY = N3.frac (8249713501) (558005527389) := rfl
  have hInt4 : (558005527389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (558005527389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (311370168596676029157321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8249713501 : Int) * (8249713501 : Int) * (311370168596676029157321 : Int) = (68057772848581677001 : Int) * 558005527389 * 558005527389 := rfl
  have hBridge8 : (q11EdgeS001G006082P01LogY * q11EdgeS001G006082P01LogY) = N3.frac (68057772848581677001) (311370168596676029157321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P01LogY ^ 2) = (q11EdgeS001G006082P01LogY * q11EdgeS001G006082P01LogY) := pow_two q11EdgeS001G006082P01LogY
  have hBridge10 : (q11EdgeS001G006082P01LogY ^ 2) = N3.frac (68057772848581677001) (311370168596676029157321) := hBridge9.trans hBridge8
  have hInt11 : (311370168596676029157321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (311370168596676029157321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (96951381891922455236598160170804180141367897041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68057772848581677001 : Int) * (68057772848581677001 : Int) * (96951381891922455236598160170804180141367897041 : Int) = (4631860445109141313514266085829492354001 : Int) * 311370168596676029157321 * 311370168596676029157321 := rfl
  have hBridge15 : (q11EdgeS001G006082P01LogP1 * (q11EdgeS001G006082P01LogY ^ 2)) = N3.frac (4631860445109141313514266085829492354001) (96951381891922455236598160170804180141367897041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (96951381891922455236598160170804180141367897041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (96951381891922455236598160170804180141367897041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4631860445109141313514266085829492354001 : Int) * 96951381891922455236598160170804180141367897041 = (4631860445109141313514266085829492354001 : Int) * 96951381891922455236598160170804180141367897041 := rfl
  have hBridge19 : (q11EdgeS001G006082P01LogP1 * (q11EdgeS001G006082P01LogY ^ 2)) = q11EdgeS001G006082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P01LogY ^ 2) 1 q11EdgeS001G006082P01LogP1 q11EdgeS001G006082P01LogP2 q11EdgeS001G006082P01LogP1_exact hBridge19
theorem q11EdgeS001G006082P01LogP3_exact : (q11EdgeS001G006082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G006082P01LogP3 := by
  have hBridge1 : q11EdgeS001G006082P01LogP3 = N3.frac (315234106039568358776247884313743841355274169674675732031001) (30187768125368618298579334997996984525418244951046012746524869119387161) := rfl
  have hBridge2 : q11EdgeS001G006082P01LogP2 = N3.frac (4631860445109141313514266085829492354001) (96951381891922455236598160170804180141367897041) := rfl
  have hBridge3 : q11EdgeS001G006082P01LogY = N3.frac (8249713501) (558005527389) := rfl
  have hInt4 : (558005527389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (558005527389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (311370168596676029157321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8249713501 : Int) * (8249713501 : Int) * (311370168596676029157321 : Int) = (68057772848581677001 : Int) * 558005527389 * 558005527389 := rfl
  have hBridge8 : (q11EdgeS001G006082P01LogY * q11EdgeS001G006082P01LogY) = N3.frac (68057772848581677001) (311370168596676029157321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P01LogY ^ 2) = (q11EdgeS001G006082P01LogY * q11EdgeS001G006082P01LogY) := pow_two q11EdgeS001G006082P01LogY
  have hBridge10 : (q11EdgeS001G006082P01LogY ^ 2) = N3.frac (68057772848581677001) (311370168596676029157321) := hBridge9.trans hBridge8
  have hInt11 : (96951381891922455236598160170804180141367897041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (311370168596676029157321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (30187768125368618298579334997996984525418244951046012746524869119387161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4631860445109141313514266085829492354001 : Int) * (68057772848581677001 : Int) * (30187768125368618298579334997996984525418244951046012746524869119387161 : Int) = (315234106039568358776247884313743841355274169674675732031001 : Int) * 96951381891922455236598160170804180141367897041 * 311370168596676029157321 := rfl
  have hBridge15 : (q11EdgeS001G006082P01LogP2 * (q11EdgeS001G006082P01LogY ^ 2)) = N3.frac (315234106039568358776247884313743841355274169674675732031001) (30187768125368618298579334997996984525418244951046012746524869119387161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (30187768125368618298579334997996984525418244951046012746524869119387161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (30187768125368618298579334997996984525418244951046012746524869119387161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (315234106039568358776247884313743841355274169674675732031001 : Int) * 30187768125368618298579334997996984525418244951046012746524869119387161 = (315234106039568358776247884313743841355274169674675732031001 : Int) * 30187768125368618298579334997996984525418244951046012746524869119387161 := rfl
  have hBridge19 : (q11EdgeS001G006082P01LogP2 * (q11EdgeS001G006082P01LogY ^ 2)) = q11EdgeS001G006082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P01LogY ^ 2) 2 q11EdgeS001G006082P01LogP2 q11EdgeS001G006082P01LogP3 q11EdgeS001G006082P01LogP2_exact hBridge19
theorem q11EdgeS001G006082P01LogP4_exact : (q11EdgeS001G006082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G006082P01LogP4 := by
  have hBridge1 : q11EdgeS001G006082P01LogP4 = N3.frac (21454131182966652690976057878632820618796411367202646683173114277516120300708001) (9399570450753389355723412896518771082589242442493240328678347909704944604809745073794776555681) := rfl
  have hBridge2 : q11EdgeS001G006082P01LogP3 = N3.frac (315234106039568358776247884313743841355274169674675732031001) (30187768125368618298579334997996984525418244951046012746524869119387161) := rfl
  have hBridge3 : q11EdgeS001G006082P01LogY = N3.frac (8249713501) (558005527389) := rfl
  have hInt4 : (558005527389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (558005527389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (311370168596676029157321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8249713501 : Int) * (8249713501 : Int) * (311370168596676029157321 : Int) = (68057772848581677001 : Int) * 558005527389 * 558005527389 := rfl
  have hBridge8 : (q11EdgeS001G006082P01LogY * q11EdgeS001G006082P01LogY) = N3.frac (68057772848581677001) (311370168596676029157321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P01LogY ^ 2) = (q11EdgeS001G006082P01LogY * q11EdgeS001G006082P01LogY) := pow_two q11EdgeS001G006082P01LogY
  have hBridge10 : (q11EdgeS001G006082P01LogY ^ 2) = N3.frac (68057772848581677001) (311370168596676029157321) := hBridge9.trans hBridge8
  have hInt11 : (30187768125368618298579334997996984525418244951046012746524869119387161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (311370168596676029157321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9399570450753389355723412896518771082589242442493240328678347909704944604809745073794776555681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (315234106039568358776247884313743841355274169674675732031001 : Int) * (68057772848581677001 : Int) * (9399570450753389355723412896518771082589242442493240328678347909704944604809745073794776555681 : Int) = (21454131182966652690976057878632820618796411367202646683173114277516120300708001 : Int) * 30187768125368618298579334997996984525418244951046012746524869119387161 * 311370168596676029157321 := rfl
  have hBridge15 : (q11EdgeS001G006082P01LogP3 * (q11EdgeS001G006082P01LogY ^ 2)) = N3.frac (21454131182966652690976057878632820618796411367202646683173114277516120300708001) (9399570450753389355723412896518771082589242442493240328678347909704944604809745073794776555681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9399570450753389355723412896518771082589242442493240328678347909704944604809745073794776555681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9399570450753389355723412896518771082589242442493240328678347909704944604809745073794776555681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21454131182966652690976057878632820618796411367202646683173114277516120300708001 : Int) * 9399570450753389355723412896518771082589242442493240328678347909704944604809745073794776555681 = (21454131182966652690976057878632820618796411367202646683173114277516120300708001 : Int) * 9399570450753389355723412896518771082589242442493240328678347909704944604809745073794776555681 := rfl
  have hBridge19 : (q11EdgeS001G006082P01LogP3 * (q11EdgeS001G006082P01LogY ^ 2)) = q11EdgeS001G006082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P01LogY ^ 2) 3 q11EdgeS001G006082P01LogP3 q11EdgeS001G006082P01LogP4 q11EdgeS001G006082P01LogP3_exact hBridge19
theorem q11EdgeS001G006082P01LogP5_exact : (q11EdgeS001G006082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G006082P01LogP5 := by
  have hBridge1 : q11EdgeS001G006082P01LogP5 = N3.frac (1460120386714017350286925111330788791581222525064355305941433180641868483360602444219827896198385001) (2926745835987416942601033077069304763393325588124460384194102115561207942821507211630196554972307465348504513265290601) := rfl
  have hBridge2 : q11EdgeS001G006082P01LogP4 = N3.frac (21454131182966652690976057878632820618796411367202646683173114277516120300708001) (9399570450753389355723412896518771082589242442493240328678347909704944604809745073794776555681) := rfl
  have hBridge3 : q11EdgeS001G006082P01LogY = N3.frac (8249713501) (558005527389) := rfl
  have hInt4 : (558005527389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (558005527389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (311370168596676029157321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8249713501 : Int) * (8249713501 : Int) * (311370168596676029157321 : Int) = (68057772848581677001 : Int) * 558005527389 * 558005527389 := rfl
  have hBridge8 : (q11EdgeS001G006082P01LogY * q11EdgeS001G006082P01LogY) = N3.frac (68057772848581677001) (311370168596676029157321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P01LogY ^ 2) = (q11EdgeS001G006082P01LogY * q11EdgeS001G006082P01LogY) := pow_two q11EdgeS001G006082P01LogY
  have hBridge10 : (q11EdgeS001G006082P01LogY ^ 2) = N3.frac (68057772848581677001) (311370168596676029157321) := hBridge9.trans hBridge8
  have hInt11 : (9399570450753389355723412896518771082589242442493240328678347909704944604809745073794776555681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (311370168596676029157321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2926745835987416942601033077069304763393325588124460384194102115561207942821507211630196554972307465348504513265290601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21454131182966652690976057878632820618796411367202646683173114277516120300708001 : Int) * (68057772848581677001 : Int) * (2926745835987416942601033077069304763393325588124460384194102115561207942821507211630196554972307465348504513265290601 : Int) = (1460120386714017350286925111330788791581222525064355305941433180641868483360602444219827896198385001 : Int) * 9399570450753389355723412896518771082589242442493240328678347909704944604809745073794776555681 * 311370168596676029157321 := rfl
  have hBridge15 : (q11EdgeS001G006082P01LogP4 * (q11EdgeS001G006082P01LogY ^ 2)) = N3.frac (1460120386714017350286925111330788791581222525064355305941433180641868483360602444219827896198385001) (2926745835987416942601033077069304763393325588124460384194102115561207942821507211630196554972307465348504513265290601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2926745835987416942601033077069304763393325588124460384194102115561207942821507211630196554972307465348504513265290601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2926745835987416942601033077069304763393325588124460384194102115561207942821507211630196554972307465348504513265290601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1460120386714017350286925111330788791581222525064355305941433180641868483360602444219827896198385001 : Int) * 2926745835987416942601033077069304763393325588124460384194102115561207942821507211630196554972307465348504513265290601 = (1460120386714017350286925111330788791581222525064355305941433180641868483360602444219827896198385001 : Int) * 2926745835987416942601033077069304763393325588124460384194102115561207942821507211630196554972307465348504513265290601 := rfl
  have hBridge19 : (q11EdgeS001G006082P01LogP4 * (q11EdgeS001G006082P01LogY ^ 2)) = q11EdgeS001G006082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P01LogY ^ 2) 4 q11EdgeS001G006082P01LogP4 q11EdgeS001G006082P01LogP5 q11EdgeS001G006082P01LogP4_exact hBridge19
theorem q11EdgeS001G006082P01LogP6_exact : (q11EdgeS001G006082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G006082P01LogP6 := by
  have hBridge1 : q11EdgeS001G006082P01LogP6 = N3.frac (99372541610565828411001166708314799654369741696222259559618685726052886413003802135584251168430468417905068736425062001) (911301344391021543073425843122508140371280887182946206443856074989528179074628095186706628797739243784448804460170919821994465867112211639921) := rfl
  have hBridge2 : q11EdgeS001G006082P01LogP5 = N3.frac (1460120386714017350286925111330788791581222525064355305941433180641868483360602444219827896198385001) (2926745835987416942601033077069304763393325588124460384194102115561207942821507211630196554972307465348504513265290601) := rfl
  have hBridge3 : q11EdgeS001G006082P01LogY = N3.frac (8249713501) (558005527389) := rfl
  have hInt4 : (558005527389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (558005527389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (311370168596676029157321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8249713501 : Int) * (8249713501 : Int) * (311370168596676029157321 : Int) = (68057772848581677001 : Int) * 558005527389 * 558005527389 := rfl
  have hBridge8 : (q11EdgeS001G006082P01LogY * q11EdgeS001G006082P01LogY) = N3.frac (68057772848581677001) (311370168596676029157321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P01LogY ^ 2) = (q11EdgeS001G006082P01LogY * q11EdgeS001G006082P01LogY) := pow_two q11EdgeS001G006082P01LogY
  have hBridge10 : (q11EdgeS001G006082P01LogY ^ 2) = N3.frac (68057772848581677001) (311370168596676029157321) := hBridge9.trans hBridge8
  have hInt11 : (2926745835987416942601033077069304763393325588124460384194102115561207942821507211630196554972307465348504513265290601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (311370168596676029157321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (911301344391021543073425843122508140371280887182946206443856074989528179074628095186706628797739243784448804460170919821994465867112211639921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1460120386714017350286925111330788791581222525064355305941433180641868483360602444219827896198385001 : Int) * (68057772848581677001 : Int) * (911301344391021543073425843122508140371280887182946206443856074989528179074628095186706628797739243784448804460170919821994465867112211639921 : Int) = (99372541610565828411001166708314799654369741696222259559618685726052886413003802135584251168430468417905068736425062001 : Int) * 2926745835987416942601033077069304763393325588124460384194102115561207942821507211630196554972307465348504513265290601 * 311370168596676029157321 := rfl
  have hBridge15 : (q11EdgeS001G006082P01LogP5 * (q11EdgeS001G006082P01LogY ^ 2)) = N3.frac (99372541610565828411001166708314799654369741696222259559618685726052886413003802135584251168430468417905068736425062001) (911301344391021543073425843122508140371280887182946206443856074989528179074628095186706628797739243784448804460170919821994465867112211639921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (911301344391021543073425843122508140371280887182946206443856074989528179074628095186706628797739243784448804460170919821994465867112211639921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (911301344391021543073425843122508140371280887182946206443856074989528179074628095186706628797739243784448804460170919821994465867112211639921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (99372541610565828411001166708314799654369741696222259559618685726052886413003802135584251168430468417905068736425062001 : Int) * 911301344391021543073425843122508140371280887182946206443856074989528179074628095186706628797739243784448804460170919821994465867112211639921 = (99372541610565828411001166708314799654369741696222259559618685726052886413003802135584251168430468417905068736425062001 : Int) * 911301344391021543073425843122508140371280887182946206443856074989528179074628095186706628797739243784448804460170919821994465867112211639921 := rfl
  have hBridge19 : (q11EdgeS001G006082P01LogP5 * (q11EdgeS001G006082P01LogY ^ 2)) = q11EdgeS001G006082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P01LogY ^ 2) 5 q11EdgeS001G006082P01LogP5 q11EdgeS001G006082P01LogP6 q11EdgeS001G006082P01LogP5_exact hBridge19
def q11EdgeS001G006082P01LogPositive : QI := ⟨((1556760128077 : Rat) / 1099511627776), ((1556760128079 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G006082P01LogPositive_exact : logPos q11EdgeS001G006082P01LogArgument q11EdgeS001G006082P01LogK = q11EdgeS001G006082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G006082P01LogArgument q11EdgeS001G006082P01LogK q11EdgeS001G006082P01LogDown q11EdgeS001G006082P01LogUp q11EdgeS001G006082P01LogY q11EdgeS001G006082P01LogH0 q11EdgeS001G006082P01LogP6 q11EdgeS001G006082P01LogPositive
    q11EdgeS001G006082P01LogDown_exact q11EdgeS001G006082P01LogUp_exact q11EdgeS001G006082P01LogY_exact q11EdgeS001G006082P01LogH0_exact q11EdgeS001G006082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082P01LogDown = N3.frac (283127620445) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G006082P01LogUp = N3.frac (1132510481781) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G006082P01LogY = N3.frac (8249713501) (558005527389) := rfl
  have hBridge7 : q11EdgeS001G006082P01LogH0 = N3.frac (375626418077221434927087299756444294639007354869643738123659291710459828303488575059876631733374812024508873351878215844) (375599048951718507633799244890560777968810117142639082638243104830355019328760092159208557888112791386391412535712293795) := rfl
  have hBridge8 : q11EdgeS001G006082P01LogP6 = N3.frac (99372541610565828411001166708314799654369741696222259559618685726052886413003802135584251168430468417905068736425062001) (911301344391021543073425843122508140371280887182946206443856074989528179074628095186706628797739243784448804460170919821994465867112211639921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (283127620445 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 283127620444 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G006082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (558005527389 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 558005527388 rfl
  have hInt15 : (0 : Int) * 558005527389 ≤ (8249713501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8249713501 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G006082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (558005527389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (375599048951718507633799244890560777968810117142639082638243104830355019328760092159208557888112791386391412535712293795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (209586345397110513450070170126907330498444021608977191046835997211255065936648064000755415097198514211480276629570804295849887251255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8249713501 : Int) * (375626418077221434927087299756444294639007354869643738123659291710459828303488575059876631733374812024508873351878215844 : Int) * (209586345397110513450070170126907330498444021608977191046835997211255065936648064000755415097198514211480276629570804295849887251255 : Int) = (3098810332543924132284585047406372509237840896706398041458860466347877828473431623070716132205227219051927995385288840956038909844 : Int) * 558005527389 * 375599048951718507633799244890560777968810117142639082638243104830355019328760092159208557888112791386391412535712293795 := rfl
  have hBridge21 : (q11EdgeS001G006082P01LogY * q11EdgeS001G006082P01LogH0) = N3.frac (3098810332543924132284585047406372509237840896706398041458860466347877828473431623070716132205227219051927995385288840956038909844) (209586345397110513450070170126907330498444021608977191046835997211255065936648064000755415097198514211480276629570804295849887251255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (209586345397110513450070170126907330498444021608977191046835997211255065936648064000755415097198514211480276629570804295849887251255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (209586345397110513450070170126907330498444021608977191046835997211255065936648064000755415097198514211480276629570804295849887251255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (3098810332543924132284585047406372509237840896706398041458860466347877828473431623070716132205227219051927995385288840956038909844 : Int) * (209586345397110513450070170126907330498444021608977191046835997211255065936648064000755415097198514211480276629570804295849887251255 : Int) = (6197620665087848264569170094812745018475681793412796082917720932695755656946863246141432264410454438103855990770577681912077819688 : Int) * 1 * 209586345397110513450070170126907330498444021608977191046835997211255065936648064000755415097198514211480276629570804295849887251255 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G006082P01LogY * q11EdgeS001G006082P01LogH0)) = N3.frac (6197620665087848264569170094812745018475681793412796082917720932695755656946863246141432264410454438103855990770577681912077819688) (209586345397110513450070170126907330498444021608977191046835997211255065936648064000755415097198514211480276629570804295849887251255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (558005527389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (911301344391021543073425843122508140371280887182946206443856074989528179074628095186706628797739243784448804460170919821994465867112211639921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (508511187287216693179147567542557133404322233721975708453520779343343204216814684243694724824304741738843395369468209560353255928017308846576302171296269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8249713501 : Int) * (99372541610565828411001166708314799654369741696222259559618685726052886413003802135584251168430468417905068736425062001 : Int) * (508511187287216693179147567542557133404322233721975708453520779343343204216814684243694724824304741738843395369468209560353255928017308846576302171296269 : Int) = (819794998153369198891485701920336331666764191717207415385712586046094484481376928442262029387175860286945555691218844464411775501 : Int) * 558005527389 * 911301344391021543073425843122508140371280887182946206443856074989528179074628095186706628797739243784448804460170919821994465867112211639921 := rfl
  have hBridge31 : (q11EdgeS001G006082P01LogY * q11EdgeS001G006082P01LogP6) = N3.frac (819794998153369198891485701920336331666764191717207415385712586046094484481376928442262029387175860286945555691218844464411775501) (508511187287216693179147567542557133404322233721975708453520779343343204216814684243694724824304741738843395369468209560353255928017308846576302171296269) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (558005527389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (558005527389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (311370168596676029157321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (8249713501 : Int) * (8249713501 : Int) * (311370168596676029157321 : Int) = (68057772848581677001 : Int) * 558005527389 * 558005527389 := rfl
  have hBridge36 : (q11EdgeS001G006082P01LogY * q11EdgeS001G006082P01LogY) = N3.frac (68057772848581677001) (311370168596676029157321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G006082P01LogY ^ 2) = (q11EdgeS001G006082P01LogY * q11EdgeS001G006082P01LogY) := pow_two q11EdgeS001G006082P01LogY
  have hBridge38 : (q11EdgeS001G006082P01LogY ^ 2) = N3.frac (68057772848581677001) (311370168596676029157321) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (311370168596676029157321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (311370168596676029157321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 311370168596676029157321 - (68057772848581677001 : Int) * 1) * (311370168596676029157321 : Int) = (311302110823827447480320 : Int) * 1 * 311370168596676029157321 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G006082P01LogY ^ 2)) = N3.frac (311302110823827447480320) (311370168596676029157321) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (508511187287216693179147567542557133404322233721975708453520779343343204216814684243694724824304741738843395369468209560353255928017308846576302171296269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (311370168596676029157321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (508400039391991750873406435081577754328387624799231423072485445166658954712711549099472783539814210556041138696305074059842241746076953326274327588372480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (311302110823827447480320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (819794998153369198891485701920336331666764191717207415385712586046094484481376928442262029387175860286945555691218844464411775501 : Int) * 311370168596676029157321 * (508400039391991750873406435081577754328387624799231423072485445166658954712711549099472783539814210556041138696305074059842241746076953326274327588372480 : Int) = (819794998153369198891485701920336331666764191717207415385712586046094484481376928442262029387175860286945555691218844464411775501 : Int) * 508511187287216693179147567542557133404322233721975708453520779343343204216814684243694724824304741738843395369468209560353255928017308846576302171296269 * (311302110823827447480320 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G006082P01LogY * q11EdgeS001G006082P01LogP6) / ((1 : Rat) - (q11EdgeS001G006082P01LogY ^ 2))) = N3.frac (819794998153369198891485701920336331666764191717207415385712586046094484481376928442262029387175860286945555691218844464411775501) (508400039391991750873406435081577754328387624799231423072485445166658954712711549099472783539814210556041138696305074059842241746076953326274327588372480) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (508400039391991750873406435081577754328387624799231423072485445166658954712711549099472783539814210556041138696305074059842241746076953326274327588372480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (254200019695995875436703217540788877164193812399615711536242722583329477356355774549736391769907105278020569348152537029921120873038476663137163794186240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (819794998153369198891485701920336331666764191717207415385712586046094484481376928442262029387175860286945555691218844464411775501 : Int) * (254200019695995875436703217540788877164193812399615711536242722583329477356355774549736391769907105278020569348152537029921120873038476663137163794186240 : Int) = (819794998153369198891485701920336331666764191717207415385712586046094484481376928442262029387175860286945555691218844464411775501 : Int) * 1 * 508400039391991750873406435081577754328387624799231423072485445166658954712711549099472783539814210556041138696305074059842241746076953326274327588372480 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G006082P01LogY * q11EdgeS001G006082P01LogP6) / ((1 : Rat) - (q11EdgeS001G006082P01LogY ^ 2)))) = N3.frac (819794998153369198891485701920336331666764191717207415385712586046094484481376928442262029387175860286945555691218844464411775501) (254200019695995875436703217540788877164193812399615711536242722583329477356355774549736391769907105278020569348152537029921120873038476663137163794186240) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS001G006082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G006082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G006082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G006082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1132510481781 : Int) * 274877906944 - (283127620445 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS001G006082P01LogUp - q11EdgeS001G006082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1132510481780 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (283127620445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1132510481780 : Int) = (1 : Int) * 1099511627776 * (283127620445 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G006082P01LogUp - q11EdgeS001G006082P01LogDown) / q11EdgeS001G006082P01LogDown) = N3.frac (1) (1132510481780) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (209586345397110513450070170126907330498444021608977191046835997211255065936648064000755415097198514211480276629570804295849887251255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (254200019695995875436703217540788877164193812399615711536242722583329477356355774549736391769907105278020569348152537029921120873038476663137163794186240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (19573401516591682408626147750640743541642923554770409788290689638916369756439394640329702166282847106407583839807745351303926307223962703061561612152340480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((6197620665087848264569170094812745018475681793412796082917720932695755656946863246141432264410454438103855990770577681912077819688 : Int) * 254200019695995875436703217540788877164193812399615711536242722583329477356355774549736391769907105278020569348152537029921120873038476663137163794186240 - (819794998153369198891485701920336331666764191717207415385712586046094484481376928442262029387175860286945555691218844464411775501 : Int) * 209586345397110513450070170126907330498444021608977191046835997211255065936648064000755415097198514211480276629570804295849887251255) * (19573401516591682408626147750640743541642923554770409788290689638916369756439394640329702166282847106407583839807745351303926307223962703061561612152340480 : Int) = (578799718538166153927184710537893034081584608866322325803833511919166960721086584749687873386074475078492292071008198180866908285652664903446418759848471 : Int) * 209586345397110513450070170126907330498444021608977191046835997211255065936648064000755415097198514211480276629570804295849887251255 * 254200019695995875436703217540788877164193812399615711536242722583329477356355774549736391769907105278020569348152537029921120873038476663137163794186240 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G006082P01LogY * q11EdgeS001G006082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G006082P01LogY * q11EdgeS001G006082P01LogP6) / ((1 : Rat) - (q11EdgeS001G006082P01LogY ^ 2))))) = N3.frac (578799718538166153927184710537893034081584608866322325803833511919166960721086584749687873386074475078492292071008198180866908285652664903446418759848471) (19573401516591682408626147750640743541642923554770409788290689638916369756439394640329702166282847106407583839807745351303926307223962703061561612152340480) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G006082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (19573401516591682408626147750640743541642923554770409788290689638916369756439394640329702166282847106407583839807745351303926307223962703061561612152340480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1866665031108062973845114493431162218250553470112839678601330722705494857448520149262399880054745398178823837261938605432884817812343855196148072448000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((578799718538166153927184710537893034081584608866322325803833511919166960721086584749687873386074475078492292071008198180866908285652664903446418759848471 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 19573401516591682408626147750640743541642923554770409788290689638916369756439394640329702166282847106407583839807745351303926307223962703061561612152340480) * (1866665031108062973845114493431162218250553470112839678601330722705494857448520149262399880054745398178823837261938605432884817812343855196148072448000000000000000000000 : Int) = (2642945849316094459249405099570405049923531920587546827221755972810745068793704833237138561931509074804597248639852941131854291811361329843427659096192661233462913020007 : Int) * 19573401516591682408626147750640743541642923554770409788290689638916369756439394640329702166282847106407583839807745351303926307223962703061561612152340480 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G006082P01LogY * q11EdgeS001G006082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G006082P01LogY * q11EdgeS001G006082P01LogP6) / ((1 : Rat) - (q11EdgeS001G006082P01LogY ^ 2))))) + ((q11EdgeS001G006082P01LogK : Rat) * L2.lo)) = N3.frac (2642945849316094459249405099570405049923531920587546827221755972810745068793704833237138561931509074804597248639852941131854291811361329843427659096192661233462913020007) (1866665031108062973845114493431162218250553470112839678601330722705494857448520149262399880054745398178823837261938605432884817812343855196148072448000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (209586345397110513450070170126907330498444021608977191046835997211255065936648064000755415097198514211480276629570804295849887251255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (254200019695995875436703217540788877164193812399615711536242722583329477356355774549736391769907105278020569348152537029921120873038476663137163794186240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3914680303318336481725229550128148708328584710954081957658137927783273951287878928065940433256569421281516767961549070260785261444792540612312322430468096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((6197620665087848264569170094812745018475681793412796082917720932695755656946863246141432264410454438103855990770577681912077819688 : Int) * 254200019695995875436703217540788877164193812399615711536242722583329477356355774549736391769907105278020569348152537029921120873038476663137163794186240 + (819794998153369198891485701920336331666764191717207415385712586046094484481376928442262029387175860286945555691218844464411775501 : Int) * 209586345397110513450070170126907330498444021608977191046835997211255065936648064000755415097198514211480276629570804295849887251255) * (3914680303318336481725229550128148708328584710954081957658137927783273951287878928065940433256569421281516767961549070260785261444792540612312322430468096 : Int) = (115759943707633230785462191793521730587642779532883611519782038720938282132611196897587794387336921425094480084706764652670219580245822521098787634655125 : Int) * 209586345397110513450070170126907330498444021608977191046835997211255065936648064000755415097198514211480276629570804295849887251255 * 254200019695995875436703217540788877164193812399615711536242722583329477356355774549736391769907105278020569348152537029921120873038476663137163794186240 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G006082P01LogY * q11EdgeS001G006082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G006082P01LogY * q11EdgeS001G006082P01LogP6) / ((1 : Rat) - (q11EdgeS001G006082P01LogY ^ 2))))) = N3.frac (115759943707633230785462191793521730587642779532883611519782038720938282132611196897587794387336921425094480084706764652670219580245822521098787634655125) (3914680303318336481725229550128148708328584710954081957658137927783273951287878928065940433256569421281516767961549070260785261444792540612312322430468096) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (3914680303318336481725229550128148708328584710954081957658137927783273951287878928065940433256569421281516767961549070260785261444792540612312322430468096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1132510481780 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (19573401516591682408626147750640743541642923554770409788290689638916369756439394640329702166282847106407583839807745351303926307223962703061561612152340480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((115759943707633230785462191793521730587642779532883611519782038720938282132611196897587794387336921425094480084706764652670219580245822521098787634655125 : Int) * 1132510481780 + (1 : Int) * 3914680303318336481725229550128148708328584710954081957658137927783273951287878928065940433256569421281516767961549070260785261444792540612312322430468096) * (19573401516591682408626147750640743541642923554770409788290689638916369756439394640329702166282847106407583839807745351303926307223962703061561612152340480 : Int) = (578799718555449350711350954900392387522538182223396882271497860847368619219175428545133731157387828126509948194889324368113460351797270831466947324440041 : Int) * 3914680303318336481725229550128148708328584710954081957658137927783273951287878928065940433256569421281516767961549070260785261444792540612312322430468096 * 1132510481780 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G006082P01LogY * q11EdgeS001G006082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G006082P01LogY * q11EdgeS001G006082P01LogP6) / ((1 : Rat) - (q11EdgeS001G006082P01LogY ^ 2))))) + ((q11EdgeS001G006082P01LogUp - q11EdgeS001G006082P01LogDown) / q11EdgeS001G006082P01LogDown)) = N3.frac (578799718555449350711350954900392387522538182223396882271497860847368619219175428545133731157387828126509948194889324368113460351797270831466947324440041) (19573401516591682408626147750640743541642923554770409788290689638916369756439394640329702166282847106407583839807745351303926307223962703061561612152340480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G006082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (19573401516591682408626147750640743541642923554770409788290689638916369756439394640329702166282847106407583839807745351303926307223962703061561612152340480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1866665031108062973845114493431162218250553470112839678601330722705494857448520149262399880054745398178823837261938605432884817812343855196148072448000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((578799718555449350711350954900392387522538182223396882271497860847368619219175428545133731157387828126509948194889324368113460351797270831466947324440041 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 19573401516591682408626147750640743541642923554770409788290689638916369756439394640329702166282847106407583839807745351303926307223962703061561612152340480) * (1866665031108062973845114493431162218250553470112839678601330722705494857448520149262399880054745398178823837261938605432884817812343855196148072448000000000000000000000 : Int) = (2642945849317742713340983873774247472242773050353854280715918551015638417303938733600419678158105157714055128703524703636437814583745982613530005628922715650703353696153 : Int) * 19573401516591682408626147750640743541642923554770409788290689638916369756439394640329702166282847106407583839807745351303926307223962703061561612152340480 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G006082P01LogY * q11EdgeS001G006082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G006082P01LogY * q11EdgeS001G006082P01LogP6) / ((1 : Rat) - (q11EdgeS001G006082P01LogY ^ 2))))) + ((q11EdgeS001G006082P01LogUp - q11EdgeS001G006082P01LogDown) / q11EdgeS001G006082P01LogDown)) + ((q11EdgeS001G006082P01LogK : Rat) * L2.hi)) = N3.frac (2642945849317742713340983873774247472242773050353854280715918551015638417303938733600419678158105157714055128703524703636437814583745982613530005628922715650703353696153) (1866665031108062973845114493431162218250553470112839678601330722705494857448520149262399880054745398178823837261938605432884817812343855196148072448000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1866665031108062973845114493431162218250553470112839678601330722705494857448520149262399880054745398178823837261938605432884817812343855196148072448000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1556760128077 : Int) * 1866665031108062973845114493431162218250553470112839678601330722705494857448520149262399880054745398178823837261938605432884817812343855196148072448000000000000000000000 ≤ (2642945849316094459249405099570405049923531920587546827221755972810745068793704833237138561931509074804597248639852941131854291811361329843427659096192661233462913020007 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 716530853785960233666344690378079323308088611642005284551562339508416934396053291358445622026310534979560898137679229628372339927777446950850994414139455954600624914432 rfl
  have hInt114 : (2642945849316094459249405099570405049923531920587546827221755972810745068793704833237138561931509074804597248639852941131854291811361329843427659096192661233462913020007 : Int) * 1099511627776 < ((1556760128077 : Int)+1) * 1866665031108062973845114493431162218250553470112839678601330722705494857448520149262399880054745398178823837261938605432884817812343855196148072448000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1150134177322102740178769803053082894942464858470834394049768383197077923052466857903954258028434863199262939124259375804512477884566408245297078033860544045399375085567 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G006082P01LogY * q11EdgeS001G006082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G006082P01LogY * q11EdgeS001G006082P01LogP6) / ((1 : Rat) - (q11EdgeS001G006082P01LogY ^ 2))))) + ((q11EdgeS001G006082P01LogK : Rat) * L2.lo))) = N3.frac (1556760128077) 1099511627776 := root129_rdn_cert (1556760128077 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1866665031108062973845114493431162218250553470112839678601330722705494857448520149262399880054745398178823837261938605432884817812343855196148072448000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1556760128079 : Int)-1) * 1866665031108062973845114493431162218250553470112839678601330722705494857448520149262399880054745398178823837261938605432884817812343855196148072448000000000000000000000 < (2642945849317742713340983873774247472242773050353854280715918551015638417303938733600419678158105157714055128703524703636437814583745982613530005628922715650703353696153 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 662140361898127458418770394978564819459489813777280881997417285765462459876150984682951725415052871318655175657252408608501430571212134073954715463235461759451139145727 rfl
  have hInt118 : (2642945849317742713340983873774247472242773050353854280715918551015638417303938733600419678158105157714055128703524703636437814583745982613530005628922715650703353696153 : Int) * 1099511627776 ≤ (1556760128079 : Int) * 1866665031108062973845114493431162218250553470112839678601330722705494857448520149262399880054745398178823837261938605432884817812343855196148072448000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1204524669209935515426344098452597398791063656335558796603913436940032397572369164579448154639692526860168661604686196824383387241131721122193356984764538240548860854272 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G006082P01LogY * q11EdgeS001G006082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G006082P01LogY * q11EdgeS001G006082P01LogP6) / ((1 : Rat) - (q11EdgeS001G006082P01LogY ^ 2))))) + ((q11EdgeS001G006082P01LogUp - q11EdgeS001G006082P01LogDown) / q11EdgeS001G006082P01LogDown)) + ((q11EdgeS001G006082P01LogK : Rat) * L2.hi))) = N3.frac (1556760128079) 1099511627776 := root129_rup_cert (1556760128079 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G006082P01LogPositive.lo = N3.frac (1556760128077) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G006082P01LogPositive.hi = N3.frac (1556760128079) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1556760128077 : Int) * 1099511627776 = (1556760128077 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G006082P01LogY * q11EdgeS001G006082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G006082P01LogY * q11EdgeS001G006082P01LogP6) / ((1 : Rat) - (q11EdgeS001G006082P01LogY ^ 2))))) + ((q11EdgeS001G006082P01LogK : Rat) * L2.lo))) = q11EdgeS001G006082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1556760128079 : Int) * 1099511627776 = (1556760128079 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G006082P01LogY * q11EdgeS001G006082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G006082P01LogY * q11EdgeS001G006082P01LogP6) / ((1 : Rat) - (q11EdgeS001G006082P01LogY ^ 2))))) + ((q11EdgeS001G006082P01LogUp - q11EdgeS001G006082P01LogDown) / q11EdgeS001G006082P01LogDown)) + ((q11EdgeS001G006082P01LogK : Rat) * L2.hi))) = q11EdgeS001G006082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G006082P01LogValue : QI := ⟨((1556760128077 : Rat) / 1099511627776), ((1556760128079 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G006082P01LogValue_exact : logI q11EdgeS001G006082P01LogArgument = q11EdgeS001G006082P01LogValue := by
  refine q11LogI082_exact q11EdgeS001G006082P01LogArgument q11EdgeS001G006082P01LogK q11EdgeS001G006082P01LogPositive q11EdgeS001G006082P01LogValue q11EdgeS001G006082P01LogK_exact q11EdgeS001G006082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082P01LogArgument = N3.frac (25815912974087316999303981544038576009857249) (6265923572743444161191368377413457006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6265923572743444161191368377413457006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6265923572743444161191368377413457006249999 rfl
  have hInt7 : (0 : Int) * 6265923572743444161191368377413457006250000 < (25815912974087316999303981544038576009857249 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25815912974087316999303981544038576009857248 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G006082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G006082P01LogPositive.lo = N3.frac (1556760128077) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G006082P01LogPositive.hi = N3.frac (1556760128079) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G006082P01LogValue.lo = N3.frac (1556760128077) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G006082P01LogValue.hi = N3.frac (1556760128079) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1556760128077 : Int) * 1099511627776 = (1556760128077 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G006082P01LogPositive.lo = q11EdgeS001G006082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1556760128079 : Int) * 1099511627776 = (1556760128079 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G006082P01LogPositive.hi = q11EdgeS001G006082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G006082P01AtanMagnitude : Rat := ((725261207417492369849 : Rat) / 29181292525000000000)
def q11EdgeS001G006082P01AtanReduced : Rat := ((29181292525000000000 : Rat) / 725261207417492369849)
def q11EdgeS001G006082P01AtanRatio : Rat := ((29181292525000000000 : Rat) / 725261207417492369849)
def q11EdgeS001G006082P01AtanDown : Rat := ((11059867161 : Rat) / 274877906944)
def q11EdgeS001G006082P01AtanUp : Rat := ((44239468645 : Rat) / 1099511627776)
def q11EdgeS001G006082P01AtanIndex : Nat := 0
theorem q11EdgeS001G006082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G006082P01AtanArgument = q11EdgeS001G006082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS001G006082P01AtanArgument = N3.frac (725261207417492369849) (29181292525000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (29181292525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29181292524999999999 rfl
  have hInt5 : (0 : Int) * 29181292525000000000 ≤ (725261207417492369849 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 725261207417492369849 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G006082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G006082P01AtanMagnitude = N3.frac (725261207417492369849) (29181292525000000000) := rfl
  have hInt8 : (29181292525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29181292525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (725261207417492369849 : Int) * 29181292525000000000 = (725261207417492369849 : Int) * 29181292525000000000 := rfl
  have hBridge11 : q11EdgeS001G006082P01AtanArgument = q11EdgeS001G006082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G006082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS001G006082P01AtanMagnitude = q11EdgeS001G006082P01AtanReduced := by
  have hBridge1 : q11EdgeS001G006082P01AtanMagnitude = N3.frac (725261207417492369849) (29181292525000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (29181292525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29181292524999999999 rfl
  have hInt5 : (1 : Int) * 29181292525000000000 < (725261207417492369849 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 696079914892492369848 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G006082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (29181292525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (725261207417492369849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (725261207417492369849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 29181292525000000000 * (725261207417492369849 : Int) = (29181292525000000000 : Int) * 1 * (725261207417492369849 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G006082P01AtanMagnitude) = N3.frac (29181292525000000000) (725261207417492369849) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G006082P01AtanReduced = N3.frac (29181292525000000000) (725261207417492369849) := rfl
  have hInt14 : (725261207417492369849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (725261207417492369849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (29181292525000000000 : Int) * 725261207417492369849 = (29181292525000000000 : Int) * 725261207417492369849 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G006082P01AtanMagnitude) = q11EdgeS001G006082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G006082P01AtanIndex_exact : atIdx q11EdgeS001G006082P01AtanReduced = q11EdgeS001G006082P01AtanIndex := by
  have hBridge1 : q11EdgeS001G006082P01AtanReduced = N3.frac (29181292525000000000) (725261207417492369849) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (725261207417492369849 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 725261207417492369848 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (29181292525000000000 : Int) * 8 < (1 : Int) * 725261207417492369849 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 491810867217492369848 rfl
  have hBridge13 : q11EdgeS001G006082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G006082P01AtanIndex]
theorem q11EdgeS001G006082P01AtanRatio_exact : (q11EdgeS001G006082P01AtanReduced - (q11EdgeS001G006082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS001G006082P01AtanReduced * ((q11EdgeS001G006082P01AtanIndex : Rat) / 4)) = q11EdgeS001G006082P01AtanRatio := by
  have hBridge1 : q11EdgeS001G006082P01AtanReduced = N3.frac (29181292525000000000) (725261207417492369849) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G006082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G006082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G006082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G006082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (725261207417492369849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (725261207417492369849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((29181292525000000000 : Int) * 1 - (0 : Int) * 725261207417492369849) * (725261207417492369849 : Int) = (29181292525000000000 : Int) * 725261207417492369849 * 1 := rfl
  have hBridge16 : (q11EdgeS001G006082P01AtanReduced - ((q11EdgeS001G006082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (29181292525000000000) (725261207417492369849) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (725261207417492369849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (29181292525000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 725261207417492369849 * 1 := rfl
  have hBridge22 : (q11EdgeS001G006082P01AtanReduced * ((q11EdgeS001G006082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G006082P01AtanReduced * ((q11EdgeS001G006082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (725261207417492369849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (725261207417492369849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (29181292525000000000 : Int) * 1 * (725261207417492369849 : Int) = (29181292525000000000 : Int) * 725261207417492369849 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G006082P01AtanReduced - ((q11EdgeS001G006082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G006082P01AtanReduced * ((q11EdgeS001G006082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (29181292525000000000) (725261207417492369849) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G006082P01AtanRatio = N3.frac (29181292525000000000) (725261207417492369849) := rfl
  have hInt35 : (725261207417492369849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (725261207417492369849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (29181292525000000000 : Int) * 725261207417492369849 = (29181292525000000000 : Int) * 725261207417492369849 := rfl
  have hBridge38 : ((q11EdgeS001G006082P01AtanReduced - ((q11EdgeS001G006082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G006082P01AtanReduced * ((q11EdgeS001G006082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G006082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G006082P01AtanDown_exact : rdn q11EdgeS001G006082P01AtanRatio = q11EdgeS001G006082P01AtanDown := by
  have hBridge1 : q11EdgeS001G006082P01AtanRatio = N3.frac (29181292525000000000) (725261207417492369849) := rfl
  have hInt2 : 0 < (725261207417492369849 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (44239468644 : Int) * 725261207417492369849 ≤ (29181292525000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 514637261355913485244 rfl
  have hInt4 : (29181292525000000000 : Int) * 1099511627776 < ((44239468644 : Int)+1) * 725261207417492369849 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 210623946061578884604 rfl
  have hBridge5 : (rdn q11EdgeS001G006082P01AtanRatio) = N3.frac (44239468644) 1099511627776 := root129_rdn_cert (44239468644 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G006082P01AtanDown = N3.frac (11059867161) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (44239468644 : Int) * 274877906944 = (11059867161 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G006082P01AtanRatio) = q11EdgeS001G006082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G006082P01AtanUp_exact : rup q11EdgeS001G006082P01AtanRatio = q11EdgeS001G006082P01AtanUp := by
  have hBridge1 : q11EdgeS001G006082P01AtanRatio = N3.frac (29181292525000000000) (725261207417492369849) := rfl
  have hInt2 : 0 < (725261207417492369849 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((44239468645 : Int)-1) * 725261207417492369849 < (29181292525000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 514637261355913485243 rfl
  have hInt4 : (29181292525000000000 : Int) * 1099511627776 ≤ (44239468645 : Int) * 725261207417492369849 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 210623946061578884605 rfl
  have hBridge5 : (rup q11EdgeS001G006082P01AtanRatio) = N3.frac (44239468645) 1099511627776 := root129_rup_cert (44239468645 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G006082P01AtanUp = N3.frac (44239468645) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (44239468645 : Int) * 1099511627776 = (44239468645 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G006082P01AtanRatio) = q11EdgeS001G006082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G006082P01AtanH0 : Rat := ((135371376881109934887052620529481473679607929012880768450844225374875968332859581621435370135876341857840934869546251 : Rat) / (55 * 2 ^ 380))
def q11EdgeS001G006082P01AtanH1 : Rat := ((1790852453616033661196649139913375831333260229795366159048654877159249263085293415593843924047 : Rat) / (165 * 2 ^ 304))
def q11EdgeS001G006082P01AtanH2 : Rat := ((4739470653867101810378582170714939749783693491375894066068538399606891 : Rat) / (55 * 2 ^ 228))
def q11EdgeS001G006082P01AtanH3 : Rat := ((62719930308041696683268859195104520982525051175 : Rat) / (77 * 2 ^ 152))
def q11EdgeS001G006082P01AtanH4 : Rat := ((830035615030486861811207 : Rat) / (99 * 2 ^ 76))
def q11EdgeS001G006082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G006082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G006082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G006082P01AtanP1 : Rat := ((122320661618966199921 : Rat) / (1 * 2 ^ 76))
def q11EdgeS001G006082P01AtanP2 : Rat := ((14962344258901630805108892206643340406241 : Rat) / (1 * 2 ^ 152))
def q11EdgeS001G006082P01AtanP3 : Rat := ((1830203849119587981901015268482324751491448327533624162106961 : Rat) / (1 * 2 ^ 228))
def q11EdgeS001G006082P01AtanP4 : Rat := ((223871745721886591564126838854343176723398807657759855656512924193594334911750081 : Rat) / (1 * 2 ^ 304))
def q11EdgeS001G006082P01AtanP5 : Rat := ((27384140054494133766317551315874345127765085642226547422475262405700632354393275385282871528233943601 : Rat) / (1 * 2 ^ 380))
def q11EdgeS001G006082P01AtanP6 : Rat := ((3349646129332155570553062248183395852723011255745957080015104185087162036591204715028339532096662303392850191994804655521 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS001G006082P01AtanH6_exact : hsum (-q11EdgeS001G006082P01AtanDown ^ 2) 6 0 = q11EdgeS001G006082P01AtanH6 := by
  have hBridge1 : q11EdgeS001G006082P01AtanDown = N3.frac (11059867161) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11059867161 : Int) * (11059867161 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (122320661618966199921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G006082P01AtanDown * q11EdgeS001G006082P01AtanDown) = N3.frac (122320661618966199921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P01AtanDown ^ 2) = (q11EdgeS001G006082P01AtanDown * q11EdgeS001G006082P01AtanDown) := pow_two q11EdgeS001G006082P01AtanDown
  have hBridge8 : (q11EdgeS001G006082P01AtanDown ^ 2) = N3.frac (122320661618966199921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082P01AtanDown ^ 2)) = N3.frac (-122320661618966199921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (122320661618966199921) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G006082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G006082P01AtanH5_exact : hsum (-q11EdgeS001G006082P01AtanDown ^ 2) 5 1 = q11EdgeS001G006082P01AtanH5 := by
  have hBridge1 : q11EdgeS001G006082P01AtanDown = N3.frac (11059867161) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11059867161 : Int) * (11059867161 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (122320661618966199921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G006082P01AtanDown * q11EdgeS001G006082P01AtanDown) = N3.frac (122320661618966199921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P01AtanDown ^ 2) = (q11EdgeS001G006082P01AtanDown * q11EdgeS001G006082P01AtanDown) := pow_two q11EdgeS001G006082P01AtanDown
  have hBridge8 : (q11EdgeS001G006082P01AtanDown ^ 2) = N3.frac (122320661618966199921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082P01AtanDown ^ 2)) = N3.frac (-122320661618966199921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (122320661618966199921) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G006082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-122320661618966199921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G006082P01AtanDown ^ 2)) * q11EdgeS001G006082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G006082P01AtanDown ^ 2)) * q11EdgeS001G006082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G006082P01AtanDown ^ 2)) * q11EdgeS001G006082P01AtanH6)) = q11EdgeS001G006082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G006082P01AtanDown ^ 2) 5 0 q11EdgeS001G006082P01AtanH6 q11EdgeS001G006082P01AtanH5 q11EdgeS001G006082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ae8bb135198a099a : q11EdgeS001G006082P01AtanH4 = N3.frac (830035615030486861811207) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G006082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P01AtanH4_exact : hsum (-q11EdgeS001G006082P01AtanDown ^ 2) 4 2 = q11EdgeS001G006082P01AtanH4 := by
  have hBridge1 : q11EdgeS001G006082P01AtanDown = N3.frac (11059867161) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11059867161 : Int) * (11059867161 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (122320661618966199921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G006082P01AtanDown * q11EdgeS001G006082P01AtanDown) = N3.frac (122320661618966199921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P01AtanDown ^ 2) = (q11EdgeS001G006082P01AtanDown * q11EdgeS001G006082P01AtanDown) := pow_two q11EdgeS001G006082P01AtanDown
  have hBridge8 : (q11EdgeS001G006082P01AtanDown ^ 2) = N3.frac (122320661618966199921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082P01AtanDown ^ 2)) = N3.frac (-122320661618966199921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (122320661618966199921) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082P01AtanH4 = N3.frac (830035615030486861811207) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_ae8bb135198a099a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G006082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-122320661618966199921 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-122320661618966199921 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G006082P01AtanDown ^ 2)) * q11EdgeS001G006082P01AtanH5) = N3.frac (-122320661618966199921) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-122320661618966199921 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830035615030486861811207 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G006082P01AtanDown ^ 2)) * q11EdgeS001G006082P01AtanH5)) = N3.frac (830035615030486861811207) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830035615030486861811207 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830035615030486861811207 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G006082P01AtanDown ^ 2)) * q11EdgeS001G006082P01AtanH5)) = q11EdgeS001G006082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G006082P01AtanDown ^ 2) 4 1 q11EdgeS001G006082P01AtanH5 q11EdgeS001G006082P01AtanH4 q11EdgeS001G006082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_16d36d5b23d2dee5 : q11EdgeS001G006082P01AtanH3 = N3.frac (62719930308041696683268859195104520982525051175) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G006082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P01AtanH3_exact : hsum (-q11EdgeS001G006082P01AtanDown ^ 2) 3 3 = q11EdgeS001G006082P01AtanH3 := by
  have hBridge1 : q11EdgeS001G006082P01AtanDown = N3.frac (11059867161) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11059867161 : Int) * (11059867161 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (122320661618966199921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G006082P01AtanDown * q11EdgeS001G006082P01AtanDown) = N3.frac (122320661618966199921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P01AtanDown ^ 2) = (q11EdgeS001G006082P01AtanDown * q11EdgeS001G006082P01AtanDown) := pow_two q11EdgeS001G006082P01AtanDown
  have hBridge8 : (q11EdgeS001G006082P01AtanDown ^ 2) = N3.frac (122320661618966199921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082P01AtanDown ^ 2)) = N3.frac (-122320661618966199921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (122320661618966199921) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082P01AtanH3 = N3.frac (62719930308041696683268859195104520982525051175) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_16d36d5b23d2dee5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G006082P01AtanH4 = N3.frac (830035615030486861811207) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_ae8bb135198a099a
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-122320661618966199921 : Int) * (830035615030486861811207 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-11281167288648297613674780096180716902257183 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G006082P01AtanDown ^ 2)) * q11EdgeS001G006082P01AtanH4) = N3.frac (-11281167288648297613674780096180716902257183) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-11281167288648297613674780096180716902257183 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62719930308041696683268859195104520982525051175 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G006082P01AtanDown ^ 2)) * q11EdgeS001G006082P01AtanH4)) = N3.frac (62719930308041696683268859195104520982525051175) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62719930308041696683268859195104520982525051175 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62719930308041696683268859195104520982525051175 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G006082P01AtanDown ^ 2)) * q11EdgeS001G006082P01AtanH4)) = q11EdgeS001G006082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G006082P01AtanDown ^ 2) 3 2 q11EdgeS001G006082P01AtanH4 q11EdgeS001G006082P01AtanH3 q11EdgeS001G006082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e17c1b6c1314165a : q11EdgeS001G006082P01AtanH2 = N3.frac (4739470653867101810378582170714939749783693491375894066068538399606891) (((55 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G006082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P01AtanH2_exact : hsum (-q11EdgeS001G006082P01AtanDown ^ 2) 2 4 = q11EdgeS001G006082P01AtanH2 := by
  have hBridge1 : q11EdgeS001G006082P01AtanDown = N3.frac (11059867161) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11059867161 : Int) * (11059867161 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (122320661618966199921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G006082P01AtanDown * q11EdgeS001G006082P01AtanDown) = N3.frac (122320661618966199921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P01AtanDown ^ 2) = (q11EdgeS001G006082P01AtanDown * q11EdgeS001G006082P01AtanDown) := pow_two q11EdgeS001G006082P01AtanDown
  have hBridge8 : (q11EdgeS001G006082P01AtanDown ^ 2) = N3.frac (122320661618966199921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082P01AtanDown ^ 2)) = N3.frac (-122320661618966199921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (122320661618966199921) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082P01AtanH2 = N3.frac (4739470653867101810378582170714939749783693491375894066068538399606891) (((55 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_e17c1b6c1314165a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G006082P01AtanH3 = N3.frac (62719930308041696683268859195104520982525051175) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_16d36d5b23d2dee5
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-122320661618966199921 : Int) * (62719930308041696683268859195104520982525051175 : Int) * (((11 * 2 ^ 228 : Nat) : Int) : Int) = (-1095991910282158696562496920103049755288785398249338121139400851025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G006082P01AtanDown ^ 2)) * q11EdgeS001G006082P01AtanH3) = N3.frac (-1095991910282158696562496920103049755288785398249338121139400851025) (((11 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 228 : Nat) : Int) + (-1095991910282158696562496920103049755288785398249338121139400851025 : Int) * 5) * (((55 * 2 ^ 228 : Nat) : Int) : Int) = (4739470653867101810378582170714939749783693491375894066068538399606891 : Int) * 5 * ((11 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G006082P01AtanDown ^ 2)) * q11EdgeS001G006082P01AtanH3)) = N3.frac (4739470653867101810378582170714939749783693491375894066068538399606891) (((55 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (4739470653867101810378582170714939749783693491375894066068538399606891 : Int) * ((55 * 2 ^ 228 : Nat) : Int) = (4739470653867101810378582170714939749783693491375894066068538399606891 : Int) * ((55 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G006082P01AtanDown ^ 2)) * q11EdgeS001G006082P01AtanH3)) = q11EdgeS001G006082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G006082P01AtanDown ^ 2) 2 3 q11EdgeS001G006082P01AtanH3 q11EdgeS001G006082P01AtanH2 q11EdgeS001G006082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_933ae68582528d2a : q11EdgeS001G006082P01AtanH1 = N3.frac (1790852453616033661196649139913375831333260229795366159048654877159249263085293415593843924047) (((165 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G006082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P01AtanH1_exact : hsum (-q11EdgeS001G006082P01AtanDown ^ 2) 1 5 = q11EdgeS001G006082P01AtanH1 := by
  have hBridge1 : q11EdgeS001G006082P01AtanDown = N3.frac (11059867161) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11059867161 : Int) * (11059867161 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (122320661618966199921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G006082P01AtanDown * q11EdgeS001G006082P01AtanDown) = N3.frac (122320661618966199921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P01AtanDown ^ 2) = (q11EdgeS001G006082P01AtanDown * q11EdgeS001G006082P01AtanDown) := pow_two q11EdgeS001G006082P01AtanDown
  have hBridge8 : (q11EdgeS001G006082P01AtanDown ^ 2) = N3.frac (122320661618966199921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082P01AtanDown ^ 2)) = N3.frac (-122320661618966199921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (122320661618966199921) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082P01AtanH1 = N3.frac (1790852453616033661196649139913375831333260229795366159048654877159249263085293415593843924047) (((165 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_933ae68582528d2a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G006082P01AtanH2 = N3.frac (4739470653867101810378582170714939749783693491375894066068538399606891) (((55 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_e17c1b6c1314165a
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-122320661618966199921 : Int) * (4739470653867101810378582170714939749783693491375894066068538399606891 : Int) * (((55 * 2 ^ 304 : Nat) : Int) : Int) = (-579735186104698239861021962292316797343985543552580503716239424202093568814295282515255611 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((55 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G006082P01AtanDown ^ 2)) * q11EdgeS001G006082P01AtanH2) = N3.frac (-579735186104698239861021962292316797343985543552580503716239424202093568814295282515255611) (((55 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 304 : Nat) : Int) + (-579735186104698239861021962292316797343985543552580503716239424202093568814295282515255611 : Int) * 3) * (((165 * 2 ^ 304 : Nat) : Int) : Int) = (1790852453616033661196649139913375831333260229795366159048654877159249263085293415593843924047 : Int) * 3 * ((55 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G006082P01AtanDown ^ 2)) * q11EdgeS001G006082P01AtanH2)) = N3.frac (1790852453616033661196649139913375831333260229795366159048654877159249263085293415593843924047) (((165 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (1790852453616033661196649139913375831333260229795366159048654877159249263085293415593843924047 : Int) * ((165 * 2 ^ 304 : Nat) : Int) = (1790852453616033661196649139913375831333260229795366159048654877159249263085293415593843924047 : Int) * ((165 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G006082P01AtanDown ^ 2)) * q11EdgeS001G006082P01AtanH2)) = q11EdgeS001G006082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G006082P01AtanDown ^ 2) 1 4 q11EdgeS001G006082P01AtanH2 q11EdgeS001G006082P01AtanH1 q11EdgeS001G006082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_743938651ca692cb : q11EdgeS001G006082P01AtanH0 = N3.frac (135371376881109934887052620529481473679607929012880768450844225374875968332859581621435370135876341857840934869546251) (((55 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G006082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P01AtanH0_exact : hsum (-q11EdgeS001G006082P01AtanDown ^ 2) 0 6 = q11EdgeS001G006082P01AtanH0 := by
  have hBridge1 : q11EdgeS001G006082P01AtanDown = N3.frac (11059867161) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11059867161 : Int) * (11059867161 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (122320661618966199921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G006082P01AtanDown * q11EdgeS001G006082P01AtanDown) = N3.frac (122320661618966199921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P01AtanDown ^ 2) = (q11EdgeS001G006082P01AtanDown * q11EdgeS001G006082P01AtanDown) := pow_two q11EdgeS001G006082P01AtanDown
  have hBridge8 : (q11EdgeS001G006082P01AtanDown ^ 2) = N3.frac (122320661618966199921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082P01AtanDown ^ 2)) = N3.frac (-122320661618966199921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (122320661618966199921) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082P01AtanH0 = N3.frac (135371376881109934887052620529481473679607929012880768450844225374875968332859581621435370135876341857840934869546251) (((55 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_743938651ca692cb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G006082P01AtanH1 = N3.frac (1790852453616033661196649139913375831333260229795366159048654877159249263085293415593843924047) (((165 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_933ae68582528d2a
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-122320661618966199921 : Int) * (1790852453616033661196649139913375831333260229795366159048654877159249263085293415593843924047 : Int) * (((55 * 2 ^ 380 : Nat) : Int) : Int) = (-73019418996087405156579814762198775353674729344204470228033202218700256662079855301170115290555657431848847133429 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((165 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G006082P01AtanDown ^ 2)) * q11EdgeS001G006082P01AtanH1) = N3.frac (-73019418996087405156579814762198775353674729344204470228033202218700256662079855301170115290555657431848847133429) (((55 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 380 : Nat) : Int) + (-73019418996087405156579814762198775353674729344204470228033202218700256662079855301170115290555657431848847133429 : Int) * 1) * (((55 * 2 ^ 380 : Nat) : Int) : Int) = (135371376881109934887052620529481473679607929012880768450844225374875968332859581621435370135876341857840934869546251 : Int) * 1 * ((55 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G006082P01AtanDown ^ 2)) * q11EdgeS001G006082P01AtanH1)) = N3.frac (135371376881109934887052620529481473679607929012880768450844225374875968332859581621435370135876341857840934869546251) (((55 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (135371376881109934887052620529481473679607929012880768450844225374875968332859581621435370135876341857840934869546251 : Int) * ((55 * 2 ^ 380 : Nat) : Int) = (135371376881109934887052620529481473679607929012880768450844225374875968332859581621435370135876341857840934869546251 : Int) * ((55 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G006082P01AtanDown ^ 2)) * q11EdgeS001G006082P01AtanH1)) = q11EdgeS001G006082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G006082P01AtanDown ^ 2) 0 5 q11EdgeS001G006082P01AtanH1 q11EdgeS001G006082P01AtanH0 q11EdgeS001G006082P01AtanH1_exact hBridge33
theorem q11EdgeS001G006082P01AtanP0_exact : (q11EdgeS001G006082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G006082P01AtanP0 := by
  have hBridge1 : q11EdgeS001G006082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G006082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_08ae848f6f6c3734 : q11EdgeS001G006082P01AtanP1 = N3.frac (122320661618966199921) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G006082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P01AtanP1_exact : (q11EdgeS001G006082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G006082P01AtanP1 := by
  have hBridge1 : q11EdgeS001G006082P01AtanP1 = N3.frac (122320661618966199921) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_08ae848f6f6c3734
  have hBridge2 : q11EdgeS001G006082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G006082P01AtanDown = N3.frac (11059867161) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11059867161 : Int) * (11059867161 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (122320661618966199921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G006082P01AtanDown * q11EdgeS001G006082P01AtanDown) = N3.frac (122320661618966199921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P01AtanDown ^ 2) = (q11EdgeS001G006082P01AtanDown * q11EdgeS001G006082P01AtanDown) := pow_two q11EdgeS001G006082P01AtanDown
  have hBridge10 : (q11EdgeS001G006082P01AtanDown ^ 2) = N3.frac (122320661618966199921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (122320661618966199921 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (122320661618966199921 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082P01AtanP0 * (q11EdgeS001G006082P01AtanDown ^ 2)) = N3.frac (122320661618966199921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (122320661618966199921 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (122320661618966199921 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G006082P01AtanP0 * (q11EdgeS001G006082P01AtanDown ^ 2)) = q11EdgeS001G006082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P01AtanDown ^ 2) 0 q11EdgeS001G006082P01AtanP0 q11EdgeS001G006082P01AtanP1 q11EdgeS001G006082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_600b7f3702876ba6 : q11EdgeS001G006082P01AtanP2 = N3.frac (14962344258901630805108892206643340406241) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G006082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P01AtanP2_exact : (q11EdgeS001G006082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G006082P01AtanP2 := by
  have hBridge1 : q11EdgeS001G006082P01AtanP2 = N3.frac (14962344258901630805108892206643340406241) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_600b7f3702876ba6
  have hBridge2 : q11EdgeS001G006082P01AtanP1 = N3.frac (122320661618966199921) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_08ae848f6f6c3734
  have hBridge3 : q11EdgeS001G006082P01AtanDown = N3.frac (11059867161) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11059867161 : Int) * (11059867161 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (122320661618966199921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G006082P01AtanDown * q11EdgeS001G006082P01AtanDown) = N3.frac (122320661618966199921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P01AtanDown ^ 2) = (q11EdgeS001G006082P01AtanDown * q11EdgeS001G006082P01AtanDown) := pow_two q11EdgeS001G006082P01AtanDown
  have hBridge10 : (q11EdgeS001G006082P01AtanDown ^ 2) = N3.frac (122320661618966199921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (122320661618966199921 : Int) * (122320661618966199921 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (14962344258901630805108892206643340406241 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082P01AtanP1 * (q11EdgeS001G006082P01AtanDown ^ 2)) = N3.frac (14962344258901630805108892206643340406241) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14962344258901630805108892206643340406241 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (14962344258901630805108892206643340406241 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G006082P01AtanP1 * (q11EdgeS001G006082P01AtanDown ^ 2)) = q11EdgeS001G006082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P01AtanDown ^ 2) 1 q11EdgeS001G006082P01AtanP1 q11EdgeS001G006082P01AtanP2 q11EdgeS001G006082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_afdbfd552f5001c9 : q11EdgeS001G006082P01AtanP3 = N3.frac (1830203849119587981901015268482324751491448327533624162106961) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G006082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P01AtanP3_exact : (q11EdgeS001G006082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G006082P01AtanP3 := by
  have hBridge1 : q11EdgeS001G006082P01AtanP3 = N3.frac (1830203849119587981901015268482324751491448327533624162106961) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_afdbfd552f5001c9
  have hBridge2 : q11EdgeS001G006082P01AtanP2 = N3.frac (14962344258901630805108892206643340406241) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_600b7f3702876ba6
  have hBridge3 : q11EdgeS001G006082P01AtanDown = N3.frac (11059867161) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11059867161 : Int) * (11059867161 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (122320661618966199921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G006082P01AtanDown * q11EdgeS001G006082P01AtanDown) = N3.frac (122320661618966199921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P01AtanDown ^ 2) = (q11EdgeS001G006082P01AtanDown * q11EdgeS001G006082P01AtanDown) := pow_two q11EdgeS001G006082P01AtanDown
  have hBridge10 : (q11EdgeS001G006082P01AtanDown ^ 2) = N3.frac (122320661618966199921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14962344258901630805108892206643340406241 : Int) * (122320661618966199921 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (1830203849119587981901015268482324751491448327533624162106961 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082P01AtanP2 * (q11EdgeS001G006082P01AtanDown ^ 2)) = N3.frac (1830203849119587981901015268482324751491448327533624162106961) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1830203849119587981901015268482324751491448327533624162106961 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (1830203849119587981901015268482324751491448327533624162106961 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G006082P01AtanP2 * (q11EdgeS001G006082P01AtanDown ^ 2)) = q11EdgeS001G006082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P01AtanDown ^ 2) 2 q11EdgeS001G006082P01AtanP2 q11EdgeS001G006082P01AtanP3 q11EdgeS001G006082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_dfd2d9f1625dd9f5 : q11EdgeS001G006082P01AtanP4 = N3.frac (223871745721886591564126838854343176723398807657759855656512924193594334911750081) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G006082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P01AtanP4_exact : (q11EdgeS001G006082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G006082P01AtanP4 := by
  have hBridge1 : q11EdgeS001G006082P01AtanP4 = N3.frac (223871745721886591564126838854343176723398807657759855656512924193594334911750081) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_dfd2d9f1625dd9f5
  have hBridge2 : q11EdgeS001G006082P01AtanP3 = N3.frac (1830203849119587981901015268482324751491448327533624162106961) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_afdbfd552f5001c9
  have hBridge3 : q11EdgeS001G006082P01AtanDown = N3.frac (11059867161) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11059867161 : Int) * (11059867161 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (122320661618966199921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G006082P01AtanDown * q11EdgeS001G006082P01AtanDown) = N3.frac (122320661618966199921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P01AtanDown ^ 2) = (q11EdgeS001G006082P01AtanDown * q11EdgeS001G006082P01AtanDown) := pow_two q11EdgeS001G006082P01AtanDown
  have hBridge10 : (q11EdgeS001G006082P01AtanDown ^ 2) = N3.frac (122320661618966199921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1830203849119587981901015268482324751491448327533624162106961 : Int) * (122320661618966199921 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (223871745721886591564126838854343176723398807657759855656512924193594334911750081 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082P01AtanP3 * (q11EdgeS001G006082P01AtanDown ^ 2)) = N3.frac (223871745721886591564126838854343176723398807657759855656512924193594334911750081) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (223871745721886591564126838854343176723398807657759855656512924193594334911750081 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (223871745721886591564126838854343176723398807657759855656512924193594334911750081 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G006082P01AtanP3 * (q11EdgeS001G006082P01AtanDown ^ 2)) = q11EdgeS001G006082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P01AtanDown ^ 2) 3 q11EdgeS001G006082P01AtanP3 q11EdgeS001G006082P01AtanP4 q11EdgeS001G006082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c2a4a68c65b704e2 : q11EdgeS001G006082P01AtanP5 = N3.frac (27384140054494133766317551315874345127765085642226547422475262405700632354393275385282871528233943601) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G006082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P01AtanP5_exact : (q11EdgeS001G006082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G006082P01AtanP5 := by
  have hBridge1 : q11EdgeS001G006082P01AtanP5 = N3.frac (27384140054494133766317551315874345127765085642226547422475262405700632354393275385282871528233943601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_c2a4a68c65b704e2
  have hBridge2 : q11EdgeS001G006082P01AtanP4 = N3.frac (223871745721886591564126838854343176723398807657759855656512924193594334911750081) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_dfd2d9f1625dd9f5
  have hBridge3 : q11EdgeS001G006082P01AtanDown = N3.frac (11059867161) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11059867161 : Int) * (11059867161 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (122320661618966199921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G006082P01AtanDown * q11EdgeS001G006082P01AtanDown) = N3.frac (122320661618966199921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P01AtanDown ^ 2) = (q11EdgeS001G006082P01AtanDown * q11EdgeS001G006082P01AtanDown) := pow_two q11EdgeS001G006082P01AtanDown
  have hBridge10 : (q11EdgeS001G006082P01AtanDown ^ 2) = N3.frac (122320661618966199921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (223871745721886591564126838854343176723398807657759855656512924193594334911750081 : Int) * (122320661618966199921 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (27384140054494133766317551315874345127765085642226547422475262405700632354393275385282871528233943601 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082P01AtanP4 * (q11EdgeS001G006082P01AtanDown ^ 2)) = N3.frac (27384140054494133766317551315874345127765085642226547422475262405700632354393275385282871528233943601) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27384140054494133766317551315874345127765085642226547422475262405700632354393275385282871528233943601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (27384140054494133766317551315874345127765085642226547422475262405700632354393275385282871528233943601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G006082P01AtanP4 * (q11EdgeS001G006082P01AtanDown ^ 2)) = q11EdgeS001G006082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P01AtanDown ^ 2) 4 q11EdgeS001G006082P01AtanP4 q11EdgeS001G006082P01AtanP5 q11EdgeS001G006082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f2a757a28c6b6a59 : q11EdgeS001G006082P01AtanP6 = N3.frac (3349646129332155570553062248183395852723011255745957080015104185087162036591204715028339532096662303392850191994804655521) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS001G006082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P01AtanP6_exact : (q11EdgeS001G006082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G006082P01AtanP6 := by
  have hBridge1 : q11EdgeS001G006082P01AtanP6 = N3.frac (3349646129332155570553062248183395852723011255745957080015104185087162036591204715028339532096662303392850191994804655521) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_f2a757a28c6b6a59
  have hBridge2 : q11EdgeS001G006082P01AtanP5 = N3.frac (27384140054494133766317551315874345127765085642226547422475262405700632354393275385282871528233943601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_c2a4a68c65b704e2
  have hBridge3 : q11EdgeS001G006082P01AtanDown = N3.frac (11059867161) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11059867161 : Int) * (11059867161 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (122320661618966199921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G006082P01AtanDown * q11EdgeS001G006082P01AtanDown) = N3.frac (122320661618966199921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P01AtanDown ^ 2) = (q11EdgeS001G006082P01AtanDown * q11EdgeS001G006082P01AtanDown) := pow_two q11EdgeS001G006082P01AtanDown
  have hBridge10 : (q11EdgeS001G006082P01AtanDown ^ 2) = N3.frac (122320661618966199921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (27384140054494133766317551315874345127765085642226547422475262405700632354393275385282871528233943601 : Int) * (122320661618966199921 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (3349646129332155570553062248183395852723011255745957080015104185087162036591204715028339532096662303392850191994804655521 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082P01AtanP5 * (q11EdgeS001G006082P01AtanDown ^ 2)) = N3.frac (3349646129332155570553062248183395852723011255745957080015104185087162036591204715028339532096662303392850191994804655521) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3349646129332155570553062248183395852723011255745957080015104185087162036591204715028339532096662303392850191994804655521 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (3349646129332155570553062248183395852723011255745957080015104185087162036591204715028339532096662303392850191994804655521 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G006082P01AtanP5 * (q11EdgeS001G006082P01AtanDown ^ 2)) = q11EdgeS001G006082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P01AtanDown ^ 2) 5 q11EdgeS001G006082P01AtanP5 q11EdgeS001G006082P01AtanP6 q11EdgeS001G006082P01AtanP5_exact hBridge19
def q11EdgeS001G006082P01AtanSeries : QI := ⟨((1470617669437634139879105428255904197799517947783615728654915807109651623445649350018918626746070890238073864548559997895560543431754278442921336304193 : Rat) / (715 * 2 ^ 494)), ((1470617669470894283978002934512302543419806529609599243989398189358521774415350421513296342147381387727468198601958388454395583003940181956175520009663 : Rat) / (715 * 2 ^ 494))⟩
def q11EdgeS001G006082P01AtanShifted : QI := ⟨((1470617669437634139879105428255904197799517947783615728654915807109651623445649350018918626746070890238073864548559997895560543431754278442921336304193 : Rat) / (715 * 2 ^ 494)), ((1470617669470894283978002934512302543419806529609599243989398189358521774415350421513296342147381387727468198601958388454395583003940181956175520009663 : Rat) / (715 * 2 ^ 494))⟩
def q11EdgeS001G006082P01AtanPositive : QI := ⟨((1067605280409248686720125156956534445826144768188554906784128432081013500441654918811361224998844198572964973313540857566037675520377661218831170282227596713601829501 : Rat) / (13637542724609375 * 2 ^ 494)), ((1067605280409883073627354524398557663893133839081789401693945820072719527915004381325458871505818473498265132755811435818585613875697138860028082645191040791619794307 : Rat) / (13637542724609375 * 2 ^ 494))⟩
def q11EdgeS001G006082P01AtanValue : QI := ⟨((841446603735 : Rat) / 549755813888), ((105180825467 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_d2a31a777e4b8aab : q11EdgeS001G006082P01AtanSeries.lo = N3.frac (1470617669437634139879105428255904197799517947783615728654915807109651623445649350018918626746070890238073864548559997895560543431754278442921336304193) (((715 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G006082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f44e06a9de41eb12 : q11EdgeS001G006082P01AtanSeries.hi = N3.frac (1470617669470894283978002934512302543419806529609599243989398189358521774415350421513296342147381387727468198601958388454395583003940181956175520009663) (((715 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G006082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P01AtanSeries_exact : atser q11EdgeS001G006082P01AtanRatio = q11EdgeS001G006082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G006082P01AtanRatio q11EdgeS001G006082P01AtanDown q11EdgeS001G006082P01AtanUp q11EdgeS001G006082P01AtanH0 q11EdgeS001G006082P01AtanP6 q11EdgeS001G006082P01AtanSeries
    q11EdgeS001G006082P01AtanDown_exact q11EdgeS001G006082P01AtanUp_exact q11EdgeS001G006082P01AtanH0_exact q11EdgeS001G006082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082P01AtanDown = N3.frac (11059867161) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G006082P01AtanUp = N3.frac (44239468645) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G006082P01AtanH0 = N3.frac (135371376881109934887052620529481473679607929012880768450844225374875968332859581621435370135876341857840934869546251) (((55 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_743938651ca692cb
  have hBridge7 : q11EdgeS001G006082P01AtanP6 = N3.frac (3349646129332155570553062248183395852723011255745957080015104185087162036591204715028339532096662303392850191994804655521) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_f2a757a28c6b6a59
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (11059867161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11059867161 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G006082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (11059867161 : Int) * (135371376881109934887052620529481473679607929012880768450844225374875968332859581621435370135876341857840934869546251 : Int) * (((55 * 2 ^ 418 : Nat) : Int) : Int) = (1497189445706742370088161521873006583106981569444779156997936890950073636612669603999112183849658861270344685925234400405563411 : Int) * 274877906944 * ((55 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G006082P01AtanDown * q11EdgeS001G006082P01AtanH0) = N3.frac (1497189445706742370088161521873006583106981569444779156997936890950073636612669603999112183849658861270344685925234400405563411) (((55 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (11059867161 : Int) * (3349646129332155570553062248183395852723011255745957080015104185087162036591204715028339532096662303392850191994804655521 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (37046641226771466256103031766672371696994824616458083267774500160639169331180945409170295575393980887001202720635885092206625245881 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G006082P01AtanDown * q11EdgeS001G006082P01AtanP6) = N3.frac (37046641226771466256103031766672371696994824616458083267774500160639169331180945409170295575393980887001202720635885092206625245881) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (37046641226771466256103031766672371696994824616458083267774500160639169331180945409170295575393980887001202720635885092206625245881 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (37046641226771466256103031766672371696994824616458083267774500160639169331180945409170295575393980887001202720635885092206625245881 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G006082P01AtanDown * q11EdgeS001G006082P01AtanP6) / (13 : Rat)) = N3.frac (37046641226771466256103031766672371696994824616458083267774500160639169331180945409170295575393980887001202720635885092206625245881) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : ((1497189445706742370088161521873006583106981569444779156997936890950073636612669603999112183849658861270344685925234400405563411 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (37046641226771466256103031766672371696994824616458083267774500160639169331180945409170295575393980887001202720635885092206625245881 : Int) * ((55 * 2 ^ 418 : Nat) : Int)) * (((715 * 2 ^ 494 : Nat) : Int) : Int) = (1470617669437634139879105428255904197799517947783615728654915807109651623445649350018918626746070890238073864548559997895560543431754278442921336304193 : Int) * ((55 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G006082P01AtanDown * q11EdgeS001G006082P01AtanH0) - ((q11EdgeS001G006082P01AtanDown * q11EdgeS001G006082P01AtanP6) / (13 : Rat))) = N3.frac (1470617669437634139879105428255904197799517947783615728654915807109651623445649350018918626746070890238073864548559997895560543431754278442921336304193) (((715 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt37 : ((1497189445706742370088161521873006583106981569444779156997936890950073636612669603999112183849658861270344685925234400405563411 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (37046641226771466256103031766672371696994824616458083267774500160639169331180945409170295575393980887001202720635885092206625245881 : Int) * ((55 * 2 ^ 418 : Nat) : Int)) * (((715 * 2 ^ 494 : Nat) : Int) : Int) = (1470617669437634143954235963200765485970851442117576615324346514920040782900844367689227253175974885246806377841897895465692842701701638585650113351103 : Int) * ((55 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G006082P01AtanDown * q11EdgeS001G006082P01AtanH0) + ((q11EdgeS001G006082P01AtanDown * q11EdgeS001G006082P01AtanP6) / (13 : Rat))) = N3.frac (1470617669437634143954235963200765485970851442117576615324346514920040782900844367689227253175974885246806377841897895465692842701701638585650113351103) (((715 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((44239468645 : Int) * 274877906944 - (11059867161 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS001G006082P01AtanUp - q11EdgeS001G006082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt47 : ((1470617669437634143954235963200765485970851442117576615324346514920040782900844367689227253175974885246806377841897895465692842701701638585650113351103 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 494 : Nat) : Int)) * (((715 * 2 ^ 494 : Nat) : Int) : Int) = (1470617669470894283978002934512302543419806529609599243989398189358521774415350421513296342147381387727468198601958388454395583003940181956175520009663 : Int) * ((715 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G006082P01AtanDown * q11EdgeS001G006082P01AtanH0) + ((q11EdgeS001G006082P01AtanDown * q11EdgeS001G006082P01AtanP6) / (13 : Rat))) + (q11EdgeS001G006082P01AtanUp - q11EdgeS001G006082P01AtanDown)) = N3.frac (1470617669470894283978002934512302543419806529609599243989398189358521774415350421513296342147381387727468198601958388454395583003940181956175520009663) (((715 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G006082P01AtanSeries.lo = N3.frac (1470617669437634139879105428255904197799517947783615728654915807109651623445649350018918626746070890238073864548559997895560543431754278442921336304193) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d2a31a777e4b8aab
  have hBridge52 : q11EdgeS001G006082P01AtanSeries.hi = N3.frac (1470617669470894283978002934512302543419806529609599243989398189358521774415350421513296342147381387727468198601958388454395583003940181956175520009663) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f44e06a9de41eb12
  have hInt53 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt54 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (1470617669437634139879105428255904197799517947783615728654915807109651623445649350018918626746070890238073864548559997895560543431754278442921336304193 : Int) * ((715 * 2 ^ 494 : Nat) : Int) = (1470617669437634139879105428255904197799517947783615728654915807109651623445649350018918626746070890238073864548559997895560543431754278442921336304193 : Int) * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G006082P01AtanDown * q11EdgeS001G006082P01AtanH0) - ((q11EdgeS001G006082P01AtanDown * q11EdgeS001G006082P01AtanP6) / (13 : Rat))) = q11EdgeS001G006082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt58 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (1470617669470894283978002934512302543419806529609599243989398189358521774415350421513296342147381387727468198601958388454395583003940181956175520009663 : Int) * ((715 * 2 ^ 494 : Nat) : Int) = (1470617669470894283978002934512302543419806529609599243989398189358521774415350421513296342147381387727468198601958388454395583003940181956175520009663 : Int) * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G006082P01AtanDown * q11EdgeS001G006082P01AtanH0) + ((q11EdgeS001G006082P01AtanDown * q11EdgeS001G006082P01AtanP6) / (13 : Rat))) + (q11EdgeS001G006082P01AtanUp - q11EdgeS001G006082P01AtanDown)) = q11EdgeS001G006082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_968c6066955918e3 : q11EdgeS001G006082P01AtanShifted.lo = N3.frac (1470617669437634139879105428255904197799517947783615728654915807109651623445649350018918626746070890238073864548559997895560543431754278442921336304193) (((715 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G006082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1cabce18aefbaa8a : q11EdgeS001G006082P01AtanShifted.hi = N3.frac (1470617669470894283978002934512302543419806529609599243989398189358521774415350421513296342147381387727468198601958388454395583003940181956175520009663) (((715 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G006082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P01AtanShifted_exact : atanS q11EdgeS001G006082P01AtanReduced = q11EdgeS001G006082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G006082P01AtanReduced q11EdgeS001G006082P01AtanRatio q11EdgeS001G006082P01AtanIndex q11EdgeS001G006082P01AtanSeries q11EdgeS001G006082P01AtanShifted
    q11EdgeS001G006082P01AtanIndex_exact q11EdgeS001G006082P01AtanRatio_exact q11EdgeS001G006082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082P01AtanSeries.lo = N3.frac (1470617669437634139879105428255904197799517947783615728654915807109651623445649350018918626746070890238073864548559997895560543431754278442921336304193) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d2a31a777e4b8aab
  have hBridge5 : q11EdgeS001G006082P01AtanSeries.hi = N3.frac (1470617669470894283978002934512302543419806529609599243989398189358521774415350421513296342147381387727468198601958388454395583003940181956175520009663) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f44e06a9de41eb12
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt8 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt9 : ((0 : Int) * ((715 * 2 ^ 494 : Nat) : Int) + (1470617669437634139879105428255904197799517947783615728654915807109651623445649350018918626746070890238073864548559997895560543431754278442921336304193 : Int) * 1) * (((715 * 2 ^ 494 : Nat) : Int) : Int) = (1470617669437634139879105428255904197799517947783615728654915807109651623445649350018918626746070890238073864548559997895560543431754278442921336304193 : Int) * 1 * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G006082P01AtanSeries.lo) = N3.frac (1470617669437634139879105428255904197799517947783615728654915807109651623445649350018918626746070890238073864548559997895560543431754278442921336304193) (((715 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt13 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt14 : ((0 : Int) * ((715 * 2 ^ 494 : Nat) : Int) + (1470617669470894283978002934512302543419806529609599243989398189358521774415350421513296342147381387727468198601958388454395583003940181956175520009663 : Int) * 1) * (((715 * 2 ^ 494 : Nat) : Int) : Int) = (1470617669470894283978002934512302543419806529609599243989398189358521774415350421513296342147381387727468198601958388454395583003940181956175520009663 : Int) * 1 * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G006082P01AtanSeries.hi) = N3.frac (1470617669470894283978002934512302543419806529609599243989398189358521774415350421513296342147381387727468198601958388454395583003940181956175520009663) (((715 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G006082P01AtanShifted.lo = N3.frac (1470617669437634139879105428255904197799517947783615728654915807109651623445649350018918626746070890238073864548559997895560543431754278442921336304193) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_968c6066955918e3
  have hBridge17 : q11EdgeS001G006082P01AtanShifted.hi = N3.frac (1470617669470894283978002934512302543419806529609599243989398189358521774415350421513296342147381387727468198601958388454395583003940181956175520009663) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1cabce18aefbaa8a
  have hInt18 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt19 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt20 : (1470617669437634139879105428255904197799517947783615728654915807109651623445649350018918626746070890238073864548559997895560543431754278442921336304193 : Int) * ((715 * 2 ^ 494 : Nat) : Int) = (1470617669437634139879105428255904197799517947783615728654915807109651623445649350018918626746070890238073864548559997895560543431754278442921336304193 : Int) * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G006082P01AtanSeries.lo) = q11EdgeS001G006082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt23 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt24 : (1470617669470894283978002934512302543419806529609599243989398189358521774415350421513296342147381387727468198601958388454395583003940181956175520009663 : Int) * ((715 * 2 ^ 494 : Nat) : Int) = (1470617669470894283978002934512302543419806529609599243989398189358521774415350421513296342147381387727468198601958388454395583003940181956175520009663 : Int) * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G006082P01AtanSeries.hi) = q11EdgeS001G006082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G006082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_2ae09ddc49ab60c6 : q11EdgeS001G006082P01AtanPositive.lo = N3.frac (1067605280409248686720125156956534445826144768188554906784128432081013500441654918811361224998844198572964973313540857566037675520377661218831170282227596713601829501) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G006082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8aebdd7dcbe93057 : q11EdgeS001G006082P01AtanPositive.hi = N3.frac (1067605280409883073627354524398557663893133839081789401693945820072719527915004381325458871505818473498265132755811435818585613875697138860028082645191040791619794307) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G006082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P01AtanPositive_exact : atanP q11EdgeS001G006082P01AtanMagnitude = q11EdgeS001G006082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G006082P01AtanMagnitude q11EdgeS001G006082P01AtanReduced q11EdgeS001G006082P01AtanShifted q11EdgeS001G006082P01AtanPositive
    q11EdgeS001G006082P01AtanReduced_exact q11EdgeS001G006082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082P01AtanMagnitude = N3.frac (725261207417492369849) (29181292525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (29181292525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29181292524999999999 rfl
  have hInt7 : (1 : Int) * 29181292525000000000 < (725261207417492369849 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 696079914892492369848 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G006082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G006082P01AtanShifted.lo = N3.frac (1470617669437634139879105428255904197799517947783615728654915807109651623445649350018918626746070890238073864548559997895560543431754278442921336304193) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_968c6066955918e3
  have hBridge24 : q11EdgeS001G006082P01AtanShifted.hi = N3.frac (1470617669470894283978002934512302543419806529609599243989398189358521774415350421513296342147381387727468198601958388454395583003940181956175520009663) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1cabce18aefbaa8a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt33 : ((157079632679489661923 : Int) * ((715 * 2 ^ 494 : Nat) : Int) - (1470617669470894283978002934512302543419806529609599243989398189358521774415350421513296342147381387727468198601958388454395583003940181956175520009663 : Int) * 100000000000000000000) * (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) = (1067605280409248686720125156956534445826144768188554906784128432081013500441654918811361224998844198572964973313540857566037675520377661218831170282227596713601829501 : Int) * 100000000000000000000 * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G006082P01AtanShifted.hi) = N3.frac (1067605280409248686720125156956534445826144768188554906784128432081013500441654918811361224998844198572964973313540857566037675520377661218831170282227596713601829501) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt42 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt43 : ((314159265358979323847 : Int) * ((715 * 2 ^ 494 : Nat) : Int) - (1470617669437634139879105428255904197799517947783615728654915807109651623445649350018918626746070890238073864548559997895560543431754278442921336304193 : Int) * 200000000000000000000) * (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) = (1067605280409883073627354524398557663893133839081789401693945820072719527915004381325458871505818473498265132755811435818585613875697138860028082645191040791619794307 : Int) * 200000000000000000000 * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G006082P01AtanShifted.lo) = N3.frac (1067605280409883073627354524398557663893133839081789401693945820072719527915004381325458871505818473498265132755811435818585613875697138860028082645191040791619794307) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G006082P01AtanPositive.lo = N3.frac (1067605280409248686720125156956534445826144768188554906784128432081013500441654918811361224998844198572964973313540857566037675520377661218831170282227596713601829501) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2ae09ddc49ab60c6
  have hBridge46 : q11EdgeS001G006082P01AtanPositive.hi = N3.frac (1067605280409883073627354524398557663893133839081789401693945820072719527915004381325458871505818473498265132755811435818585613875697138860028082645191040791619794307) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8aebdd7dcbe93057
  have hInt47 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt48 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt49 : (1067605280409248686720125156956534445826144768188554906784128432081013500441654918811361224998844198572964973313540857566037675520377661218831170282227596713601829501 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) = (1067605280409248686720125156956534445826144768188554906784128432081013500441654918811361224998844198572964973313540857566037675520377661218831170282227596713601829501 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G006082P01AtanShifted.hi) = q11EdgeS001G006082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt52 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt53 : (1067605280409883073627354524398557663893133839081789401693945820072719527915004381325458871505818473498265132755811435818585613875697138860028082645191040791619794307 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) = (1067605280409883073627354524398557663893133839081789401693945820072719527915004381325458871505818473498265132755811435818585613875697138860028082645191040791619794307 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G006082P01AtanShifted.lo) = q11EdgeS001G006082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G006082P01AtanValue_exact : atanI q11EdgeS001G006082P01AtanArgument = q11EdgeS001G006082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G006082P01AtanArgument q11EdgeS001G006082P01AtanMagnitude q11EdgeS001G006082P01AtanPositive q11EdgeS001G006082P01AtanValue
    q11EdgeS001G006082P01AtanMagnitude_exact q11EdgeS001G006082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082P01AtanArgument = N3.frac (725261207417492369849) (29181292525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (29181292525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29181292524999999999 rfl
  have hInt7 : (0 : Int) * 29181292525000000000 ≤ (725261207417492369849 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 725261207417492369849 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G006082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G006082P01AtanPositive.lo = N3.frac (1067605280409248686720125156956534445826144768188554906784128432081013500441654918811361224998844198572964973313540857566037675520377661218831170282227596713601829501) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2ae09ddc49ab60c6
  have hBridge10 : q11EdgeS001G006082P01AtanPositive.hi = N3.frac (1067605280409883073627354524398557663893133839081789401693945820072719527915004381325458871505818473498265132755811435818585613875697138860028082645191040791619794307) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8aebdd7dcbe93057
  have hInt11 : 0 < ((13637542724609375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt12 : (1682893207470 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) ≤ (1067605280409248686720125156956534445826144768188554906784128432081013500441654918811361224998844198572964973313540857566037675520377661218831170282227596713601829501 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 459216812602065745452889043744099778261801925014469694793337468047310064839626668353404920111136524176086774225129616201640653823087823807404521880815634576127819776 rfl
  have hInt13 : (1067605280409248686720125156956534445826144768188554906784128432081013500441654918811361224998844198572964973313540857566037675520377661218831170282227596713601829501 : Int) * 1099511627776 < ((1682893207470 : Int)+1) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 238298879109163768746436587287810818178900472487234796726755415118983933052914712392225974792112463129937055697309676101561003242753152440719689319184365423872180223 rfl
  have hBridge14 : (rdn q11EdgeS001G006082P01AtanPositive.lo) = N3.frac (1682893207470) 1099511627776 := root129_rdn_cert (1682893207470 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((13637542724609375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt16 : ((1682893207472 : Int)-1) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) < (1067605280409883073627354524398557663893133839081789401693945820072719527915004381325458871505818473498265132755811435818585613875697138860028082645191040791619794307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 459216901898380329623329216333154730843221331479267796942494439374060054717281946301699584882006650633322740194459644428662126547700836706435244085495658191867871231 rfl
  have hInt17 : (1067605280409883073627354524398557663893133839081789401693945820072719527915004381325458871505818473498265132755811435818585613875697138860028082645191040791619794307 : Int) * 1099511627776 ≤ (1682893207472 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 238298789812849184575996414698755865597481066022436694577598443792233943175259434443931310021242336672701089727979647874539530518140139541688967114504341808132128768 rfl
  have hBridge18 : (rup q11EdgeS001G006082P01AtanPositive.hi) = N3.frac (1682893207472) 1099511627776 := root129_rup_cert (1682893207472 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G006082P01AtanValue.lo = N3.frac (841446603735) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G006082P01AtanValue.hi = N3.frac (105180825467) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1682893207470 : Int) * 549755813888 = (841446603735 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G006082P01AtanPositive.lo) = q11EdgeS001G006082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1682893207472 : Int) * 68719476736 = (105180825467 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G006082P01AtanPositive.hi) = q11EdgeS001G006082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G006082P01 : EV := ⟨⟨((-256986210515 : Rat) / 549755813888), ((-513972421027 : Rat) / 1099511627776)⟩, ⟨((1556760128077 : Rat) / 2199023255552), ((1556760128079 : Rat) / 2199023255552)⟩, ⟨((841446603735 : Rat) / 549755813888), ((105180825467 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS001G006082P01AtU_exact : edge q11EdgeS001G006082P01U q11EdgeS001G006082Y = q11EdgeS001G006082P01 := by
  refine q11Edge082_exact q11EdgeS001G006082P01U q11EdgeS001G006082Y q11EdgeS001G006082P01LogArgument q11EdgeS001G006082P01AtanArgument q11EdgeS001G006082P01LogValue q11EdgeS001G006082P01AtanValue q11EdgeS001G006082P01
    q11EdgeS001G006082P01LogArgument_exact q11EdgeS001G006082P01AtanArgument_exact q11EdgeS001G006082P01LogValue_exact q11EdgeS001G006082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082P01U = N3.frac (5076828451922446588943) (2503182688647283722500) := rfl
  have hBridge5 : q11EdgeS001G006082Y = N3.frac (81707619070000000) (1001273075458913489) := rfl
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
  have hInt17 : 0 < (2503182688647283722500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2503182688647283722499 rfl
  have hInt18 : (0 : Int) * 2503182688647283722500 ≤ (5076828451922446588943 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5076828451922446588943 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G006082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001273075458913489 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001273075458913488 rfl
  have hInt22 : (0 : Int) * 1001273075458913489 ≤ (81707619070000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 81707619070000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G006082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G006082P01LogValue.lo = N3.frac (1556760128077) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G006082P01LogValue.hi = N3.frac (1556760128079) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1556760128077 : Int) * (2199023255552 : Int) = (1556760128077 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P01LogValue.lo) = N3.frac (1556760128077) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1556760128079 : Int) * (2199023255552 : Int) = (1556760128079 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P01LogValue.hi) = N3.frac (1556760128079) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G006082P01AtanValue.lo = N3.frac (841446603735) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G006082P01AtanValue.hi = N3.frac (105180825467) (68719476736) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1556760128077 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-642263127475 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P01LogValue.lo) - (1 : Rat)) = N3.frac (-642263127475) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2503182688647283722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (220182277809222329699750694092800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5076828451922446588943 : Int) * (-642263127475 : Int) * (220182277809222329699750694092800 : Int) = (-130426388767430928894727077380357 : Int) * 2503182688647283722500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G006082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P01LogValue.lo) - (1 : Rat))) = N3.frac (-130426388767430928894727077380357) (220182277809222329699750694092800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001273075458913489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4300435113461373626948255744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (81707619070000000 : Int) * (841446603735 : Int) * (4300435113461373626948255744 : Int) = (537129676294723587706640625 : Int) * 1001273075458913489 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G006082Y * q11EdgeS001G006082P01AtanValue.lo) = N3.frac (537129676294723587706640625) (4300435113461373626948255744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (220182277809222329699750694092800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4300435113461373626948255744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (220182277809222329699750694092800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-130426388767430928894727077380357 : Int) * 4300435113461373626948255744 + (537129676294723587706640625 : Int) * 220182277809222329699750694092800) * (220182277809222329699750694092800 : Int) = (-102925349341141081204147077380357 : Int) * 220182277809222329699750694092800 * 4300435113461373626948255744 := rfl
  have hBridge57 : ((q11EdgeS001G006082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G006082Y * q11EdgeS001G006082P01AtanValue.lo)) = N3.frac (-102925349341141081204147077380357) (220182277809222329699750694092800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1556760128079 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-642263127473 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P01LogValue.hi) - (1 : Rat)) = N3.frac (-642263127473) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2503182688647283722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5504556945230558242493767352320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5076828451922446588943 : Int) * (-642263127473 : Int) * (5504556945230558242493767352320000 : Int) = (-3260659719175619565464332041331039 : Int) * 2503182688647283722500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G006082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P01LogValue.hi) - (1 : Rat))) = N3.frac (-3260659719175619565464332041331039) (5504556945230558242493767352320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001273075458913489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (537554389182671703368531968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (81707619070000000 : Int) * (105180825467 : Int) * (537554389182671703368531968 : Int) = (67141209536920241060078125 : Int) * 1001273075458913489 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS001G006082Y * q11EdgeS001G006082P01AtanValue.hi) = N3.frac (67141209536920241060078125) (537554389182671703368531968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5504556945230558242493767352320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (537554389182671703368531968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5504556945230558242493767352320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-3260659719175619565464332041331039 : Int) * 537554389182671703368531968 + (67141209536920241060078125 : Int) * 5504556945230558242493767352320000) * (5504556945230558242493767352320000 : Int) = (-2573133733517556297009132041331039 : Int) * 5504556945230558242493767352320000 * 537554389182671703368531968 := rfl
  have hBridge77 : ((q11EdgeS001G006082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G006082Y * q11EdgeS001G006082P01AtanValue.hi)) = N3.frac (-2573133733517556297009132041331039) (5504556945230558242493767352320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (220182277809222329699750694092800 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-513972421030 : Int) * 220182277809222329699750694092800 ≤ (-102925349341141081204147077380357 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14565937281386018109980533587968 rfl
  have hInt80 : (-102925349341141081204147077380357 : Int) * 1099511627776 < ((-513972421030 : Int)+1) * 220182277809222329699750694092800 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 205616340527836311589770160504831 rfl
  have hBridge81 : (rdn ((q11EdgeS001G006082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G006082Y * q11EdgeS001G006082P01AtanValue.lo))) = N3.frac (-513972421030) 1099511627776 := root129_rdn_cert (-513972421030 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5504556945230558242493767352320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-513972421027 : Int)-1) * 5504556945230558242493767352320000 < (-2573133733517556297009132041331039 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1417483144252623171687452021620735 rfl
  have hInt84 : (-2573133733517556297009132041331039 : Int) * 1099511627776 ≤ (-513972421027 : Int) * 5504556945230558242493767352320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4087073800977935070806315330699264 rfl
  have hBridge85 : (rup ((q11EdgeS001G006082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G006082Y * q11EdgeS001G006082P01AtanValue.hi))) = N3.frac (-513972421027) 1099511627776 := root129_rup_cert (-513972421027 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G006082P01.g.lo = N3.frac (-256986210515) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-513972421030 : Int) * 549755813888 = (-256986210515 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G006082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G006082Y * q11EdgeS001G006082P01AtanValue.lo))) = q11EdgeS001G006082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G006082P01.g.hi = N3.frac (-513972421027) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-513972421027 : Int) * 1099511627776 = (-513972421027 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G006082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G006082Y * q11EdgeS001G006082P01AtanValue.hi))) = q11EdgeS001G006082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G006082P01.l.lo = N3.frac (1556760128077) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1556760128077 : Int) * 2199023255552 = (1556760128077 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P01LogValue.lo) = q11EdgeS001G006082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G006082P01.l.hi = N3.frac (1556760128079) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1556760128079 : Int) * 2199023255552 = (1556760128079 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P01LogValue.hi) = q11EdgeS001G006082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G006082P01.a.lo = N3.frac (841446603735) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (841446603735 : Int) * 549755813888 = (841446603735 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G006082P01AtanValue.lo = q11EdgeS001G006082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G006082P01.a.hi = N3.frac (105180825467) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (105180825467 : Int) * 68719476736 = (105180825467 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS001G006082P01AtanValue.hi = q11EdgeS001G006082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G006082P01_exact : edge (q11EdgeS001G006082X - pinnedEdge 1) q11EdgeS001G006082Y = q11EdgeS001G006082P01 := by
  rw [q11EdgeS001G006082P01U_exact]
  exact q11EdgeS001G006082P01AtU_exact

end Li2Lean.P0.Q11Data
end
