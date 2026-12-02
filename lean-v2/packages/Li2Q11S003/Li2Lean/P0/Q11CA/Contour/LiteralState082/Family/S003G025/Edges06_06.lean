/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G025.Coordinates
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
def q11EdgeS003G025082P06U : Rat := ((6888875995119216650961 : Rat) / 5124434015719686445000)
def q11EdgeS003G025082P06LogArgument : Rat := ((50719334585307815906155765772256356902223521 : Rat) / 26259823981464991623302801929116738025000000)
def q11EdgeS003G025082P06AtanArgument : Rat := ((6888875995119216650961 : Rat) / 1806300669650000000000)
theorem q11EdgeS003G025082P06U_exact : q11EdgeS003G025082X - pinnedEdge 6 = q11EdgeS003G025082P06U := by
  have hBridge1 : q11EdgeS003G025082X = N3.frac (12013310010838903095961) (5124434015719686445000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12013310010838903095961 : Int) * 32 - (32 : Int) * 5124434015719686445000) * (5124434015719686445000 : Int) = (6888875995119216650961 : Int) * 5124434015719686445000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G025082X - pinnedEdge 6) = N3.frac (6888875995119216650961) (5124434015719686445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G025082P06U = N3.frac (6888875995119216650961) (5124434015719686445000) := rfl
  have hInt9 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6888875995119216650961 : Int) * 5124434015719686445000 = (6888875995119216650961 : Int) * 5124434015719686445000 := rfl
  have hBridge12 : (q11EdgeS003G025082X - pinnedEdge 6) = q11EdgeS003G025082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G025082P06LogArgument_exact : q11EdgeS003G025082P06U ^ 2 + q11EdgeS003G025082Y ^ 2 = q11EdgeS003G025082P06LogArgument := by
  have hBridge1 : q11EdgeS003G025082P06U = N3.frac (6888875995119216650961) (5124434015719686445000) := rfl
  have hInt2 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (26259823981464991623302801929116738025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6888875995119216650961 : Int) * (6888875995119216650961 : Int) * (26259823981464991623302801929116738025000000 : Int) = (47456612476129777475033265772256356902223521 : Int) * 5124434015719686445000 * 5124434015719686445000 := rfl
  have hBridge6 : (q11EdgeS003G025082P06U * q11EdgeS003G025082P06U) = N3.frac (47456612476129777475033265772256356902223521) (26259823981464991623302801929116738025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P06U ^ 2) = (q11EdgeS003G025082P06U * q11EdgeS003G025082P06U) := pow_two q11EdgeS003G025082P06U
  have hBridge8 : (q11EdgeS003G025082P06U ^ 2) = N3.frac (47456612476129777475033265772256356902223521) (26259823981464991623302801929116738025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082Y = N3.frac (361260133930000000) (1024886803143937289) := rfl
  have hInt10 : (1024886803143937289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1024886803143937289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1050392959258599664932112077164669521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (361260133930000000 : Int) * (361260133930000000 : Int) * (1050392959258599664932112077164669521 : Int) = (130508884367121537244900000000000000 : Int) * 1024886803143937289 * 1024886803143937289 := rfl
  have hBridge14 : (q11EdgeS003G025082Y * q11EdgeS003G025082Y) = N3.frac (130508884367121537244900000000000000) (1050392959258599664932112077164669521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G025082Y ^ 2) = (q11EdgeS003G025082Y * q11EdgeS003G025082Y) := pow_two q11EdgeS003G025082Y
  have hBridge16 : (q11EdgeS003G025082Y ^ 2) = N3.frac (130508884367121537244900000000000000) (1050392959258599664932112077164669521) := hBridge15.trans hBridge14
  have hInt17 : (26259823981464991623302801929116738025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1050392959258599664932112077164669521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (26259823981464991623302801929116738025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((47456612476129777475033265772256356902223521 : Int) * 1050392959258599664932112077164669521 + (130508884367121537244900000000000000 : Int) * 26259823981464991623302801929116738025000000) * (26259823981464991623302801929116738025000000 : Int) = (50719334585307815906155765772256356902223521 : Int) * 26259823981464991623302801929116738025000000 * 1050392959258599664932112077164669521 := rfl
  have hBridge21 : ((q11EdgeS003G025082P06U ^ 2) + (q11EdgeS003G025082Y ^ 2)) = N3.frac (50719334585307815906155765772256356902223521) (26259823981464991623302801929116738025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G025082P06LogArgument = N3.frac (50719334585307815906155765772256356902223521) (26259823981464991623302801929116738025000000) := rfl
  have hInt23 : (26259823981464991623302801929116738025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (26259823981464991623302801929116738025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50719334585307815906155765772256356902223521 : Int) * 26259823981464991623302801929116738025000000 = (50719334585307815906155765772256356902223521 : Int) * 26259823981464991623302801929116738025000000 := rfl
  have hBridge26 : ((q11EdgeS003G025082P06U ^ 2) + (q11EdgeS003G025082Y ^ 2)) = q11EdgeS003G025082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G025082P06AtanArgument_exact : q11EdgeS003G025082P06U / q11EdgeS003G025082Y = q11EdgeS003G025082P06AtanArgument := by
  have hBridge1 : q11EdgeS003G025082P06U = N3.frac (6888875995119216650961) (5124434015719686445000) := rfl
  have hBridge2 : q11EdgeS003G025082Y = N3.frac (361260133930000000) (1024886803143937289) := rfl
  have hInt3 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1024886803143937289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1806300669650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (361260133930000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6888875995119216650961 : Int) * 1024886803143937289 * (1806300669650000000000 : Int) = (6888875995119216650961 : Int) * 5124434015719686445000 * (361260133930000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G025082P06U / q11EdgeS003G025082Y) = N3.frac (6888875995119216650961) (1806300669650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G025082P06AtanArgument = N3.frac (6888875995119216650961) (1806300669650000000000) := rfl
  have hInt10 : (1806300669650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1806300669650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6888875995119216650961 : Int) * 1806300669650000000000 = (6888875995119216650961 : Int) * 1806300669650000000000 := rfl
  have hBridge13 : (q11EdgeS003G025082P06U / q11EdgeS003G025082Y) = q11EdgeS003G025082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G025082P06LogK : Int := 1
def q11EdgeS003G025082P06LogDown : Rat := ((1061821628525 : Rat) / 1099511627776)
def q11EdgeS003G025082P06LogUp : Rat := ((530910814263 : Rat) / 549755813888)
def q11EdgeS003G025082P06LogY : Rat := ((-37689999251 : Rat) / 2161333256301)
theorem q11EdgeS003G025082P06LogK_exact : logRed q11EdgeS003G025082P06LogArgument = q11EdgeS003G025082P06LogK := by
  have hBridge1 : q11EdgeS003G025082P06LogArgument = N3.frac (50719334585307815906155765772256356902223521) (26259823981464991623302801929116738025000000) := rfl
  have hInt2 : (26259823981464991623302801929116738025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (12493289219775563514664346956748551418718881 : Int) * 50719334585307815906155765772256356902223521 + (-24130067149576746378684857810312955625409605 : Int) * 26259823981464991623302801929116738025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G025082P06LogArgument.num = (50719334585307815906155765772256356902223521 : Int) ∧ q11EdgeS003G025082P06LogArgument.den = (26259823981464991623302801929116738025000000 : Nat) := N3.canonical hInt2 (12493289219775563514664346956748551418718881) (-24130067149576746378684857810312955625409605) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 50719334585307815906155765772256356902223521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (50719334585307815906155765772256356902223521 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 50719334585307815906155765772256356902223521 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 26259823981464991623302801929116738025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (26259823981464991623302801929116738025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 26259823981464991623302801929116738025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (26259823981464991623302801929116738025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (52519647962929983246605603858233476050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50719334585307815906155765772256356902223521 : Int) * 1 * (52519647962929983246605603858233476050000000 : Int) = (50719334585307815906155765772256356902223521 : Int) * 26259823981464991623302801929116738025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G025082P06LogArgument / pow2z (1 : Int)) = N3.frac (50719334585307815906155765772256356902223521) (52519647962929983246605603858233476050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (52519647962929983246605603858233476050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52519647962929983246605603858233476049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (50719334585307815906155765772256356902223521 : Int) * 3 ≤ (4 : Int) * 52519647962929983246605603858233476050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57920588095796485267955118116164833493329437 rfl
  have hBridge42 : (q11EdgeS003G025082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (52519647962929983246605603858233476050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52519647962929983246605603858233476049999999 rfl
  have hInt45 : (2 : Int) * 52519647962929983246605603858233476050000000 ≤ (50719334585307815906155765772256356902223521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47118707830063481225256089600302118606670563 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G025082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G025082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G025082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 50719334585307815906155765772256356902223521 : Int) - (Nat.log2 26259823981464991623302801929116738025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G025082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS003G025082P06LogDown_exact : rdn (q11EdgeS003G025082P06LogArgument / pow2z q11EdgeS003G025082P06LogK) = q11EdgeS003G025082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G025082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G025082P06LogK]
  have hBridge8 : pow2z q11EdgeS003G025082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082P06LogArgument = N3.frac (50719334585307815906155765772256356902223521) (26259823981464991623302801929116738025000000) := rfl
  have hInt10 : (26259823981464991623302801929116738025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (52519647962929983246605603858233476050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (50719334585307815906155765772256356902223521 : Int) * 1 * (52519647962929983246605603858233476050000000 : Int) = (50719334585307815906155765772256356902223521 : Int) * 26259823981464991623302801929116738025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082P06LogArgument / pow2z q11EdgeS003G025082P06LogK) = N3.frac (50719334585307815906155765772256356902223521) (52519647962929983246605603858233476050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (52519647962929983246605603858233476050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1061821628525 : Int) * 52519647962929983246605603858233476050000000 ≤ (50719334585307815906155765772256356902223521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49356959530941515720879908844812122254119296 rfl
  have hInt18 : (50719334585307815906155765772256356902223521 : Int) * 1099511627776 < ((1061821628525 : Int)+1) * 52519647962929983246605603858233476050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3162688431988467525725695013421353795880703 rfl
  have hBridge19 : (rdn (q11EdgeS003G025082P06LogArgument / pow2z q11EdgeS003G025082P06LogK)) = N3.frac (1061821628525) 1099511627776 := root129_rdn_cert (1061821628525 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G025082P06LogDown = N3.frac (1061821628525) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1061821628525 : Int) * 1099511627776 = (1061821628525 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G025082P06LogArgument / pow2z q11EdgeS003G025082P06LogK)) = q11EdgeS003G025082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G025082P06LogUp_exact : rup (q11EdgeS003G025082P06LogArgument / pow2z q11EdgeS003G025082P06LogK) = q11EdgeS003G025082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G025082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G025082P06LogK]
  have hBridge8 : pow2z q11EdgeS003G025082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082P06LogArgument = N3.frac (50719334585307815906155765772256356902223521) (26259823981464991623302801929116738025000000) := rfl
  have hInt10 : (26259823981464991623302801929116738025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (52519647962929983246605603858233476050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (50719334585307815906155765772256356902223521 : Int) * 1 * (52519647962929983246605603858233476050000000 : Int) = (50719334585307815906155765772256356902223521 : Int) * 26259823981464991623302801929116738025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082P06LogArgument / pow2z q11EdgeS003G025082P06LogK) = N3.frac (50719334585307815906155765772256356902223521) (52519647962929983246605603858233476050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (52519647962929983246605603858233476050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1061821628526 : Int)-1) * 52519647962929983246605603858233476050000000 < (50719334585307815906155765772256356902223521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49356959530941515720879908844812122254119295 rfl
  have hInt18 : (50719334585307815906155765772256356902223521 : Int) * 1099511627776 ≤ (1061821628526 : Int) * 52519647962929983246605603858233476050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3162688431988467525725695013421353795880704 rfl
  have hBridge19 : (rup (q11EdgeS003G025082P06LogArgument / pow2z q11EdgeS003G025082P06LogK)) = N3.frac (1061821628526) 1099511627776 := root129_rup_cert (1061821628526 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G025082P06LogUp = N3.frac (530910814263) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1061821628526 : Int) * 549755813888 = (530910814263 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G025082P06LogArgument / pow2z q11EdgeS003G025082P06LogK)) = q11EdgeS003G025082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G025082P06LogY_exact : logCoordinate q11EdgeS003G025082P06LogDown = q11EdgeS003G025082P06LogY := by
  have hBridge1 : q11EdgeS003G025082P06LogDown = N3.frac (1061821628525) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1061821628525 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-37689999251 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G025082P06LogDown - (1 : Rat)) = N3.frac (-37689999251) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1061821628525 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2161333256301 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G025082P06LogDown + (1 : Rat)) = N3.frac (2161333256301) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2161333256301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2161333256301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-37689999251 : Int) * 1099511627776 * (2161333256301 : Int) = (-37689999251 : Int) * 1099511627776 * (2161333256301 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G025082P06LogDown - (1 : Rat)) / (q11EdgeS003G025082P06LogDown + (1 : Rat))) = N3.frac (-37689999251) (2161333256301) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G025082P06LogDown = ((q11EdgeS003G025082P06LogDown - (1 : Rat)) / (q11EdgeS003G025082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G025082P06LogDown = N3.frac (-37689999251) (2161333256301) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G025082P06LogY = N3.frac (-37689999251) (2161333256301) := rfl
  have hInt23 : (2161333256301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2161333256301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-37689999251 : Int) * 2161333256301 = (-37689999251 : Int) * 2161333256301 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G025082P06LogDown = q11EdgeS003G025082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G025082P06LogH0 : Rat := ((856489646200697636882854788810134556401643120120756914850402719276877161879695866686853928831987646105861606279420011251087212 : Rat) / 856402821185057440263765173030726962547590661904216284883167290092892968871324247362866997710822026240968835523274898316005385)
def q11EdgeS003G025082P06LogH1 : Rat := ((61121304197114169554701294248243255809885671030009335512904972981007414675601997327419219466037134827 : Rat) / 183330455437079703072829725546217557919077859047243896469950122012572854632865045334272876373607604385)
def q11EdgeS003G025082P06LogH2 : Rat := ((7850828428452691752101640557491502791214265766032215544159090257971128648032 : Rat) / 39245615567051446814229836131729801830973355362712741959046974895672181803385)
def q11EdgeS003G025082P06LogH3 : Rat := ((240094582627028356141028726908171155076453308226471 : Rat) / 1680264566587960703021776388848126450689383055720477)
def q11EdgeS003G025082P06LogH4 : Rat := ((5710862301901265460364180 : Rat) / 51384975892719525718228611)
def q11EdgeS003G025082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G025082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G025082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G025082P06LogP1 : Rat := ((1420536043540380561001 : Rat) / 4671361444792684156202601)
def q11EdgeS003G025082P06LogP2 : Rat := ((2017922650997357976968972468793755482122001 : Rat) / 21821617747895593545737355699326317541420559165201)
def q11EdgeS003G025082P06LogP3 : Rat := ((2866531858818303078260566720359538175940438096976749126304683001 : Rat) / 101936663810523238478519054887609874885645078864188940153368765962784887801)
def q11EdgeS003G025082P06LogP4 : Rat := ((4072011825408205004762458718234316149361945665901771646490570137535666249133848244001 : Rat) / 476183001135271956033323962457707942646955478044789341480389927305384038007441676192916562009370401)
def q11EdgeS003G025082P06LogP5 : Rat := ((5784439567715014431814851148853380728529178419982905028536189218879250848691110017248929372474259112805001 : Rat) / 2224422912168980364321467981897992110513222498452509830865369584656864854211231811332122071976161107119399572787727008613001)
def q11EdgeS003G025082P06LogP6 : Rat := ((8217004897620315851336383385981105973657995558741547557069585323436081739332718707274763274443444400424973777960445983098366001 : Rat) / 10391083428819638085854779388019853236771381520281751691543577085346567632965981524990716136145036079451010851972068602477726212360611707984158615601)
theorem q11EdgeS003G025082P06LogH6_exact : hsum (q11EdgeS003G025082P06LogY ^ 2) 6 0 = q11EdgeS003G025082P06LogH6 := by
  have hBridge1 : q11EdgeS003G025082P06LogY = N3.frac (-37689999251) (2161333256301) := rfl
  have hInt2 : (2161333256301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2161333256301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4671361444792684156202601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-37689999251 : Int) * (-37689999251 : Int) * (4671361444792684156202601 : Int) = (1420536043540380561001 : Int) * 2161333256301 * 2161333256301 := rfl
  have hBridge6 : (q11EdgeS003G025082P06LogY * q11EdgeS003G025082P06LogY) = N3.frac (1420536043540380561001) (4671361444792684156202601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P06LogY ^ 2) = (q11EdgeS003G025082P06LogY * q11EdgeS003G025082P06LogY) := pow_two q11EdgeS003G025082P06LogY
  have hBridge8 : (q11EdgeS003G025082P06LogY ^ 2) = N3.frac (1420536043540380561001) (4671361444792684156202601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G025082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G025082P06LogH5_exact : hsum (q11EdgeS003G025082P06LogY ^ 2) 5 1 = q11EdgeS003G025082P06LogH5 := by
  have hBridge1 : q11EdgeS003G025082P06LogY = N3.frac (-37689999251) (2161333256301) := rfl
  have hInt2 : (2161333256301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2161333256301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4671361444792684156202601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-37689999251 : Int) * (-37689999251 : Int) * (4671361444792684156202601 : Int) = (1420536043540380561001 : Int) * 2161333256301 * 2161333256301 := rfl
  have hBridge6 : (q11EdgeS003G025082P06LogY * q11EdgeS003G025082P06LogY) = N3.frac (1420536043540380561001) (4671361444792684156202601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P06LogY ^ 2) = (q11EdgeS003G025082P06LogY * q11EdgeS003G025082P06LogY) := pow_two q11EdgeS003G025082P06LogY
  have hBridge8 : (q11EdgeS003G025082P06LogY ^ 2) = N3.frac (1420536043540380561001) (4671361444792684156202601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G025082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4671361444792684156202601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1420536043540380561001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4671361444792684156202601 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G025082P06LogY ^ 2) * q11EdgeS003G025082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G025082P06LogY ^ 2) * q11EdgeS003G025082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G025082P06LogY ^ 2) * q11EdgeS003G025082P06LogH6)) = q11EdgeS003G025082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G025082P06LogY ^ 2) 5 0 q11EdgeS003G025082P06LogH6 q11EdgeS003G025082P06LogH5 q11EdgeS003G025082P06LogH6_exact hBridge32
theorem q11EdgeS003G025082P06LogH4_exact : hsum (q11EdgeS003G025082P06LogY ^ 2) 4 2 = q11EdgeS003G025082P06LogH4 := by
  have hBridge1 : q11EdgeS003G025082P06LogY = N3.frac (-37689999251) (2161333256301) := rfl
  have hInt2 : (2161333256301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2161333256301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4671361444792684156202601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-37689999251 : Int) * (-37689999251 : Int) * (4671361444792684156202601 : Int) = (1420536043540380561001 : Int) * 2161333256301 * 2161333256301 := rfl
  have hBridge6 : (q11EdgeS003G025082P06LogY * q11EdgeS003G025082P06LogY) = N3.frac (1420536043540380561001) (4671361444792684156202601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P06LogY ^ 2) = (q11EdgeS003G025082P06LogY * q11EdgeS003G025082P06LogY) := pow_two q11EdgeS003G025082P06LogY
  have hBridge8 : (q11EdgeS003G025082P06LogY ^ 2) = N3.frac (1420536043540380561001) (4671361444792684156202601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082P06LogH4 = N3.frac (5710862301901265460364180) (51384975892719525718228611) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G025082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4671361444792684156202601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (51384975892719525718228611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1420536043540380561001 : Int) * (1 : Int) * (51384975892719525718228611 : Int) = (1420536043540380561001 : Int) * 4671361444792684156202601 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G025082P06LogY ^ 2) * q11EdgeS003G025082P06LogH5) = N3.frac (1420536043540380561001) (51384975892719525718228611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (51384975892719525718228611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (51384975892719525718228611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 51384975892719525718228611 + (1420536043540380561001 : Int) * 9) * (51384975892719525718228611 : Int) = (5710862301901265460364180 : Int) * 9 * 51384975892719525718228611 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G025082P06LogY ^ 2) * q11EdgeS003G025082P06LogH5)) = N3.frac (5710862301901265460364180) (51384975892719525718228611) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (51384975892719525718228611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (51384975892719525718228611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5710862301901265460364180 : Int) * 51384975892719525718228611 = (5710862301901265460364180 : Int) * 51384975892719525718228611 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G025082P06LogY ^ 2) * q11EdgeS003G025082P06LogH5)) = q11EdgeS003G025082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G025082P06LogY ^ 2) 4 1 q11EdgeS003G025082P06LogH5 q11EdgeS003G025082P06LogH4 q11EdgeS003G025082P06LogH5_exact hBridge32
theorem q11EdgeS003G025082P06LogH3_exact : hsum (q11EdgeS003G025082P06LogY ^ 2) 3 3 = q11EdgeS003G025082P06LogH3 := by
  have hBridge1 : q11EdgeS003G025082P06LogY = N3.frac (-37689999251) (2161333256301) := rfl
  have hInt2 : (2161333256301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2161333256301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4671361444792684156202601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-37689999251 : Int) * (-37689999251 : Int) * (4671361444792684156202601 : Int) = (1420536043540380561001 : Int) * 2161333256301 * 2161333256301 := rfl
  have hBridge6 : (q11EdgeS003G025082P06LogY * q11EdgeS003G025082P06LogY) = N3.frac (1420536043540380561001) (4671361444792684156202601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P06LogY ^ 2) = (q11EdgeS003G025082P06LogY * q11EdgeS003G025082P06LogY) := pow_two q11EdgeS003G025082P06LogY
  have hBridge8 : (q11EdgeS003G025082P06LogY ^ 2) = N3.frac (1420536043540380561001) (4671361444792684156202601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082P06LogH3 = N3.frac (240094582627028356141028726908171155076453308226471) (1680264566587960703021776388848126450689383055720477) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G025082P06LogH4 = N3.frac (5710862301901265460364180) (51384975892719525718228611) := rfl
  have hInt19 : (4671361444792684156202601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (51384975892719525718228611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (240037795226851529003110912692589492955626150817211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1420536043540380561001 : Int) * (5710862301901265460364180 : Int) * (240037795226851529003110912692589492955626150817211 : Int) = (8112485739546733988259173654523160118165344180 : Int) * 4671361444792684156202601 * 51384975892719525718228611 := rfl
  have hBridge23 : ((q11EdgeS003G025082P06LogY ^ 2) * q11EdgeS003G025082P06LogH4) = N3.frac (8112485739546733988259173654523160118165344180) (240037795226851529003110912692589492955626150817211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (240037795226851529003110912692589492955626150817211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1680264566587960703021776388848126450689383055720477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 240037795226851529003110912692589492955626150817211 + (8112485739546733988259173654523160118165344180 : Int) * 7) * (1680264566587960703021776388848126450689383055720477 : Int) = (240094582627028356141028726908171155076453308226471 : Int) * 7 * 240037795226851529003110912692589492955626150817211 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G025082P06LogY ^ 2) * q11EdgeS003G025082P06LogH4)) = N3.frac (240094582627028356141028726908171155076453308226471) (1680264566587960703021776388848126450689383055720477) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1680264566587960703021776388848126450689383055720477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1680264566587960703021776388848126450689383055720477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (240094582627028356141028726908171155076453308226471 : Int) * 1680264566587960703021776388848126450689383055720477 = (240094582627028356141028726908171155076453308226471 : Int) * 1680264566587960703021776388848126450689383055720477 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G025082P06LogY ^ 2) * q11EdgeS003G025082P06LogH4)) = q11EdgeS003G025082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G025082P06LogY ^ 2) 3 2 q11EdgeS003G025082P06LogH4 q11EdgeS003G025082P06LogH3 q11EdgeS003G025082P06LogH4_exact hBridge32
theorem q11EdgeS003G025082P06LogH2_exact : hsum (q11EdgeS003G025082P06LogY ^ 2) 2 4 = q11EdgeS003G025082P06LogH2 := by
  have hBridge1 : q11EdgeS003G025082P06LogY = N3.frac (-37689999251) (2161333256301) := rfl
  have hInt2 : (2161333256301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2161333256301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4671361444792684156202601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-37689999251 : Int) * (-37689999251 : Int) * (4671361444792684156202601 : Int) = (1420536043540380561001 : Int) * 2161333256301 * 2161333256301 := rfl
  have hBridge6 : (q11EdgeS003G025082P06LogY * q11EdgeS003G025082P06LogY) = N3.frac (1420536043540380561001) (4671361444792684156202601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P06LogY ^ 2) = (q11EdgeS003G025082P06LogY * q11EdgeS003G025082P06LogY) := pow_two q11EdgeS003G025082P06LogY
  have hBridge8 : (q11EdgeS003G025082P06LogY ^ 2) = N3.frac (1420536043540380561001) (4671361444792684156202601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082P06LogH2 = N3.frac (7850828428452691752101640557491502791214265766032215544159090257971128648032) (39245615567051446814229836131729801830973355362712741959046974895672181803385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G025082P06LogH3 = N3.frac (240094582627028356141028726908171155076453308226471) (1680264566587960703021776388848126450689383055720477) := rfl
  have hInt19 : (4671361444792684156202601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1680264566587960703021776388848126450689383055720477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7849123113410289362845967226345960366194671072542548391809394979134436360677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1420536043540380561001 : Int) * (240094582627028356141028726908171155076453308226471 : Int) * (7849123113410289362845967226345960366194671072542548391809394979134436360677 : Int) = (341063008480477851134666229108485003918938697933430469939055767338457471 : Int) * 4671361444792684156202601 * 1680264566587960703021776388848126450689383055720477 := rfl
  have hBridge23 : ((q11EdgeS003G025082P06LogY ^ 2) * q11EdgeS003G025082P06LogH3) = N3.frac (341063008480477851134666229108485003918938697933430469939055767338457471) (7849123113410289362845967226345960366194671072542548391809394979134436360677) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7849123113410289362845967226345960366194671072542548391809394979134436360677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (39245615567051446814229836131729801830973355362712741959046974895672181803385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7849123113410289362845967226345960366194671072542548391809394979134436360677 + (341063008480477851134666229108485003918938697933430469939055767338457471 : Int) * 5) * (39245615567051446814229836131729801830973355362712741959046974895672181803385 : Int) = (7850828428452691752101640557491502791214265766032215544159090257971128648032 : Int) * 5 * 7849123113410289362845967226345960366194671072542548391809394979134436360677 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G025082P06LogY ^ 2) * q11EdgeS003G025082P06LogH3)) = N3.frac (7850828428452691752101640557491502791214265766032215544159090257971128648032) (39245615567051446814229836131729801830973355362712741959046974895672181803385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (39245615567051446814229836131729801830973355362712741959046974895672181803385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39245615567051446814229836131729801830973355362712741959046974895672181803385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7850828428452691752101640557491502791214265766032215544159090257971128648032 : Int) * 39245615567051446814229836131729801830973355362712741959046974895672181803385 = (7850828428452691752101640557491502791214265766032215544159090257971128648032 : Int) * 39245615567051446814229836131729801830973355362712741959046974895672181803385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G025082P06LogY ^ 2) * q11EdgeS003G025082P06LogH3)) = q11EdgeS003G025082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G025082P06LogY ^ 2) 2 3 q11EdgeS003G025082P06LogH3 q11EdgeS003G025082P06LogH2 q11EdgeS003G025082P06LogH3_exact hBridge32
theorem q11EdgeS003G025082P06LogH1_exact : hsum (q11EdgeS003G025082P06LogY ^ 2) 1 5 = q11EdgeS003G025082P06LogH1 := by
  have hBridge1 : q11EdgeS003G025082P06LogY = N3.frac (-37689999251) (2161333256301) := rfl
  have hInt2 : (2161333256301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2161333256301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4671361444792684156202601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-37689999251 : Int) * (-37689999251 : Int) * (4671361444792684156202601 : Int) = (1420536043540380561001 : Int) * 2161333256301 * 2161333256301 := rfl
  have hBridge6 : (q11EdgeS003G025082P06LogY * q11EdgeS003G025082P06LogY) = N3.frac (1420536043540380561001) (4671361444792684156202601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P06LogY ^ 2) = (q11EdgeS003G025082P06LogY * q11EdgeS003G025082P06LogY) := pow_two q11EdgeS003G025082P06LogY
  have hBridge8 : (q11EdgeS003G025082P06LogY ^ 2) = N3.frac (1420536043540380561001) (4671361444792684156202601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082P06LogH1 = N3.frac (61121304197114169554701294248243255809885671030009335512904972981007414675601997327419219466037134827) (183330455437079703072829725546217557919077859047243896469950122012572854632865045334272876373607604385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G025082P06LogH2 = N3.frac (7850828428452691752101640557491502791214265766032215544159090257971128648032) (39245615567051446814229836131729801830973355362712741959046974895672181803385) := rfl
  have hInt19 : (4671361444792684156202601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (39245615567051446814229836131729801830973355362712741959046974895672181803385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (183330455437079703072829725546217557919077859047243896469950122012572854632865045334272876373607604385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1420536043540380561001 : Int) * (7850828428452691752101640557491502791214265766032215544159090257971128648032 : Int) * (183330455437079703072829725546217557919077859047243896469950122012572854632865045334272876373607604385 : Int) = (11152384754268530424719066170736503526384680928036689588265643483129797980315549328260674834600032 : Int) * 4671361444792684156202601 * 39245615567051446814229836131729801830973355362712741959046974895672181803385 := rfl
  have hBridge23 : ((q11EdgeS003G025082P06LogY ^ 2) * q11EdgeS003G025082P06LogH2) = N3.frac (11152384754268530424719066170736503526384680928036689588265643483129797980315549328260674834600032) (183330455437079703072829725546217557919077859047243896469950122012572854632865045334272876373607604385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (183330455437079703072829725546217557919077859047243896469950122012572854632865045334272876373607604385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (183330455437079703072829725546217557919077859047243896469950122012572854632865045334272876373607604385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 183330455437079703072829725546217557919077859047243896469950122012572854632865045334272876373607604385 + (11152384754268530424719066170736503526384680928036689588265643483129797980315549328260674834600032 : Int) * 3) * (183330455437079703072829725546217557919077859047243896469950122012572854632865045334272876373607604385 : Int) = (61121304197114169554701294248243255809885671030009335512904972981007414675601997327419219466037134827 : Int) * 3 * 183330455437079703072829725546217557919077859047243896469950122012572854632865045334272876373607604385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G025082P06LogY ^ 2) * q11EdgeS003G025082P06LogH2)) = N3.frac (61121304197114169554701294248243255809885671030009335512904972981007414675601997327419219466037134827) (183330455437079703072829725546217557919077859047243896469950122012572854632865045334272876373607604385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (183330455437079703072829725546217557919077859047243896469950122012572854632865045334272876373607604385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (183330455437079703072829725546217557919077859047243896469950122012572854632865045334272876373607604385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (61121304197114169554701294248243255809885671030009335512904972981007414675601997327419219466037134827 : Int) * 183330455437079703072829725546217557919077859047243896469950122012572854632865045334272876373607604385 = (61121304197114169554701294248243255809885671030009335512904972981007414675601997327419219466037134827 : Int) * 183330455437079703072829725546217557919077859047243896469950122012572854632865045334272876373607604385 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G025082P06LogY ^ 2) * q11EdgeS003G025082P06LogH2)) = q11EdgeS003G025082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G025082P06LogY ^ 2) 1 4 q11EdgeS003G025082P06LogH2 q11EdgeS003G025082P06LogH1 q11EdgeS003G025082P06LogH2_exact hBridge32
theorem q11EdgeS003G025082P06LogH0_exact : hsum (q11EdgeS003G025082P06LogY ^ 2) 0 6 = q11EdgeS003G025082P06LogH0 := by
  have hBridge1 : q11EdgeS003G025082P06LogY = N3.frac (-37689999251) (2161333256301) := rfl
  have hInt2 : (2161333256301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2161333256301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4671361444792684156202601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-37689999251 : Int) * (-37689999251 : Int) * (4671361444792684156202601 : Int) = (1420536043540380561001 : Int) * 2161333256301 * 2161333256301 := rfl
  have hBridge6 : (q11EdgeS003G025082P06LogY * q11EdgeS003G025082P06LogY) = N3.frac (1420536043540380561001) (4671361444792684156202601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P06LogY ^ 2) = (q11EdgeS003G025082P06LogY * q11EdgeS003G025082P06LogY) := pow_two q11EdgeS003G025082P06LogY
  have hBridge8 : (q11EdgeS003G025082P06LogY ^ 2) = N3.frac (1420536043540380561001) (4671361444792684156202601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082P06LogH0 = N3.frac (856489646200697636882854788810134556401643120120756914850402719276877161879695866686853928831987646105861606279420011251087212) (856402821185057440263765173030726962547590661904216284883167290092892968871324247362866997710822026240968835523274898316005385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G025082P06LogH1 = N3.frac (61121304197114169554701294248243255809885671030009335512904972981007414675601997327419219466037134827) (183330455437079703072829725546217557919077859047243896469950122012572854632865045334272876373607604385) := rfl
  have hInt19 : (4671361444792684156202601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (183330455437079703072829725546217557919077859047243896469950122012572854632865045334272876373607604385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (856402821185057440263765173030726962547590661904216284883167290092892968871324247362866997710822026240968835523274898316005385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1420536043540380561001 : Int) * (61121304197114169554701294248243255809885671030009335512904972981007414675601997327419219466037134827 : Int) * (856402821185057440263765173030726962547590661904216284883167290092892968871324247362866997710822026240968835523274898316005385 : Int) = (86825015640196619089615779407593854052458216540629967235429183984193008371619323986931121165619864892770756145112935081827 : Int) * 4671361444792684156202601 * 183330455437079703072829725546217557919077859047243896469950122012572854632865045334272876373607604385 := rfl
  have hBridge23 : ((q11EdgeS003G025082P06LogY ^ 2) * q11EdgeS003G025082P06LogH1) = N3.frac (86825015640196619089615779407593854052458216540629967235429183984193008371619323986931121165619864892770756145112935081827) (856402821185057440263765173030726962547590661904216284883167290092892968871324247362866997710822026240968835523274898316005385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (856402821185057440263765173030726962547590661904216284883167290092892968871324247362866997710822026240968835523274898316005385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (856402821185057440263765173030726962547590661904216284883167290092892968871324247362866997710822026240968835523274898316005385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 856402821185057440263765173030726962547590661904216284883167290092892968871324247362866997710822026240968835523274898316005385 + (86825015640196619089615779407593854052458216540629967235429183984193008371619323986931121165619864892770756145112935081827 : Int) * 1) * (856402821185057440263765173030726962547590661904216284883167290092892968871324247362866997710822026240968835523274898316005385 : Int) = (856489646200697636882854788810134556401643120120756914850402719276877161879695866686853928831987646105861606279420011251087212 : Int) * 1 * 856402821185057440263765173030726962547590661904216284883167290092892968871324247362866997710822026240968835523274898316005385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G025082P06LogY ^ 2) * q11EdgeS003G025082P06LogH1)) = N3.frac (856489646200697636882854788810134556401643120120756914850402719276877161879695866686853928831987646105861606279420011251087212) (856402821185057440263765173030726962547590661904216284883167290092892968871324247362866997710822026240968835523274898316005385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (856402821185057440263765173030726962547590661904216284883167290092892968871324247362866997710822026240968835523274898316005385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (856402821185057440263765173030726962547590661904216284883167290092892968871324247362866997710822026240968835523274898316005385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (856489646200697636882854788810134556401643120120756914850402719276877161879695866686853928831987646105861606279420011251087212 : Int) * 856402821185057440263765173030726962547590661904216284883167290092892968871324247362866997710822026240968835523274898316005385 = (856489646200697636882854788810134556401643120120756914850402719276877161879695866686853928831987646105861606279420011251087212 : Int) * 856402821185057440263765173030726962547590661904216284883167290092892968871324247362866997710822026240968835523274898316005385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G025082P06LogY ^ 2) * q11EdgeS003G025082P06LogH1)) = q11EdgeS003G025082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G025082P06LogY ^ 2) 0 5 q11EdgeS003G025082P06LogH1 q11EdgeS003G025082P06LogH0 q11EdgeS003G025082P06LogH1_exact hBridge32
theorem q11EdgeS003G025082P06LogP0_exact : (q11EdgeS003G025082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G025082P06LogP0 := by
  have hBridge1 : q11EdgeS003G025082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G025082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G025082P06LogP1_exact : (q11EdgeS003G025082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G025082P06LogP1 := by
  have hBridge1 : q11EdgeS003G025082P06LogP1 = N3.frac (1420536043540380561001) (4671361444792684156202601) := rfl
  have hBridge2 : q11EdgeS003G025082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G025082P06LogY = N3.frac (-37689999251) (2161333256301) := rfl
  have hInt4 : (2161333256301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2161333256301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4671361444792684156202601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-37689999251 : Int) * (-37689999251 : Int) * (4671361444792684156202601 : Int) = (1420536043540380561001 : Int) * 2161333256301 * 2161333256301 := rfl
  have hBridge8 : (q11EdgeS003G025082P06LogY * q11EdgeS003G025082P06LogY) = N3.frac (1420536043540380561001) (4671361444792684156202601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P06LogY ^ 2) = (q11EdgeS003G025082P06LogY * q11EdgeS003G025082P06LogY) := pow_two q11EdgeS003G025082P06LogY
  have hBridge10 : (q11EdgeS003G025082P06LogY ^ 2) = N3.frac (1420536043540380561001) (4671361444792684156202601) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4671361444792684156202601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4671361444792684156202601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1420536043540380561001 : Int) * (4671361444792684156202601 : Int) = (1420536043540380561001 : Int) * 1 * 4671361444792684156202601 := rfl
  have hBridge15 : (q11EdgeS003G025082P06LogP0 * (q11EdgeS003G025082P06LogY ^ 2)) = N3.frac (1420536043540380561001) (4671361444792684156202601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4671361444792684156202601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4671361444792684156202601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1420536043540380561001 : Int) * 4671361444792684156202601 = (1420536043540380561001 : Int) * 4671361444792684156202601 := rfl
  have hBridge19 : (q11EdgeS003G025082P06LogP0 * (q11EdgeS003G025082P06LogY ^ 2)) = q11EdgeS003G025082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P06LogY ^ 2) 0 q11EdgeS003G025082P06LogP0 q11EdgeS003G025082P06LogP1 q11EdgeS003G025082P06LogP0_exact hBridge19
theorem q11EdgeS003G025082P06LogP2_exact : (q11EdgeS003G025082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G025082P06LogP2 := by
  have hBridge1 : q11EdgeS003G025082P06LogP2 = N3.frac (2017922650997357976968972468793755482122001) (21821617747895593545737355699326317541420559165201) := rfl
  have hBridge2 : q11EdgeS003G025082P06LogP1 = N3.frac (1420536043540380561001) (4671361444792684156202601) := rfl
  have hBridge3 : q11EdgeS003G025082P06LogY = N3.frac (-37689999251) (2161333256301) := rfl
  have hInt4 : (2161333256301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2161333256301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4671361444792684156202601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-37689999251 : Int) * (-37689999251 : Int) * (4671361444792684156202601 : Int) = (1420536043540380561001 : Int) * 2161333256301 * 2161333256301 := rfl
  have hBridge8 : (q11EdgeS003G025082P06LogY * q11EdgeS003G025082P06LogY) = N3.frac (1420536043540380561001) (4671361444792684156202601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P06LogY ^ 2) = (q11EdgeS003G025082P06LogY * q11EdgeS003G025082P06LogY) := pow_two q11EdgeS003G025082P06LogY
  have hBridge10 : (q11EdgeS003G025082P06LogY ^ 2) = N3.frac (1420536043540380561001) (4671361444792684156202601) := hBridge9.trans hBridge8
  have hInt11 : (4671361444792684156202601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4671361444792684156202601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21821617747895593545737355699326317541420559165201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1420536043540380561001 : Int) * (1420536043540380561001 : Int) * (21821617747895593545737355699326317541420559165201 : Int) = (2017922650997357976968972468793755482122001 : Int) * 4671361444792684156202601 * 4671361444792684156202601 := rfl
  have hBridge15 : (q11EdgeS003G025082P06LogP1 * (q11EdgeS003G025082P06LogY ^ 2)) = N3.frac (2017922650997357976968972468793755482122001) (21821617747895593545737355699326317541420559165201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21821617747895593545737355699326317541420559165201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21821617747895593545737355699326317541420559165201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2017922650997357976968972468793755482122001 : Int) * 21821617747895593545737355699326317541420559165201 = (2017922650997357976968972468793755482122001 : Int) * 21821617747895593545737355699326317541420559165201 := rfl
  have hBridge19 : (q11EdgeS003G025082P06LogP1 * (q11EdgeS003G025082P06LogY ^ 2)) = q11EdgeS003G025082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P06LogY ^ 2) 1 q11EdgeS003G025082P06LogP1 q11EdgeS003G025082P06LogP2 q11EdgeS003G025082P06LogP1_exact hBridge19
theorem q11EdgeS003G025082P06LogP3_exact : (q11EdgeS003G025082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G025082P06LogP3 := by
  have hBridge1 : q11EdgeS003G025082P06LogP3 = N3.frac (2866531858818303078260566720359538175940438096976749126304683001) (101936663810523238478519054887609874885645078864188940153368765962784887801) := rfl
  have hBridge2 : q11EdgeS003G025082P06LogP2 = N3.frac (2017922650997357976968972468793755482122001) (21821617747895593545737355699326317541420559165201) := rfl
  have hBridge3 : q11EdgeS003G025082P06LogY = N3.frac (-37689999251) (2161333256301) := rfl
  have hInt4 : (2161333256301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2161333256301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4671361444792684156202601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-37689999251 : Int) * (-37689999251 : Int) * (4671361444792684156202601 : Int) = (1420536043540380561001 : Int) * 2161333256301 * 2161333256301 := rfl
  have hBridge8 : (q11EdgeS003G025082P06LogY * q11EdgeS003G025082P06LogY) = N3.frac (1420536043540380561001) (4671361444792684156202601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P06LogY ^ 2) = (q11EdgeS003G025082P06LogY * q11EdgeS003G025082P06LogY) := pow_two q11EdgeS003G025082P06LogY
  have hBridge10 : (q11EdgeS003G025082P06LogY ^ 2) = N3.frac (1420536043540380561001) (4671361444792684156202601) := hBridge9.trans hBridge8
  have hInt11 : (21821617747895593545737355699326317541420559165201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4671361444792684156202601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (101936663810523238478519054887609874885645078864188940153368765962784887801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2017922650997357976968972468793755482122001 : Int) * (1420536043540380561001 : Int) * (101936663810523238478519054887609874885645078864188940153368765962784887801 : Int) = (2866531858818303078260566720359538175940438096976749126304683001 : Int) * 21821617747895593545737355699326317541420559165201 * 4671361444792684156202601 := rfl
  have hBridge15 : (q11EdgeS003G025082P06LogP2 * (q11EdgeS003G025082P06LogY ^ 2)) = N3.frac (2866531858818303078260566720359538175940438096976749126304683001) (101936663810523238478519054887609874885645078864188940153368765962784887801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (101936663810523238478519054887609874885645078864188940153368765962784887801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (101936663810523238478519054887609874885645078864188940153368765962784887801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2866531858818303078260566720359538175940438096976749126304683001 : Int) * 101936663810523238478519054887609874885645078864188940153368765962784887801 = (2866531858818303078260566720359538175940438096976749126304683001 : Int) * 101936663810523238478519054887609874885645078864188940153368765962784887801 := rfl
  have hBridge19 : (q11EdgeS003G025082P06LogP2 * (q11EdgeS003G025082P06LogY ^ 2)) = q11EdgeS003G025082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P06LogY ^ 2) 2 q11EdgeS003G025082P06LogP2 q11EdgeS003G025082P06LogP3 q11EdgeS003G025082P06LogP2_exact hBridge19
theorem q11EdgeS003G025082P06LogP4_exact : (q11EdgeS003G025082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G025082P06LogP4 := by
  have hBridge1 : q11EdgeS003G025082P06LogP4 = N3.frac (4072011825408205004762458718234316149361945665901771646490570137535666249133848244001) (476183001135271956033323962457707942646955478044789341480389927305384038007441676192916562009370401) := rfl
  have hBridge2 : q11EdgeS003G025082P06LogP3 = N3.frac (2866531858818303078260566720359538175940438096976749126304683001) (101936663810523238478519054887609874885645078864188940153368765962784887801) := rfl
  have hBridge3 : q11EdgeS003G025082P06LogY = N3.frac (-37689999251) (2161333256301) := rfl
  have hInt4 : (2161333256301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2161333256301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4671361444792684156202601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-37689999251 : Int) * (-37689999251 : Int) * (4671361444792684156202601 : Int) = (1420536043540380561001 : Int) * 2161333256301 * 2161333256301 := rfl
  have hBridge8 : (q11EdgeS003G025082P06LogY * q11EdgeS003G025082P06LogY) = N3.frac (1420536043540380561001) (4671361444792684156202601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P06LogY ^ 2) = (q11EdgeS003G025082P06LogY * q11EdgeS003G025082P06LogY) := pow_two q11EdgeS003G025082P06LogY
  have hBridge10 : (q11EdgeS003G025082P06LogY ^ 2) = N3.frac (1420536043540380561001) (4671361444792684156202601) := hBridge9.trans hBridge8
  have hInt11 : (101936663810523238478519054887609874885645078864188940153368765962784887801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4671361444792684156202601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (476183001135271956033323962457707942646955478044789341480389927305384038007441676192916562009370401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2866531858818303078260566720359538175940438096976749126304683001 : Int) * (1420536043540380561001 : Int) * (476183001135271956033323962457707942646955478044789341480389927305384038007441676192916562009370401 : Int) = (4072011825408205004762458718234316149361945665901771646490570137535666249133848244001 : Int) * 101936663810523238478519054887609874885645078864188940153368765962784887801 * 4671361444792684156202601 := rfl
  have hBridge15 : (q11EdgeS003G025082P06LogP3 * (q11EdgeS003G025082P06LogY ^ 2)) = N3.frac (4072011825408205004762458718234316149361945665901771646490570137535666249133848244001) (476183001135271956033323962457707942646955478044789341480389927305384038007441676192916562009370401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (476183001135271956033323962457707942646955478044789341480389927305384038007441676192916562009370401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (476183001135271956033323962457707942646955478044789341480389927305384038007441676192916562009370401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4072011825408205004762458718234316149361945665901771646490570137535666249133848244001 : Int) * 476183001135271956033323962457707942646955478044789341480389927305384038007441676192916562009370401 = (4072011825408205004762458718234316149361945665901771646490570137535666249133848244001 : Int) * 476183001135271956033323962457707942646955478044789341480389927305384038007441676192916562009370401 := rfl
  have hBridge19 : (q11EdgeS003G025082P06LogP3 * (q11EdgeS003G025082P06LogY ^ 2)) = q11EdgeS003G025082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P06LogY ^ 2) 3 q11EdgeS003G025082P06LogP3 q11EdgeS003G025082P06LogP4 q11EdgeS003G025082P06LogP3_exact hBridge19
theorem q11EdgeS003G025082P06LogP5_exact : (q11EdgeS003G025082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G025082P06LogP5 := by
  have hBridge1 : q11EdgeS003G025082P06LogP5 = N3.frac (5784439567715014431814851148853380728529178419982905028536189218879250848691110017248929372474259112805001) (2224422912168980364321467981897992110513222498452509830865369584656864854211231811332122071976161107119399572787727008613001) := rfl
  have hBridge2 : q11EdgeS003G025082P06LogP4 = N3.frac (4072011825408205004762458718234316149361945665901771646490570137535666249133848244001) (476183001135271956033323962457707942646955478044789341480389927305384038007441676192916562009370401) := rfl
  have hBridge3 : q11EdgeS003G025082P06LogY = N3.frac (-37689999251) (2161333256301) := rfl
  have hInt4 : (2161333256301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2161333256301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4671361444792684156202601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-37689999251 : Int) * (-37689999251 : Int) * (4671361444792684156202601 : Int) = (1420536043540380561001 : Int) * 2161333256301 * 2161333256301 := rfl
  have hBridge8 : (q11EdgeS003G025082P06LogY * q11EdgeS003G025082P06LogY) = N3.frac (1420536043540380561001) (4671361444792684156202601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P06LogY ^ 2) = (q11EdgeS003G025082P06LogY * q11EdgeS003G025082P06LogY) := pow_two q11EdgeS003G025082P06LogY
  have hBridge10 : (q11EdgeS003G025082P06LogY ^ 2) = N3.frac (1420536043540380561001) (4671361444792684156202601) := hBridge9.trans hBridge8
  have hInt11 : (476183001135271956033323962457707942646955478044789341480389927305384038007441676192916562009370401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4671361444792684156202601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2224422912168980364321467981897992110513222498452509830865369584656864854211231811332122071976161107119399572787727008613001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4072011825408205004762458718234316149361945665901771646490570137535666249133848244001 : Int) * (1420536043540380561001 : Int) * (2224422912168980364321467981897992110513222498452509830865369584656864854211231811332122071976161107119399572787727008613001 : Int) = (5784439567715014431814851148853380728529178419982905028536189218879250848691110017248929372474259112805001 : Int) * 476183001135271956033323962457707942646955478044789341480389927305384038007441676192916562009370401 * 4671361444792684156202601 := rfl
  have hBridge15 : (q11EdgeS003G025082P06LogP4 * (q11EdgeS003G025082P06LogY ^ 2)) = N3.frac (5784439567715014431814851148853380728529178419982905028536189218879250848691110017248929372474259112805001) (2224422912168980364321467981897992110513222498452509830865369584656864854211231811332122071976161107119399572787727008613001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2224422912168980364321467981897992110513222498452509830865369584656864854211231811332122071976161107119399572787727008613001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2224422912168980364321467981897992110513222498452509830865369584656864854211231811332122071976161107119399572787727008613001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5784439567715014431814851148853380728529178419982905028536189218879250848691110017248929372474259112805001 : Int) * 2224422912168980364321467981897992110513222498452509830865369584656864854211231811332122071976161107119399572787727008613001 = (5784439567715014431814851148853380728529178419982905028536189218879250848691110017248929372474259112805001 : Int) * 2224422912168980364321467981897992110513222498452509830865369584656864854211231811332122071976161107119399572787727008613001 := rfl
  have hBridge19 : (q11EdgeS003G025082P06LogP4 * (q11EdgeS003G025082P06LogY ^ 2)) = q11EdgeS003G025082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P06LogY ^ 2) 4 q11EdgeS003G025082P06LogP4 q11EdgeS003G025082P06LogP5 q11EdgeS003G025082P06LogP4_exact hBridge19
theorem q11EdgeS003G025082P06LogP6_exact : (q11EdgeS003G025082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G025082P06LogP6 := by
  have hBridge1 : q11EdgeS003G025082P06LogP6 = N3.frac (8217004897620315851336383385981105973657995558741547557069585323436081739332718707274763274443444400424973777960445983098366001) (10391083428819638085854779388019853236771381520281751691543577085346567632965981524990716136145036079451010851972068602477726212360611707984158615601) := rfl
  have hBridge2 : q11EdgeS003G025082P06LogP5 = N3.frac (5784439567715014431814851148853380728529178419982905028536189218879250848691110017248929372474259112805001) (2224422912168980364321467981897992110513222498452509830865369584656864854211231811332122071976161107119399572787727008613001) := rfl
  have hBridge3 : q11EdgeS003G025082P06LogY = N3.frac (-37689999251) (2161333256301) := rfl
  have hInt4 : (2161333256301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2161333256301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4671361444792684156202601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-37689999251 : Int) * (-37689999251 : Int) * (4671361444792684156202601 : Int) = (1420536043540380561001 : Int) * 2161333256301 * 2161333256301 := rfl
  have hBridge8 : (q11EdgeS003G025082P06LogY * q11EdgeS003G025082P06LogY) = N3.frac (1420536043540380561001) (4671361444792684156202601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P06LogY ^ 2) = (q11EdgeS003G025082P06LogY * q11EdgeS003G025082P06LogY) := pow_two q11EdgeS003G025082P06LogY
  have hBridge10 : (q11EdgeS003G025082P06LogY ^ 2) = N3.frac (1420536043540380561001) (4671361444792684156202601) := hBridge9.trans hBridge8
  have hInt11 : (2224422912168980364321467981897992110513222498452509830865369584656864854211231811332122071976161107119399572787727008613001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4671361444792684156202601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10391083428819638085854779388019853236771381520281751691543577085346567632965981524990716136145036079451010851972068602477726212360611707984158615601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5784439567715014431814851148853380728529178419982905028536189218879250848691110017248929372474259112805001 : Int) * (1420536043540380561001 : Int) * (10391083428819638085854779388019853236771381520281751691543577085346567632965981524990716136145036079451010851972068602477726212360611707984158615601 : Int) = (8217004897620315851336383385981105973657995558741547557069585323436081739332718707274763274443444400424973777960445983098366001 : Int) * 2224422912168980364321467981897992110513222498452509830865369584656864854211231811332122071976161107119399572787727008613001 * 4671361444792684156202601 := rfl
  have hBridge15 : (q11EdgeS003G025082P06LogP5 * (q11EdgeS003G025082P06LogY ^ 2)) = N3.frac (8217004897620315851336383385981105973657995558741547557069585323436081739332718707274763274443444400424973777960445983098366001) (10391083428819638085854779388019853236771381520281751691543577085346567632965981524990716136145036079451010851972068602477726212360611707984158615601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10391083428819638085854779388019853236771381520281751691543577085346567632965981524990716136145036079451010851972068602477726212360611707984158615601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10391083428819638085854779388019853236771381520281751691543577085346567632965981524990716136145036079451010851972068602477726212360611707984158615601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8217004897620315851336383385981105973657995558741547557069585323436081739332718707274763274443444400424973777960445983098366001 : Int) * 10391083428819638085854779388019853236771381520281751691543577085346567632965981524990716136145036079451010851972068602477726212360611707984158615601 = (8217004897620315851336383385981105973657995558741547557069585323436081739332718707274763274443444400424973777960445983098366001 : Int) * 10391083428819638085854779388019853236771381520281751691543577085346567632965981524990716136145036079451010851972068602477726212360611707984158615601 := rfl
  have hBridge19 : (q11EdgeS003G025082P06LogP5 * (q11EdgeS003G025082P06LogY ^ 2)) = q11EdgeS003G025082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P06LogY ^ 2) 5 q11EdgeS003G025082P06LogP5 q11EdgeS003G025082P06LogP6 q11EdgeS003G025082P06LogP5_exact hBridge19
def q11EdgeS003G025082P06LogPositive : QI := ⟨((723772247871 : Rat) / 1099511627776), ((723772247873 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G025082P06LogPositive_exact : logPos q11EdgeS003G025082P06LogArgument q11EdgeS003G025082P06LogK = q11EdgeS003G025082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G025082P06LogArgument q11EdgeS003G025082P06LogK q11EdgeS003G025082P06LogDown q11EdgeS003G025082P06LogUp q11EdgeS003G025082P06LogY q11EdgeS003G025082P06LogH0 q11EdgeS003G025082P06LogP6 q11EdgeS003G025082P06LogPositive
    q11EdgeS003G025082P06LogDown_exact q11EdgeS003G025082P06LogUp_exact q11EdgeS003G025082P06LogY_exact q11EdgeS003G025082P06LogH0_exact q11EdgeS003G025082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G025082P06LogDown = N3.frac (1061821628525) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G025082P06LogUp = N3.frac (530910814263) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G025082P06LogY = N3.frac (-37689999251) (2161333256301) := rfl
  have hBridge7 : q11EdgeS003G025082P06LogH0 = N3.frac (856489646200697636882854788810134556401643120120756914850402719276877161879695866686853928831987646105861606279420011251087212) (856402821185057440263765173030726962547590661904216284883167290092892968871324247362866997710822026240968835523274898316005385) := rfl
  have hBridge8 : q11EdgeS003G025082P06LogP6 = N3.frac (8217004897620315851336383385981105973657995558741547557069585323436081739332718707274763274443444400424973777960445983098366001) (10391083428819638085854779388019853236771381520281751691543577085346567632965981524990716136145036079451010851972068602477726212360611707984158615601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1061821628525 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1061821628524 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G025082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2161333256301 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2161333256300 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-37689999251 : Int) * 1 < (0 : Int) * 2161333256301 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37689999250 rfl
  have hBridge16 : q11EdgeS003G025082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G025082P06LogY) = N3.frac (37689999251) (2161333256301) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-37689999251) (2161333256301))
  have hInt18 : (2161333256301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (856402821185057440263765173030726962547590661904216284883167290092892968871324247362866997710822026240968835523274898316005385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1850971898217263225089011369765297811092222995975459732367928640439002257188126664214803340113498482722868043774579819252906580068701180885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-37689999251 : Int) * (856489646200697636882854788810134556401643120120756914850402719276877161879695866686853928831987646105861606279420011251087212 : Int) * (1850971898217263225089011369765297811092222995975459732367928640439002257188126664214803340113498482722868043774579819252906580068701180885 : Int) = (-32281094123793548929792266964995734611987146452520631150264749266593863492864742967535320429224021686571177007380997120767888593215678212 : Int) * 2161333256301 * 856402821185057440263765173030726962547590661904216284883167290092892968871324247362866997710822026240968835523274898316005385 := rfl
  have hBridge22 : (q11EdgeS003G025082P06LogY * q11EdgeS003G025082P06LogH0) = N3.frac (-32281094123793548929792266964995734611987146452520631150264749266593863492864742967535320429224021686571177007380997120767888593215678212) (1850971898217263225089011369765297811092222995975459732367928640439002257188126664214803340113498482722868043774579819252906580068701180885) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1850971898217263225089011369765297811092222995975459732367928640439002257188126664214803340113498482722868043774579819252906580068701180885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1850971898217263225089011369765297811092222995975459732367928640439002257188126664214803340113498482722868043774579819252906580068701180885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-32281094123793548929792266964995734611987146452520631150264749266593863492864742967535320429224021686571177007380997120767888593215678212 : Int) * (1850971898217263225089011369765297811092222995975459732367928640439002257188126664214803340113498482722868043774579819252906580068701180885 : Int) = (-64562188247587097859584533929991469223974292905041262300529498533187726985729485935070640858448043373142354014761994241535777186431356424 : Int) * 1 * 1850971898217263225089011369765297811092222995975459732367928640439002257188126664214803340113498482722868043774579819252906580068701180885 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G025082P06LogY * q11EdgeS003G025082P06LogH0)) = N3.frac (-64562188247587097859584533929991469223974292905041262300529498533187726985729485935070640858448043373142354014761994241535777186431356424) (1850971898217263225089011369765297811092222995975459732367928640439002257188126664214803340113498482722868043774579819252906580068701180885) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2161333256301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (10391083428819638085854779388019853236771381520281751691543577085346567632965981524990716136145036079451010851972068602477726212360611707984158615601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22458594183706108732916828941712925384667204773116974258472194386913703613271894644166790315328295674816983837098879320092146311383703938889666861180593470151901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (37689999251 : Int) * (8217004897620315851336383385981105973657995558741547557069585323436081739332718707274763274443444400424973777960445983098366001 : Int) * (22458594183706108732916828941712925384667204773116974258472194386913703613271894644166790315328295674816983837098879320092146311383703938889666861180593470151901 : Int) = (309698908436773036119251717166676728047321478339130253928533550595186513501824945316979516064975726893877405773023849410603373237013865251 : Int) * 2161333256301 * 10391083428819638085854779388019853236771381520281751691543577085346567632965981524990716136145036079451010851972068602477726212360611707984158615601 := rfl
  have hBridge32 : ((-q11EdgeS003G025082P06LogY) * q11EdgeS003G025082P06LogP6) = N3.frac (309698908436773036119251717166676728047321478339130253928533550595186513501824945316979516064975726893877405773023849410603373237013865251) (22458594183706108732916828941712925384667204773116974258472194386913703613271894644166790315328295674816983837098879320092146311383703938889666861180593470151901) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2161333256301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2161333256301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4671361444792684156202601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-37689999251 : Int) * (-37689999251 : Int) * (4671361444792684156202601 : Int) = (1420536043540380561001 : Int) * 2161333256301 * 2161333256301 := rfl
  have hBridge37 : (q11EdgeS003G025082P06LogY * q11EdgeS003G025082P06LogY) = N3.frac (1420536043540380561001) (4671361444792684156202601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G025082P06LogY ^ 2) = (q11EdgeS003G025082P06LogY * q11EdgeS003G025082P06LogY) := pow_two q11EdgeS003G025082P06LogY
  have hBridge39 : (q11EdgeS003G025082P06LogY ^ 2) = N3.frac (1420536043540380561001) (4671361444792684156202601) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4671361444792684156202601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4671361444792684156202601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4671361444792684156202601 - (1420536043540380561001 : Int) * 1) * (4671361444792684156202601 : Int) = (4669940908749143775641600 : Int) * 1 * 4671361444792684156202601 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G025082P06LogY ^ 2)) = N3.frac (4669940908749143775641600) (4671361444792684156202601) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (22458594183706108732916828941712925384667204773116974258472194386913703613271894644166790315328295674816983837098879320092146311383703938889666861180593470151901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4671361444792684156202601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (22451764645272347748270561167408133456112815819756879616195734157650323206398765155821786389067535533295858985790772208040365059441339278416728746356429658521600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4669940908749143775641600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (309698908436773036119251717166676728047321478339130253928533550595186513501824945316979516064975726893877405773023849410603373237013865251 : Int) * 4671361444792684156202601 * (22451764645272347748270561167408133456112815819756879616195734157650323206398765155821786389067535533295858985790772208040365059441339278416728746356429658521600 : Int) = (309698908436773036119251717166676728047321478339130253928533550595186513501824945316979516064975726893877405773023849410603373237013865251 : Int) * 22458594183706108732916828941712925384667204773116974258472194386913703613271894644166790315328295674816983837098879320092146311383703938889666861180593470151901 * (4669940908749143775641600 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G025082P06LogY) * q11EdgeS003G025082P06LogP6) / ((1 : Rat) - (q11EdgeS003G025082P06LogY ^ 2))) = N3.frac (309698908436773036119251717166676728047321478339130253928533550595186513501824945316979516064975726893877405773023849410603373237013865251) (22451764645272347748270561167408133456112815819756879616195734157650323206398765155821786389067535533295858985790772208040365059441339278416728746356429658521600) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (22451764645272347748270561167408133456112815819756879616195734157650323206398765155821786389067535533295858985790772208040365059441339278416728746356429658521600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (11225882322636173874135280583704066728056407909878439808097867078825161603199382577910893194533767766647929492895386104020182529720669639208364373178214829260800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (309698908436773036119251717166676728047321478339130253928533550595186513501824945316979516064975726893877405773023849410603373237013865251 : Int) * (11225882322636173874135280583704066728056407909878439808097867078825161603199382577910893194533767766647929492895386104020182529720669639208364373178214829260800 : Int) = (309698908436773036119251717166676728047321478339130253928533550595186513501824945316979516064975726893877405773023849410603373237013865251 : Int) * 1 * 22451764645272347748270561167408133456112815819756879616195734157650323206398765155821786389067535533295858985790772208040365059441339278416728746356429658521600 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G025082P06LogY) * q11EdgeS003G025082P06LogP6) / ((1 : Rat) - (q11EdgeS003G025082P06LogY ^ 2)))) = N3.frac (309698908436773036119251717166676728047321478339130253928533550595186513501824945316979516064975726893877405773023849410603373237013865251) (11225882322636173874135280583704066728056407909878439808097867078825161603199382577910893194533767766647929492895386104020182529720669639208364373178214829260800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS003G025082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G025082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS003G025082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G025082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((530910814263 : Int) * 1099511627776 - (1061821628525 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G025082P06LogUp - q11EdgeS003G025082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1061821628525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1061821628525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1061821628525 : Int) = (1 : Int) * 1099511627776 * (1061821628525 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G025082P06LogUp - q11EdgeS003G025082P06LogDown) / q11EdgeS003G025082P06LogDown) = N3.frac (1) (1061821628525) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1850971898217263225089011369765297811092222995975459732367928640439002257188126664214803340113498482722868043774579819252906580068701180885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (11225882322636173874135280583704066728056407909878439808097867078825161603199382577910893194533767766647929492895386104020182529720669639208364373178214829260800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (123484705548997912615488086420744734008620487008662837889076537867076777635193208357019825139871445433127224421849247144222007826927366031292008104960363121868800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-64562188247587097859584533929991469223974292905041262300529498533187726985729485935070640858448043373142354014761994241535777186431356424 : Int) * 11225882322636173874135280583704066728056407909878439808097867078825161603199382577910893194533767766647929492895386104020182529720669639208364373178214829260800 - (309698908436773036119251717166676728047321478339130253928533550595186513501824945316979516064975726893877405773023849410603373237013865251 : Int) * 1850971898217263225089011369765297811092222995975459732367928640439002257188126664214803340113498482722868043774579819252906580068701180885) * (123484705548997912615488086420744734008620487008662837889076537867076777635193208357019825139871445433127224421849247144222007826927366031292008104960363121868800 : Int) = (-4307165772225288315074180802210756358921588864879594860996250955680554558739251032294390215518448904414259896814642363273285495134826166954053962315038850826881 : Int) * 1850971898217263225089011369765297811092222995975459732367928640439002257188126664214803340113498482722868043774579819252906580068701180885 * 11225882322636173874135280583704066728056407909878439808097867078825161603199382577910893194533767766647929492895386104020182529720669639208364373178214829260800 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G025082P06LogY * q11EdgeS003G025082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G025082P06LogY) * q11EdgeS003G025082P06LogP6) / ((1 : Rat) - (q11EdgeS003G025082P06LogY ^ 2))))) = N3.frac (-4307165772225288315074180802210756358921588864879594860996250955680554558739251032294390215518448904414259896814642363273285495134826166954053962315038850826881) (123484705548997912615488086420744734008620487008662837889076537867076777635193208357019825139871445433127224421849247144222007826927366031292008104960363121868800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G025082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (123484705548997912615488086420744734008620487008662837889076537867076777635193208357019825139871445433127224421849247144222007826927366031292008104960363121868800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2355283843021353008565675476469893150494012584851509816915064580289397766784538428440472128674916180288834083973870222935142666376635857225265657519538176000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-4307165772225288315074180802210756358921588864879594860996250955680554558739251032294390215518448904414259896814642363273285495134826166954053962315038850826881 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 123484705548997912615488086420744734008620487008662837889076537867076777635193208357019825139871445433127224421849247144222007826927366031292008104960363121868800) * (2355283843021353008565675476469893150494012584851509816915064580289397766784538428440472128674916180288834083973870222935142666376635857225265657519538176000000000000000000000 : Int) = (1550405687739136663382312462953402592017077322529450381012062942357543980082653304400632884718417458572965738469557741941185534506563214470932635668792717771220710578527475267 : Int) * 123484705548997912615488086420744734008620487008662837889076537867076777635193208357019825139871445433127224421849247144222007826927366031292008104960363121868800 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G025082P06LogY * q11EdgeS003G025082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G025082P06LogY) * q11EdgeS003G025082P06LogP6) / ((1 : Rat) - (q11EdgeS003G025082P06LogY ^ 2))))) + ((q11EdgeS003G025082P06LogK : Rat) * L2.lo)) = N3.frac (1550405687739136663382312462953402592017077322529450381012062942357543980082653304400632884718417458572965738469557741941185534506563214470932635668792717771220710578527475267) (2355283843021353008565675476469893150494012584851509816915064580289397766784538428440472128674916180288834083973870222935142666376635857225265657519538176000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1850971898217263225089011369765297811092222995975459732367928640439002257188126664214803340113498482722868043774579819252906580068701180885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (11225882322636173874135280583704066728056407909878439808097867078825161603199382577910893194533767766647929492895386104020182529720669639208364373178214829260800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (5880224073761805362642289829559273048029547000412516089956025612717941792152057540810467863803402163482248781992821292582000372710826953871048004998112529612800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-64562188247587097859584533929991469223974292905041262300529498533187726985729485935070640858448043373142354014761994241535777186431356424 : Int) * 11225882322636173874135280583704066728056407909878439808097867078825161603199382577910893194533767766647929492895386104020182529720669639208364373178214829260800 + (309698908436773036119251717166676728047321478339130253928533550595186513501824945316979516064975726893877405773023849410603373237013865251 : Int) * 1850971898217263225089011369765297811092222995975459732367928640439002257188126664214803340113498482722868043774579819252906580068701180885) * (5880224073761805362642289829559273048029547000412516089956025612717941792152057540810467863803402163482248781992821292582000372710826953871048004998112529612800 : Int) = (-205103132010728015003207972677387969148903110814377522522819518245575890150134442580061719629590893124632683212438709394362866295610459155572413719229740275779 : Int) * 1850971898217263225089011369765297811092222995975459732367928640439002257188126664214803340113498482722868043774579819252906580068701180885 * 11225882322636173874135280583704066728056407909878439808097867078825161603199382577910893194533767766647929492895386104020182529720669639208364373178214829260800 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G025082P06LogY * q11EdgeS003G025082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G025082P06LogY) * q11EdgeS003G025082P06LogP6) / ((1 : Rat) - (q11EdgeS003G025082P06LogY ^ 2))))) = N3.frac (-205103132010728015003207972677387969148903110814377522522819518245575890150134442580061719629590893124632683212438709394362866295610459155572413719229740275779) (5880224073761805362642289829559273048029547000412516089956025612717941792152057540810467863803402163482248781992821292582000372710826953871048004998112529612800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (5880224073761805362642289829559273048029547000412516089956025612717941792152057540810467863803402163482248781992821292582000372710826953871048004998112529612800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1061821628525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (41161568516332637538496028806914911336206829002887612629692179289025592545064402785673275046623815144375741473949749048074002608975788677097336034986787707289600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-205103132010728015003207972677387969148903110814377522522819518245575890150134442580061719629590893124632683212438709394362866295610459155572413719229740275779 : Int) * 1061821628525 + (1 : Int) * 5880224073761805362642289829559273048029547000412516089956025612717941792152057540810467863803402163482248781992821292582000372710826953871048004998112529612800) * (41161568516332637538496028806914911336206829002887612629692179289025592545064402785673275046623815144375741473949749048074002608975788677097336034986787707289600 : Int) = (-1435721924036331055026713033863211357877346270417758469950034585294539754205483993469227173688452682550449459185571406607971662540183629744805011971655805430229 : Int) * 5880224073761805362642289829559273048029547000412516089956025612717941792152057540810467863803402163482248781992821292582000372710826953871048004998112529612800 * 1061821628525 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G025082P06LogY * q11EdgeS003G025082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G025082P06LogY) * q11EdgeS003G025082P06LogP6) / ((1 : Rat) - (q11EdgeS003G025082P06LogY ^ 2))))) + ((q11EdgeS003G025082P06LogUp - q11EdgeS003G025082P06LogDown) / q11EdgeS003G025082P06LogDown)) = N3.frac (-1435721924036331055026713033863211357877346270417758469950034585294539754205483993469227173688452682550449459185571406607971662540183629744805011971655805430229) (41161568516332637538496028806914911336206829002887612629692179289025592545064402785673275046623815144375741473949749048074002608975788677097336034986787707289600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G025082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (41161568516332637538496028806914911336206829002887612629692179289025592545064402785673275046623815144375741473949749048074002608975788677097336034986787707289600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (785094614340451002855225158823297716831337528283836605638354860096465922261512809480157376224972060096278027991290074311714222125545285741755219173179392000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1435721924036331055026713033863211357877346270417758469950034585294539754205483993469227173688452682550449459185571406607971662540183629744805011971655805430229 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 41161568516332637538496028806914911336206829002887612629692179289025592545064402785673275046623815144375741473949749048074002608975788677097336034986787707289600) * (785094614340451002855225158823297716831337528283836605638354860096465922261512809480157376224972060096278027991290074311714222125545285741755219173179392000000000000000000000 : Int) = (516801895913784939112702115782810681751568995586898246263885582472997029348813941672730044418419197827340682051789274403689866914582735593906999608224223086365142815173223231 : Int) * 41161568516332637538496028806914911336206829002887612629692179289025592545064402785673275046623815144375741473949749048074002608975788677097336034986787707289600 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G025082P06LogY * q11EdgeS003G025082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G025082P06LogY) * q11EdgeS003G025082P06LogP6) / ((1 : Rat) - (q11EdgeS003G025082P06LogY ^ 2))))) + ((q11EdgeS003G025082P06LogUp - q11EdgeS003G025082P06LogDown) / q11EdgeS003G025082P06LogDown)) + ((q11EdgeS003G025082P06LogK : Rat) * L2.hi)) = N3.frac (516801895913784939112702115782810681751568995586898246263885582472997029348813941672730044418419197827340682051789274403689866914582735593906999608224223086365142815173223231) (785094614340451002855225158823297716831337528283836605638354860096465922261512809480157376224972060096278027991290074311714222125545285741755219173179392000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2355283843021353008565675476469893150494012584851509816915064580289397766784538428440472128674916180288834083973870222935142666376635857225265657519538176000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (723772247871 : Int) * 2355283843021353008565675476469893150494012584851509816915064580289397766784538428440472128674916180288834083973870222935142666376635857225265657519538176000000000000000000000 ≤ (1550405687739136663382312462953402592017077322529450381012062942357543980082653304400632884718417458572965738469557741941185534506563214470932635668792717771220710578527475267 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1414754755020092810833846998316727419871363188356778084120659159695059663062897637773294862100058173012108183175746015037591799626599122981259776050622958760127003958750216192 rfl
  have hInt115 : (1550405687739136663382312462953402592017077322529450381012062942357543980082653304400632884718417458572965738469557741941185534506563214470932635668792717771220710578527475267 : Int) * 1099511627776 < ((723772247871 : Int)+1) * 2355283843021353008565675476469893150494012584851509816915064580289397766784538428440472128674916180288834083973870222935142666376635857225265657519538176000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 940529088001260197731828478153165730622649396494731732794405420594338103721640790667177266574858007276725900798124207897550866750036734244005881468915217239872996041249783807 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G025082P06LogY * q11EdgeS003G025082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G025082P06LogY) * q11EdgeS003G025082P06LogP6) / ((1 : Rat) - (q11EdgeS003G025082P06LogY ^ 2))))) + ((q11EdgeS003G025082P06LogK : Rat) * L2.lo))) = N3.frac (723772247871) 1099511627776 := root129_rdn_cert (723772247871 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (785094614340451002855225158823297716831337528283836605638354860096465922261512809480157376224972060096278027991290074311714222125545285741755219173179392000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((723772247873 : Int)-1) * 785094614340451002855225158823297716831337528283836605638354860096465922261512809480157376224972060096278027991290074311714222125545285741755219173179392000000000000000000000 < (516801895913784939112702115782810681751568995586898246263885582472997029348813941672730044418419197827340682051789274403689866914582735593906999608224223086365142815173223231 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 499452326197149059930990218205433241379052701254060635467643986266130354770555437647237923589694860129538711147651542451841109640973375038728001536042983817821786125428064255 rfl
  have hInt119 : (516801895913784939112702115782810681751568995586898246263885582472997029348813941672730044418419197827340682051789274403689866914582735593906999608224223086365142815173223231 : Int) * 1099511627776 ≤ (723772247873 : Int) * 785094614340451002855225158823297716831337528283836605638354860096465922261512809480157376224972060096278027991290074311714222125545285741755219173179392000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 285642288143301942924234940617864475452284827029775970170710873830335567490957371832919452635277199966739316843638531859873112484571910703027217637136408182178213874571935744 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G025082P06LogY * q11EdgeS003G025082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G025082P06LogY) * q11EdgeS003G025082P06LogP6) / ((1 : Rat) - (q11EdgeS003G025082P06LogY ^ 2))))) + ((q11EdgeS003G025082P06LogUp - q11EdgeS003G025082P06LogDown) / q11EdgeS003G025082P06LogDown)) + ((q11EdgeS003G025082P06LogK : Rat) * L2.hi))) = N3.frac (723772247873) 1099511627776 := root129_rup_cert (723772247873 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G025082P06LogPositive.lo = N3.frac (723772247871) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G025082P06LogPositive.hi = N3.frac (723772247873) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (723772247871 : Int) * 1099511627776 = (723772247871 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G025082P06LogY * q11EdgeS003G025082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G025082P06LogY) * q11EdgeS003G025082P06LogP6) / ((1 : Rat) - (q11EdgeS003G025082P06LogY ^ 2))))) + ((q11EdgeS003G025082P06LogK : Rat) * L2.lo))) = q11EdgeS003G025082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (723772247873 : Int) * 1099511627776 = (723772247873 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G025082P06LogY * q11EdgeS003G025082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G025082P06LogY) * q11EdgeS003G025082P06LogP6) / ((1 : Rat) - (q11EdgeS003G025082P06LogY ^ 2))))) + ((q11EdgeS003G025082P06LogUp - q11EdgeS003G025082P06LogDown) / q11EdgeS003G025082P06LogDown)) + ((q11EdgeS003G025082P06LogK : Rat) * L2.hi))) = q11EdgeS003G025082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G025082P06LogValue : QI := ⟨((723772247871 : Rat) / 1099511627776), ((723772247873 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G025082P06LogValue_exact : logI q11EdgeS003G025082P06LogArgument = q11EdgeS003G025082P06LogValue := by
  refine q11LogI082_exact q11EdgeS003G025082P06LogArgument q11EdgeS003G025082P06LogK q11EdgeS003G025082P06LogPositive q11EdgeS003G025082P06LogValue q11EdgeS003G025082P06LogK_exact q11EdgeS003G025082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G025082P06LogArgument = N3.frac (50719334585307815906155765772256356902223521) (26259823981464991623302801929116738025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (26259823981464991623302801929116738025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26259823981464991623302801929116738024999999 rfl
  have hInt7 : (0 : Int) * 26259823981464991623302801929116738025000000 < (50719334585307815906155765772256356902223521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50719334585307815906155765772256356902223520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G025082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G025082P06LogPositive.lo = N3.frac (723772247871) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G025082P06LogPositive.hi = N3.frac (723772247873) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G025082P06LogValue.lo = N3.frac (723772247871) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G025082P06LogValue.hi = N3.frac (723772247873) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (723772247871 : Int) * 1099511627776 = (723772247871 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G025082P06LogPositive.lo = q11EdgeS003G025082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (723772247873 : Int) * 1099511627776 = (723772247873 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G025082P06LogPositive.hi = q11EdgeS003G025082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G025082P06AtanMagnitude : Rat := ((6888875995119216650961 : Rat) / 1806300669650000000000)
def q11EdgeS003G025082P06AtanReduced : Rat := ((1806300669650000000000 : Rat) / 6888875995119216650961)
def q11EdgeS003G025082P06AtanRatio : Rat := ((336326683480783349039 : Rat) / 29361804650126866603844)
def q11EdgeS003G025082P06AtanDown : Rat := ((6297213397 : Rat) / 549755813888)
def q11EdgeS003G025082P06AtanUp : Rat := ((12594426795 : Rat) / 1099511627776)
def q11EdgeS003G025082P06AtanIndex : Nat := 1
theorem q11EdgeS003G025082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G025082P06AtanArgument = q11EdgeS003G025082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS003G025082P06AtanArgument = N3.frac (6888875995119216650961) (1806300669650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1806300669650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1806300669649999999999 rfl
  have hInt5 : (0 : Int) * 1806300669650000000000 ≤ (6888875995119216650961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6888875995119216650961 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G025082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G025082P06AtanMagnitude = N3.frac (6888875995119216650961) (1806300669650000000000) := rfl
  have hInt8 : (1806300669650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1806300669650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6888875995119216650961 : Int) * 1806300669650000000000 = (6888875995119216650961 : Int) * 1806300669650000000000 := rfl
  have hBridge11 : q11EdgeS003G025082P06AtanArgument = q11EdgeS003G025082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G025082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS003G025082P06AtanMagnitude = q11EdgeS003G025082P06AtanReduced := by
  have hBridge1 : q11EdgeS003G025082P06AtanMagnitude = N3.frac (6888875995119216650961) (1806300669650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1806300669650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1806300669649999999999 rfl
  have hInt5 : (1 : Int) * 1806300669650000000000 < (6888875995119216650961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5082575325469216650960 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G025082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1806300669650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6888875995119216650961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6888875995119216650961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1806300669650000000000 * (6888875995119216650961 : Int) = (1806300669650000000000 : Int) * 1 * (6888875995119216650961 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G025082P06AtanMagnitude) = N3.frac (1806300669650000000000) (6888875995119216650961) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G025082P06AtanReduced = N3.frac (1806300669650000000000) (6888875995119216650961) := rfl
  have hInt14 : (6888875995119216650961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (6888875995119216650961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1806300669650000000000 : Int) * 6888875995119216650961 = (1806300669650000000000 : Int) * 6888875995119216650961 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G025082P06AtanMagnitude) = q11EdgeS003G025082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G025082P06AtanIndex_exact : atIdx q11EdgeS003G025082P06AtanReduced = q11EdgeS003G025082P06AtanIndex := by
  have hBridge1 : q11EdgeS003G025082P06AtanReduced = N3.frac (1806300669650000000000) (6888875995119216650961) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (6888875995119216650961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6888875995119216650960 rfl
  have hInt12 : (1 : Int) * 6888875995119216650961 ≤ (1806300669650000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7561529362080783349039 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G025082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (6888875995119216650961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6888875995119216650960 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1806300669650000000000 : Int) * 8 < (3 : Int) * 6888875995119216650961 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6216222628157649952882 rfl
  have hBridge25 : q11EdgeS003G025082P06AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G025082P06AtanIndex]
theorem q11EdgeS003G025082P06AtanRatio_exact : (q11EdgeS003G025082P06AtanReduced - (q11EdgeS003G025082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS003G025082P06AtanReduced * ((q11EdgeS003G025082P06AtanIndex : Rat) / 4)) = q11EdgeS003G025082P06AtanRatio := by
  have hBridge1 : q11EdgeS003G025082P06AtanReduced = N3.frac (1806300669650000000000) (6888875995119216650961) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G025082P06AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G025082P06AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G025082P06AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G025082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (6888875995119216650961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27555503980476866603844 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1806300669650000000000 : Int) * 4 - (1 : Int) * 6888875995119216650961) * (27555503980476866603844 : Int) = (336326683480783349039 : Int) * 6888875995119216650961 * 4 := rfl
  have hBridge16 : (q11EdgeS003G025082P06AtanReduced - ((q11EdgeS003G025082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (336326683480783349039) (27555503980476866603844) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (6888875995119216650961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6888875995119216650961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1806300669650000000000 : Int) * (1 : Int) * (6888875995119216650961 : Int) = (451575167412500000000 : Int) * 6888875995119216650961 * 4 := rfl
  have hBridge22 : (q11EdgeS003G025082P06AtanReduced * ((q11EdgeS003G025082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (451575167412500000000) (6888875995119216650961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6888875995119216650961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6888875995119216650961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 6888875995119216650961 + (451575167412500000000 : Int) * 1) * (6888875995119216650961 : Int) = (7340451162531716650961 : Int) * 1 * 6888875995119216650961 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G025082P06AtanReduced * ((q11EdgeS003G025082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (7340451162531716650961) (6888875995119216650961) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (27555503980476866603844 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6888875995119216650961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29361804650126866603844 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7340451162531716650961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (336326683480783349039 : Int) * 6888875995119216650961 * (29361804650126866603844 : Int) = (336326683480783349039 : Int) * 27555503980476866603844 * (7340451162531716650961 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G025082P06AtanReduced - ((q11EdgeS003G025082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G025082P06AtanReduced * ((q11EdgeS003G025082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (336326683480783349039) (29361804650126866603844) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G025082P06AtanRatio = N3.frac (336326683480783349039) (29361804650126866603844) := rfl
  have hInt35 : (29361804650126866603844 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (29361804650126866603844 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (336326683480783349039 : Int) * 29361804650126866603844 = (336326683480783349039 : Int) * 29361804650126866603844 := rfl
  have hBridge38 : ((q11EdgeS003G025082P06AtanReduced - ((q11EdgeS003G025082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G025082P06AtanReduced * ((q11EdgeS003G025082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G025082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G025082P06AtanDown_exact : rdn q11EdgeS003G025082P06AtanRatio = q11EdgeS003G025082P06AtanDown := by
  have hBridge1 : q11EdgeS003G025082P06AtanRatio = N3.frac (336326683480783349039) (29361804650126866603844) := rfl
  have hInt2 : 0 < (29361804650126866603844 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (12594426794 : Int) * 29361804650126866603844 ≤ (336326683480783349039 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12708025462750998311128 rfl
  have hInt4 : (336326683480783349039 : Int) * 1099511627776 < ((12594426794 : Int)+1) * 29361804650126866603844 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16653779187375868292715 rfl
  have hBridge5 : (rdn q11EdgeS003G025082P06AtanRatio) = N3.frac (12594426794) 1099511627776 := root129_rdn_cert (12594426794 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G025082P06AtanDown = N3.frac (6297213397) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12594426794 : Int) * 549755813888 = (6297213397 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G025082P06AtanRatio) = q11EdgeS003G025082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G025082P06AtanUp_exact : rup q11EdgeS003G025082P06AtanRatio = q11EdgeS003G025082P06AtanUp := by
  have hBridge1 : q11EdgeS003G025082P06AtanRatio = N3.frac (336326683480783349039) (29361804650126866603844) := rfl
  have hInt2 : 0 < (29361804650126866603844 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((12594426795 : Int)-1) * 29361804650126866603844 < (336326683480783349039 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12708025462750998311127 rfl
  have hInt4 : (336326683480783349039 : Int) * 1099511627776 ≤ (12594426795 : Int) * 29361804650126866603844 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16653779187375868292716 rfl
  have hBridge5 : (rup q11EdgeS003G025082P06AtanRatio) = N3.frac (12594426795) 1099511627776 := root129_rup_cert (12594426795 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G025082P06AtanUp = N3.frac (12594426795) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12594426795 : Int) * 1099511627776 = (12594426795 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G025082P06AtanRatio) = q11EdgeS003G025082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G025082P06AtanH0 : Rat := ((8737406771036323612614676969633444440648217816457259570586127548575995261281140111299388398337879225938425273746645461437 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS003G025082P06AtanH1 : Rat := ((9636214167575445934641237972385054700503081533399972065396356756759471732907095320207537714585947 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS003G025082P06AtanH2 : Rat := ((19129848051906673622624538762965896802839238456944279820899486216891986637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS003G025082P06AtanH3 : Rat := ((9042118638357705905446644191253798603920104831375 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G025082P06AtanH4 : Rat := ((3324189109871124023925503 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G025082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G025082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G025082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G025082P06AtanP1 : Rat := ((39654896567356279609 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G025082P06AtanP2 : Rat := ((1572510821767724847576779339765789192881 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G025082P06AtanP3 : Rat := ((62357753988247554470300699006909159989473501264743068263529 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G025082P06AtanP4 : Rat := ((2472790284576605302319523721808667292902034785260298118966926459251333421080161 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G025082P06AtanP5 : Rat := ((98058242967648783407192430040683310368818299429259403507815067612556139112597861374698359118737049 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G025082P06AtanP6 : Rat := ((3888489482458803785659342565330320481441302789795145009027224945781362907724241424212653834702952683645576003391533841 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G025082P06AtanH6_exact : hsum (-q11EdgeS003G025082P06AtanDown ^ 2) 6 0 = q11EdgeS003G025082P06AtanH6 := by
  have hBridge1 : q11EdgeS003G025082P06AtanDown = N3.frac (6297213397) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6297213397 : Int) * (6297213397 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (39654896567356279609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G025082P06AtanDown * q11EdgeS003G025082P06AtanDown) = N3.frac (39654896567356279609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P06AtanDown ^ 2) = (q11EdgeS003G025082P06AtanDown * q11EdgeS003G025082P06AtanDown) := pow_two q11EdgeS003G025082P06AtanDown
  have hBridge8 : (q11EdgeS003G025082P06AtanDown ^ 2) = N3.frac (39654896567356279609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082P06AtanDown ^ 2)) = N3.frac (-39654896567356279609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (39654896567356279609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G025082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G025082P06AtanH5_exact : hsum (-q11EdgeS003G025082P06AtanDown ^ 2) 5 1 = q11EdgeS003G025082P06AtanH5 := by
  have hBridge1 : q11EdgeS003G025082P06AtanDown = N3.frac (6297213397) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6297213397 : Int) * (6297213397 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (39654896567356279609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G025082P06AtanDown * q11EdgeS003G025082P06AtanDown) = N3.frac (39654896567356279609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P06AtanDown ^ 2) = (q11EdgeS003G025082P06AtanDown * q11EdgeS003G025082P06AtanDown) := pow_two q11EdgeS003G025082P06AtanDown
  have hBridge8 : (q11EdgeS003G025082P06AtanDown ^ 2) = N3.frac (39654896567356279609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082P06AtanDown ^ 2)) = N3.frac (-39654896567356279609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (39654896567356279609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G025082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-39654896567356279609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G025082P06AtanDown ^ 2)) * q11EdgeS003G025082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G025082P06AtanDown ^ 2)) * q11EdgeS003G025082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G025082P06AtanDown ^ 2)) * q11EdgeS003G025082P06AtanH6)) = q11EdgeS003G025082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G025082P06AtanDown ^ 2) 5 0 q11EdgeS003G025082P06AtanH6 q11EdgeS003G025082P06AtanH5 q11EdgeS003G025082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4f44ee6892bc1008 : q11EdgeS003G025082P06AtanH4 = N3.frac (3324189109871124023925503) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G025082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P06AtanH4_exact : hsum (-q11EdgeS003G025082P06AtanDown ^ 2) 4 2 = q11EdgeS003G025082P06AtanH4 := by
  have hBridge1 : q11EdgeS003G025082P06AtanDown = N3.frac (6297213397) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6297213397 : Int) * (6297213397 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (39654896567356279609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G025082P06AtanDown * q11EdgeS003G025082P06AtanDown) = N3.frac (39654896567356279609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P06AtanDown ^ 2) = (q11EdgeS003G025082P06AtanDown * q11EdgeS003G025082P06AtanDown) := pow_two q11EdgeS003G025082P06AtanDown
  have hBridge8 : (q11EdgeS003G025082P06AtanDown ^ 2) = N3.frac (39654896567356279609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082P06AtanDown ^ 2)) = N3.frac (-39654896567356279609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (39654896567356279609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082P06AtanH4 = N3.frac (3324189109871124023925503) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4f44ee6892bc1008
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G025082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-39654896567356279609 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-39654896567356279609 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G025082P06AtanDown ^ 2)) * q11EdgeS003G025082P06AtanH5) = N3.frac (-39654896567356279609) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-39654896567356279609 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324189109871124023925503 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G025082P06AtanDown ^ 2)) * q11EdgeS003G025082P06AtanH5)) = N3.frac (3324189109871124023925503) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324189109871124023925503 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324189109871124023925503 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G025082P06AtanDown ^ 2)) * q11EdgeS003G025082P06AtanH5)) = q11EdgeS003G025082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G025082P06AtanDown ^ 2) 4 1 q11EdgeS003G025082P06AtanH5 q11EdgeS003G025082P06AtanH4 q11EdgeS003G025082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1a00f650f6f30062 : q11EdgeS003G025082P06AtanH3 = N3.frac (9042118638357705905446644191253798603920104831375) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G025082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P06AtanH3_exact : hsum (-q11EdgeS003G025082P06AtanDown ^ 2) 3 3 = q11EdgeS003G025082P06AtanH3 := by
  have hBridge1 : q11EdgeS003G025082P06AtanDown = N3.frac (6297213397) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6297213397 : Int) * (6297213397 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (39654896567356279609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G025082P06AtanDown * q11EdgeS003G025082P06AtanDown) = N3.frac (39654896567356279609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P06AtanDown ^ 2) = (q11EdgeS003G025082P06AtanDown * q11EdgeS003G025082P06AtanDown) := pow_two q11EdgeS003G025082P06AtanDown
  have hBridge8 : (q11EdgeS003G025082P06AtanDown ^ 2) = N3.frac (39654896567356279609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082P06AtanDown ^ 2)) = N3.frac (-39654896567356279609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (39654896567356279609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082P06AtanH3 = N3.frac (9042118638357705905446644191253798603920104831375) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1a00f650f6f30062
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G025082P06AtanH4 = N3.frac (3324189109871124023925503) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4f44ee6892bc1008
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-39654896567356279609 : Int) * (3324189109871124023925503 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-131820375322271562665101596886082885853968327 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G025082P06AtanDown ^ 2)) * q11EdgeS003G025082P06AtanH4) = N3.frac (-131820375322271562665101596886082885853968327) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-131820375322271562665101596886082885853968327 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9042118638357705905446644191253798603920104831375 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G025082P06AtanDown ^ 2)) * q11EdgeS003G025082P06AtanH4)) = N3.frac (9042118638357705905446644191253798603920104831375) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9042118638357705905446644191253798603920104831375 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9042118638357705905446644191253798603920104831375 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G025082P06AtanDown ^ 2)) * q11EdgeS003G025082P06AtanH4)) = q11EdgeS003G025082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G025082P06AtanDown ^ 2) 3 2 q11EdgeS003G025082P06AtanH4 q11EdgeS003G025082P06AtanH3 q11EdgeS003G025082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4259df638d15a284 : q11EdgeS003G025082P06AtanH2 = N3.frac (19129848051906673622624538762965896802839238456944279820899486216891986637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G025082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P06AtanH2_exact : hsum (-q11EdgeS003G025082P06AtanDown ^ 2) 2 4 = q11EdgeS003G025082P06AtanH2 := by
  have hBridge1 : q11EdgeS003G025082P06AtanDown = N3.frac (6297213397) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6297213397 : Int) * (6297213397 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (39654896567356279609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G025082P06AtanDown * q11EdgeS003G025082P06AtanDown) = N3.frac (39654896567356279609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P06AtanDown ^ 2) = (q11EdgeS003G025082P06AtanDown * q11EdgeS003G025082P06AtanDown) := pow_two q11EdgeS003G025082P06AtanDown
  have hBridge8 : (q11EdgeS003G025082P06AtanDown ^ 2) = N3.frac (39654896567356279609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082P06AtanDown ^ 2)) = N3.frac (-39654896567356279609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (39654896567356279609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082P06AtanH2 = N3.frac (19129848051906673622624538762965896802839238456944279820899486216891986637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_4259df638d15a284
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G025082P06AtanH3 = N3.frac (9042118638357705905446644191253798603920104831375) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1a00f650f6f30062
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-39654896567356279609 : Int) * (9042118638357705905446644191253798603920104831375 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-358564279353839228920897453203550271047122782406342002206186295932375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G025082P06AtanDown ^ 2)) * q11EdgeS003G025082P06AtanH3) = N3.frac (-358564279353839228920897453203550271047122782406342002206186295932375) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-358564279353839228920897453203550271047122782406342002206186295932375 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19129848051906673622624538762965896802839238456944279820899486216891986637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G025082P06AtanDown ^ 2)) * q11EdgeS003G025082P06AtanH3)) = N3.frac (19129848051906673622624538762965896802839238456944279820899486216891986637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19129848051906673622624538762965896802839238456944279820899486216891986637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19129848051906673622624538762965896802839238456944279820899486216891986637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G025082P06AtanDown ^ 2)) * q11EdgeS003G025082P06AtanH3)) = q11EdgeS003G025082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G025082P06AtanDown ^ 2) 2 3 q11EdgeS003G025082P06AtanH3 q11EdgeS003G025082P06AtanH2 q11EdgeS003G025082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6b89ecf765fd27dc : q11EdgeS003G025082P06AtanH1 = N3.frac (9636214167575445934641237972385054700503081533399972065396356756759471732907095320207537714585947) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G025082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P06AtanH1_exact : hsum (-q11EdgeS003G025082P06AtanDown ^ 2) 1 5 = q11EdgeS003G025082P06AtanH1 := by
  have hBridge1 : q11EdgeS003G025082P06AtanDown = N3.frac (6297213397) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6297213397 : Int) * (6297213397 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (39654896567356279609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G025082P06AtanDown * q11EdgeS003G025082P06AtanDown) = N3.frac (39654896567356279609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P06AtanDown ^ 2) = (q11EdgeS003G025082P06AtanDown * q11EdgeS003G025082P06AtanDown) := pow_two q11EdgeS003G025082P06AtanDown
  have hBridge8 : (q11EdgeS003G025082P06AtanDown ^ 2) = N3.frac (39654896567356279609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082P06AtanDown ^ 2)) = N3.frac (-39654896567356279609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (39654896567356279609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082P06AtanH1 = N3.frac (9636214167575445934641237972385054700503081533399972065396356756759471732907095320207537714585947) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6b89ecf765fd27dc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G025082P06AtanH2 = N3.frac (19129848051906673622624538762965896802839238456944279820899486216891986637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_4259df638d15a284
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-39654896567356279609 : Int) * (19129848051906673622624538762965896802839238456944279820899486216891986637 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-758592145847601164426365997104254052089260826332424013147372282183670517279036341373263584933 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G025082P06AtanDown ^ 2)) * q11EdgeS003G025082P06AtanH2) = N3.frac (-758592145847601164426365997104254052089260826332424013147372282183670517279036341373263584933) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-758592145847601164426365997104254052089260826332424013147372282183670517279036341373263584933 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9636214167575445934641237972385054700503081533399972065396356756759471732907095320207537714585947 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G025082P06AtanDown ^ 2)) * q11EdgeS003G025082P06AtanH2)) = N3.frac (9636214167575445934641237972385054700503081533399972065396356756759471732907095320207537714585947) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9636214167575445934641237972385054700503081533399972065396356756759471732907095320207537714585947 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9636214167575445934641237972385054700503081533399972065396356756759471732907095320207537714585947 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G025082P06AtanDown ^ 2)) * q11EdgeS003G025082P06AtanH2)) = q11EdgeS003G025082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G025082P06AtanDown ^ 2) 1 4 q11EdgeS003G025082P06AtanH2 q11EdgeS003G025082P06AtanH1 q11EdgeS003G025082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_62e8ffd8b264cebf : q11EdgeS003G025082P06AtanH0 = N3.frac (8737406771036323612614676969633444440648217816457259570586127548575995261281140111299388398337879225938425273746645461437) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G025082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P06AtanH0_exact : hsum (-q11EdgeS003G025082P06AtanDown ^ 2) 0 6 = q11EdgeS003G025082P06AtanH0 := by
  have hBridge1 : q11EdgeS003G025082P06AtanDown = N3.frac (6297213397) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6297213397 : Int) * (6297213397 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (39654896567356279609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G025082P06AtanDown * q11EdgeS003G025082P06AtanDown) = N3.frac (39654896567356279609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P06AtanDown ^ 2) = (q11EdgeS003G025082P06AtanDown * q11EdgeS003G025082P06AtanDown) := pow_two q11EdgeS003G025082P06AtanDown
  have hBridge8 : (q11EdgeS003G025082P06AtanDown ^ 2) = N3.frac (39654896567356279609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082P06AtanDown ^ 2)) = N3.frac (-39654896567356279609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (39654896567356279609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082P06AtanH0 = N3.frac (8737406771036323612614676969633444440648217816457259570586127548575995261281140111299388398337879225938425273746645461437) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_62e8ffd8b264cebf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G025082P06AtanH1 = N3.frac (9636214167575445934641237972385054700503081533399972065396356756759471732907095320207537714585947) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6b89ecf765fd27dc
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-39654896567356279609 : Int) * (9636214167575445934641237972385054700503081533399972065396356756759471732907095320207537714585947 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-382123076116097500322962974403356766265164161157882498085996749535998766081313887839286345399666566852549383794054723 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G025082P06AtanDown ^ 2)) * q11EdgeS003G025082P06AtanH1) = N3.frac (-382123076116097500322962974403356766265164161157882498085996749535998766081313887839286345399666566852549383794054723) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-382123076116097500322962974403356766265164161157882498085996749535998766081313887839286345399666566852549383794054723 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8737406771036323612614676969633444440648217816457259570586127548575995261281140111299388398337879225938425273746645461437 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G025082P06AtanDown ^ 2)) * q11EdgeS003G025082P06AtanH1)) = N3.frac (8737406771036323612614676969633444440648217816457259570586127548575995261281140111299388398337879225938425273746645461437) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8737406771036323612614676969633444440648217816457259570586127548575995261281140111299388398337879225938425273746645461437 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8737406771036323612614676969633444440648217816457259570586127548575995261281140111299388398337879225938425273746645461437 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G025082P06AtanDown ^ 2)) * q11EdgeS003G025082P06AtanH1)) = q11EdgeS003G025082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G025082P06AtanDown ^ 2) 0 5 q11EdgeS003G025082P06AtanH1 q11EdgeS003G025082P06AtanH0 q11EdgeS003G025082P06AtanH1_exact hBridge33
theorem q11EdgeS003G025082P06AtanP0_exact : (q11EdgeS003G025082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G025082P06AtanP0 := by
  have hBridge1 : q11EdgeS003G025082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G025082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d1869b8f5757c337 : q11EdgeS003G025082P06AtanP1 = N3.frac (39654896567356279609) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G025082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P06AtanP1_exact : (q11EdgeS003G025082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G025082P06AtanP1 := by
  have hBridge1 : q11EdgeS003G025082P06AtanP1 = N3.frac (39654896567356279609) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d1869b8f5757c337
  have hBridge2 : q11EdgeS003G025082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G025082P06AtanDown = N3.frac (6297213397) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6297213397 : Int) * (6297213397 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (39654896567356279609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G025082P06AtanDown * q11EdgeS003G025082P06AtanDown) = N3.frac (39654896567356279609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P06AtanDown ^ 2) = (q11EdgeS003G025082P06AtanDown * q11EdgeS003G025082P06AtanDown) := pow_two q11EdgeS003G025082P06AtanDown
  have hBridge10 : (q11EdgeS003G025082P06AtanDown ^ 2) = N3.frac (39654896567356279609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (39654896567356279609 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (39654896567356279609 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082P06AtanP0 * (q11EdgeS003G025082P06AtanDown ^ 2)) = N3.frac (39654896567356279609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (39654896567356279609 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (39654896567356279609 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G025082P06AtanP0 * (q11EdgeS003G025082P06AtanDown ^ 2)) = q11EdgeS003G025082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P06AtanDown ^ 2) 0 q11EdgeS003G025082P06AtanP0 q11EdgeS003G025082P06AtanP1 q11EdgeS003G025082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3ef82957a7eaccad : q11EdgeS003G025082P06AtanP2 = N3.frac (1572510821767724847576779339765789192881) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G025082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P06AtanP2_exact : (q11EdgeS003G025082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G025082P06AtanP2 := by
  have hBridge1 : q11EdgeS003G025082P06AtanP2 = N3.frac (1572510821767724847576779339765789192881) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3ef82957a7eaccad
  have hBridge2 : q11EdgeS003G025082P06AtanP1 = N3.frac (39654896567356279609) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d1869b8f5757c337
  have hBridge3 : q11EdgeS003G025082P06AtanDown = N3.frac (6297213397) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6297213397 : Int) * (6297213397 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (39654896567356279609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G025082P06AtanDown * q11EdgeS003G025082P06AtanDown) = N3.frac (39654896567356279609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P06AtanDown ^ 2) = (q11EdgeS003G025082P06AtanDown * q11EdgeS003G025082P06AtanDown) := pow_two q11EdgeS003G025082P06AtanDown
  have hBridge10 : (q11EdgeS003G025082P06AtanDown ^ 2) = N3.frac (39654896567356279609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (39654896567356279609 : Int) * (39654896567356279609 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1572510821767724847576779339765789192881 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082P06AtanP1 * (q11EdgeS003G025082P06AtanDown ^ 2)) = N3.frac (1572510821767724847576779339765789192881) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1572510821767724847576779339765789192881 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1572510821767724847576779339765789192881 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G025082P06AtanP1 * (q11EdgeS003G025082P06AtanDown ^ 2)) = q11EdgeS003G025082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P06AtanDown ^ 2) 1 q11EdgeS003G025082P06AtanP1 q11EdgeS003G025082P06AtanP2 q11EdgeS003G025082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2a0d5344deaa0bea : q11EdgeS003G025082P06AtanP3 = N3.frac (62357753988247554470300699006909159989473501264743068263529) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G025082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P06AtanP3_exact : (q11EdgeS003G025082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G025082P06AtanP3 := by
  have hBridge1 : q11EdgeS003G025082P06AtanP3 = N3.frac (62357753988247554470300699006909159989473501264743068263529) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2a0d5344deaa0bea
  have hBridge2 : q11EdgeS003G025082P06AtanP2 = N3.frac (1572510821767724847576779339765789192881) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3ef82957a7eaccad
  have hBridge3 : q11EdgeS003G025082P06AtanDown = N3.frac (6297213397) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6297213397 : Int) * (6297213397 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (39654896567356279609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G025082P06AtanDown * q11EdgeS003G025082P06AtanDown) = N3.frac (39654896567356279609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P06AtanDown ^ 2) = (q11EdgeS003G025082P06AtanDown * q11EdgeS003G025082P06AtanDown) := pow_two q11EdgeS003G025082P06AtanDown
  have hBridge10 : (q11EdgeS003G025082P06AtanDown ^ 2) = N3.frac (39654896567356279609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1572510821767724847576779339765789192881 : Int) * (39654896567356279609 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (62357753988247554470300699006909159989473501264743068263529 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082P06AtanP2 * (q11EdgeS003G025082P06AtanDown ^ 2)) = N3.frac (62357753988247554470300699006909159989473501264743068263529) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (62357753988247554470300699006909159989473501264743068263529 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (62357753988247554470300699006909159989473501264743068263529 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G025082P06AtanP2 * (q11EdgeS003G025082P06AtanDown ^ 2)) = q11EdgeS003G025082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P06AtanDown ^ 2) 2 q11EdgeS003G025082P06AtanP2 q11EdgeS003G025082P06AtanP3 q11EdgeS003G025082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d13f7d86bb532e32 : q11EdgeS003G025082P06AtanP4 = N3.frac (2472790284576605302319523721808667292902034785260298118966926459251333421080161) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G025082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P06AtanP4_exact : (q11EdgeS003G025082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G025082P06AtanP4 := by
  have hBridge1 : q11EdgeS003G025082P06AtanP4 = N3.frac (2472790284576605302319523721808667292902034785260298118966926459251333421080161) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d13f7d86bb532e32
  have hBridge2 : q11EdgeS003G025082P06AtanP3 = N3.frac (62357753988247554470300699006909159989473501264743068263529) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2a0d5344deaa0bea
  have hBridge3 : q11EdgeS003G025082P06AtanDown = N3.frac (6297213397) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6297213397 : Int) * (6297213397 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (39654896567356279609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G025082P06AtanDown * q11EdgeS003G025082P06AtanDown) = N3.frac (39654896567356279609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P06AtanDown ^ 2) = (q11EdgeS003G025082P06AtanDown * q11EdgeS003G025082P06AtanDown) := pow_two q11EdgeS003G025082P06AtanDown
  have hBridge10 : (q11EdgeS003G025082P06AtanDown ^ 2) = N3.frac (39654896567356279609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (62357753988247554470300699006909159989473501264743068263529 : Int) * (39654896567356279609 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (2472790284576605302319523721808667292902034785260298118966926459251333421080161 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082P06AtanP3 * (q11EdgeS003G025082P06AtanDown ^ 2)) = N3.frac (2472790284576605302319523721808667292902034785260298118966926459251333421080161) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2472790284576605302319523721808667292902034785260298118966926459251333421080161 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (2472790284576605302319523721808667292902034785260298118966926459251333421080161 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G025082P06AtanP3 * (q11EdgeS003G025082P06AtanDown ^ 2)) = q11EdgeS003G025082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P06AtanDown ^ 2) 3 q11EdgeS003G025082P06AtanP3 q11EdgeS003G025082P06AtanP4 q11EdgeS003G025082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_bf2dbaae6b7137a3 : q11EdgeS003G025082P06AtanP5 = N3.frac (98058242967648783407192430040683310368818299429259403507815067612556139112597861374698359118737049) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G025082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P06AtanP5_exact : (q11EdgeS003G025082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G025082P06AtanP5 := by
  have hBridge1 : q11EdgeS003G025082P06AtanP5 = N3.frac (98058242967648783407192430040683310368818299429259403507815067612556139112597861374698359118737049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_bf2dbaae6b7137a3
  have hBridge2 : q11EdgeS003G025082P06AtanP4 = N3.frac (2472790284576605302319523721808667292902034785260298118966926459251333421080161) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d13f7d86bb532e32
  have hBridge3 : q11EdgeS003G025082P06AtanDown = N3.frac (6297213397) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6297213397 : Int) * (6297213397 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (39654896567356279609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G025082P06AtanDown * q11EdgeS003G025082P06AtanDown) = N3.frac (39654896567356279609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P06AtanDown ^ 2) = (q11EdgeS003G025082P06AtanDown * q11EdgeS003G025082P06AtanDown) := pow_two q11EdgeS003G025082P06AtanDown
  have hBridge10 : (q11EdgeS003G025082P06AtanDown ^ 2) = N3.frac (39654896567356279609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2472790284576605302319523721808667292902034785260298118966926459251333421080161 : Int) * (39654896567356279609 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (98058242967648783407192430040683310368818299429259403507815067612556139112597861374698359118737049 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082P06AtanP4 * (q11EdgeS003G025082P06AtanDown ^ 2)) = N3.frac (98058242967648783407192430040683310368818299429259403507815067612556139112597861374698359118737049) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (98058242967648783407192430040683310368818299429259403507815067612556139112597861374698359118737049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (98058242967648783407192430040683310368818299429259403507815067612556139112597861374698359118737049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G025082P06AtanP4 * (q11EdgeS003G025082P06AtanDown ^ 2)) = q11EdgeS003G025082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P06AtanDown ^ 2) 4 q11EdgeS003G025082P06AtanP4 q11EdgeS003G025082P06AtanP5 q11EdgeS003G025082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2b15aa86bf6091d8 : q11EdgeS003G025082P06AtanP6 = N3.frac (3888489482458803785659342565330320481441302789795145009027224945781362907724241424212653834702952683645576003391533841) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G025082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P06AtanP6_exact : (q11EdgeS003G025082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G025082P06AtanP6 := by
  have hBridge1 : q11EdgeS003G025082P06AtanP6 = N3.frac (3888489482458803785659342565330320481441302789795145009027224945781362907724241424212653834702952683645576003391533841) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2b15aa86bf6091d8
  have hBridge2 : q11EdgeS003G025082P06AtanP5 = N3.frac (98058242967648783407192430040683310368818299429259403507815067612556139112597861374698359118737049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_bf2dbaae6b7137a3
  have hBridge3 : q11EdgeS003G025082P06AtanDown = N3.frac (6297213397) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6297213397 : Int) * (6297213397 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (39654896567356279609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G025082P06AtanDown * q11EdgeS003G025082P06AtanDown) = N3.frac (39654896567356279609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P06AtanDown ^ 2) = (q11EdgeS003G025082P06AtanDown * q11EdgeS003G025082P06AtanDown) := pow_two q11EdgeS003G025082P06AtanDown
  have hBridge10 : (q11EdgeS003G025082P06AtanDown ^ 2) = N3.frac (39654896567356279609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (98058242967648783407192430040683310368818299429259403507815067612556139112597861374698359118737049 : Int) * (39654896567356279609 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (3888489482458803785659342565330320481441302789795145009027224945781362907724241424212653834702952683645576003391533841 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082P06AtanP5 * (q11EdgeS003G025082P06AtanDown ^ 2)) = N3.frac (3888489482458803785659342565330320481441302789795145009027224945781362907724241424212653834702952683645576003391533841) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3888489482458803785659342565330320481441302789795145009027224945781362907724241424212653834702952683645576003391533841 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (3888489482458803785659342565330320481441302789795145009027224945781362907724241424212653834702952683645576003391533841 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G025082P06AtanP5 * (q11EdgeS003G025082P06AtanDown ^ 2)) = q11EdgeS003G025082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P06AtanDown ^ 2) 5 q11EdgeS003G025082P06AtanP5 q11EdgeS003G025082P06AtanP6 q11EdgeS003G025082P06AtanP5_exact hBridge19
def q11EdgeS003G025082P06AtanSeries : QI := ⟨((216179236977418853304316344689713976421658574871138892328842977331112225538038848618971233355340929546571968809093006920094938658897147605086472049727108403 : Rat) / (45045 * 2 ^ 507)), ((216179236994584278530022553208184082442742098268338173522723617929250764762741277252571177404618088449809007881064647476552551644387628672909627998373677773 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS003G025082P06AtanShifted : QI := ⟨((461559750402967340615444640356507708811251341802881318853483267977776214239181084050853433121541251807045723980436668843364822298477163835440292862789501197369021150564547 : Rat) / (4295825958251953125 * 2 ^ 507)), ((461559750404604363135839287743176545778526772544187688384127674552495172302871726666231610082028006379567369126523328357098324286052801898667695066049024369528437252255549 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS003G025082P06AtanPositive : QI := ⟨((2365756287005124266011251609213048851795866881500236940264283253996408288901315486786967358143055898831208610609542723206650359241746526153957277099309245179236811738484931 : Rat) / (4295825958251953125 * 2 ^ 507)), ((2365756287006761288540645883060452656447147691263369433074444179184653238996394975818110326781951379314662683814029062454201103092513444942197508362695074963340025662762813 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS003G025082P06AtanValue : QI := ⟨((1445158061501 : Rat) / 1099511627776), ((1445158061503 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_14081a1ea61d6214 : q11EdgeS003G025082P06AtanSeries.lo = N3.frac (216179236977418853304316344689713976421658574871138892328842977331112225538038848618971233355340929546571968809093006920094938658897147605086472049727108403) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G025082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a71214dd96544a18 : q11EdgeS003G025082P06AtanSeries.hi = N3.frac (216179236994584278530022553208184082442742098268338173522723617929250764762741277252571177404618088449809007881064647476552551644387628672909627998373677773) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G025082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P06AtanSeries_exact : atser q11EdgeS003G025082P06AtanRatio = q11EdgeS003G025082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G025082P06AtanRatio q11EdgeS003G025082P06AtanDown q11EdgeS003G025082P06AtanUp q11EdgeS003G025082P06AtanH0 q11EdgeS003G025082P06AtanP6 q11EdgeS003G025082P06AtanSeries
    q11EdgeS003G025082P06AtanDown_exact q11EdgeS003G025082P06AtanUp_exact q11EdgeS003G025082P06AtanH0_exact q11EdgeS003G025082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G025082P06AtanDown = N3.frac (6297213397) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G025082P06AtanUp = N3.frac (12594426795) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G025082P06AtanH0 = N3.frac (8737406771036323612614676969633444440648217816457259570586127548575995261281140111299388398337879225938425273746645461437) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_62e8ffd8b264cebf
  have hBridge7 : q11EdgeS003G025082P06AtanP6 = N3.frac (3888489482458803785659342565330320481441302789795145009027224945781362907724241424212653834702952683645576003391533841) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2b15aa86bf6091d8
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (6297213397 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6297213397 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G025082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (6297213397 : Int) * (8737406771036323612614676969633444440648217816457259570586127548575995261281140111299388398337879225938425273746645461437 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (55021314973608448626984582012003088510905128597968742045801429541243525631948110892308579699919665594147441530920768183570323271489 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G025082P06AtanDown * q11EdgeS003G025082P06AtanH0) = N3.frac (55021314973608448626984582012003088510905128597968742045801429541243525631948110892308579699919665594147441530920768183570323271489) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (6297213397 : Int) * (3888489482458803785659342565330320481441302789795145009027224945781362907724241424212653834702952683645576003391533841 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (24486648063033175699648328480610441866035661797031462036403926866306997135439967878214283904814857154910024008338884339924067877 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G025082P06AtanDown * q11EdgeS003G025082P06AtanP6) = N3.frac (24486648063033175699648328480610441866035661797031462036403926866306997135439967878214283904814857154910024008338884339924067877) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (24486648063033175699648328480610441866035661797031462036403926866306997135439967878214283904814857154910024008338884339924067877 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (24486648063033175699648328480610441866035661797031462036403926866306997135439967878214283904814857154910024008338884339924067877 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G025082P06AtanDown * q11EdgeS003G025082P06AtanP6) / (13 : Rat)) = N3.frac (24486648063033175699648328480610441866035661797031462036403926866306997135439967878214283904814857154910024008338884339924067877) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((55021314973608448626984582012003088510905128597968742045801429541243525631948110892308579699919665594147441530920768183570323271489 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (24486648063033175699648328480610441866035661797031462036403926866306997135439967878214283904814857154910024008338884339924067877 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (216179236977418853304316344689713976421658574871138892328842977331112225538038848618971233355340929546571968809093006920094938658897147605086472049727108403 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G025082P06AtanDown * q11EdgeS003G025082P06AtanH0) - ((q11EdgeS003G025082P06AtanDown * q11EdgeS003G025082P06AtanP6) / (13 : Rat))) = N3.frac (216179236977418853304316344689713976421658574871138892328842977331112225538038848618971233355340929546571968809093006920094938658897147605086472049727108403) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((55021314973608448626984582012003088510905128597968742045801429541243525631948110892308579699919665594147441530920768183570323271489 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (24486648063033175699648328480610441866035661797031462036403926866306997135439967878214283904814857154910024008338884339924067877 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (216179236977418853304316514382185053241566173434055262959205108958248478966070760898184416862831078145549364834080467287055022185363525393554947723517496013 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G025082P06AtanDown * q11EdgeS003G025082P06AtanH0) + ((q11EdgeS003G025082P06AtanDown * q11EdgeS003G025082P06AtanP6) / (13 : Rat))) = N3.frac (216179236977418853304316514382185053241566173434055262959205108958248478966070760898184416862831078145549364834080467287055022185363525393554947723517496013) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((12594426795 : Int) * 549755813888 - (6297213397 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS003G025082P06AtanUp - q11EdgeS003G025082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((216179236977418853304316514382185053241566173434055262959205108958248478966070760898184416862831078145549364834080467287055022185363525393554947723517496013 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (216179236994584278530022553208184082442742098268338173522723617929250764762741277252571177404618088449809007881064647476552551644387628672909627998373677773 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G025082P06AtanDown * q11EdgeS003G025082P06AtanH0) + ((q11EdgeS003G025082P06AtanDown * q11EdgeS003G025082P06AtanP6) / (13 : Rat))) + (q11EdgeS003G025082P06AtanUp - q11EdgeS003G025082P06AtanDown)) = N3.frac (216179236994584278530022553208184082442742098268338173522723617929250764762741277252571177404618088449809007881064647476552551644387628672909627998373677773) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G025082P06AtanSeries.lo = N3.frac (216179236977418853304316344689713976421658574871138892328842977331112225538038848618971233355340929546571968809093006920094938658897147605086472049727108403) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_14081a1ea61d6214
  have hBridge52 : q11EdgeS003G025082P06AtanSeries.hi = N3.frac (216179236994584278530022553208184082442742098268338173522723617929250764762741277252571177404618088449809007881064647476552551644387628672909627998373677773) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a71214dd96544a18
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (216179236977418853304316344689713976421658574871138892328842977331112225538038848618971233355340929546571968809093006920094938658897147605086472049727108403 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (216179236977418853304316344689713976421658574871138892328842977331112225538038848618971233355340929546571968809093006920094938658897147605086472049727108403 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G025082P06AtanDown * q11EdgeS003G025082P06AtanH0) - ((q11EdgeS003G025082P06AtanDown * q11EdgeS003G025082P06AtanP6) / (13 : Rat))) = q11EdgeS003G025082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (216179236994584278530022553208184082442742098268338173522723617929250764762741277252571177404618088449809007881064647476552551644387628672909627998373677773 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (216179236994584278530022553208184082442742098268338173522723617929250764762741277252571177404618088449809007881064647476552551644387628672909627998373677773 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G025082P06AtanDown * q11EdgeS003G025082P06AtanH0) + ((q11EdgeS003G025082P06AtanDown * q11EdgeS003G025082P06AtanP6) / (13 : Rat))) + (q11EdgeS003G025082P06AtanUp - q11EdgeS003G025082P06AtanDown)) = q11EdgeS003G025082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_5f196ac7eea83c73 : q11EdgeS003G025082P06AtanShifted.lo = N3.frac (461559750402967340615444640356507708811251341802881318853483267977776214239181084050853433121541251807045723980436668843364822298477163835440292862789501197369021150564547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G025082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_068554a975faa449 : q11EdgeS003G025082P06AtanShifted.hi = N3.frac (461559750404604363135839287743176545778526772544187688384127674552495172302871726666231610082028006379567369126523328357098324286052801898667695066049024369528437252255549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G025082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P06AtanShifted_exact : atanS q11EdgeS003G025082P06AtanReduced = q11EdgeS003G025082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G025082P06AtanReduced q11EdgeS003G025082P06AtanRatio q11EdgeS003G025082P06AtanIndex q11EdgeS003G025082P06AtanSeries q11EdgeS003G025082P06AtanShifted
    q11EdgeS003G025082P06AtanIndex_exact q11EdgeS003G025082P06AtanRatio_exact q11EdgeS003G025082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G025082P06AtanSeries.lo = N3.frac (216179236977418853304316344689713976421658574871138892328842977331112225538038848618971233355340929546571968809093006920094938658897147605086472049727108403) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_14081a1ea61d6214
  have hBridge9 : q11EdgeS003G025082P06AtanSeries.hi = N3.frac (216179236994584278530022553208184082442742098268338173522723617929250764762741277252571177404618088449809007881064647476552551644387628672909627998373677773) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a71214dd96544a18
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (216179236977418853304316344689713976421658574871138892328842977331112225538038848618971233355340929546571968809093006920094938658897147605086472049727108403 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (461559750402967340615444640356507708811251341802881318853483267977776214239181084050853433121541251807045723980436668843364822298477163835440292862789501197369021150564547 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G025082P06AtanSeries.lo) = N3.frac (461559750402967340615444640356507708811251341802881318853483267977776214239181084050853433121541251807045723980436668843364822298477163835440292862789501197369021150564547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (216179236994584278530022553208184082442742098268338173522723617929250764762741277252571177404618088449809007881064647476552551644387628672909627998373677773 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (461559750404604363135839287743176545778526772544187688384127674552495172302871726666231610082028006379567369126523328357098324286052801898667695066049024369528437252255549 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G025082P06AtanSeries.hi) = N3.frac (461559750404604363135839287743176545778526772544187688384127674552495172302871726666231610082028006379567369126523328357098324286052801898667695066049024369528437252255549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G025082P06AtanShifted.lo = N3.frac (461559750402967340615444640356507708811251341802881318853483267977776214239181084050853433121541251807045723980436668843364822298477163835440292862789501197369021150564547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5f196ac7eea83c73
  have hBridge21 : q11EdgeS003G025082P06AtanShifted.hi = N3.frac (461559750404604363135839287743176545778526772544187688384127674552495172302871726666231610082028006379567369126523328357098324286052801898667695066049024369528437252255549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_068554a975faa449
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (461559750402967340615444640356507708811251341802881318853483267977776214239181084050853433121541251807045723980436668843364822298477163835440292862789501197369021150564547 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (461559750402967340615444640356507708811251341802881318853483267977776214239181084050853433121541251807045723980436668843364822298477163835440292862789501197369021150564547 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G025082P06AtanSeries.lo) = q11EdgeS003G025082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (461559750404604363135839287743176545778526772544187688384127674552495172302871726666231610082028006379567369126523328357098324286052801898667695066049024369528437252255549 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (461559750404604363135839287743176545778526772544187688384127674552495172302871726666231610082028006379567369126523328357098324286052801898667695066049024369528437252255549 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G025082P06AtanSeries.hi) = q11EdgeS003G025082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G025082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_1b6b47e61b2924bd : q11EdgeS003G025082P06AtanPositive.lo = N3.frac (2365756287005124266011251609213048851795866881500236940264283253996408288901315486786967358143055898831208610609542723206650359241746526153957277099309245179236811738484931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G025082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_710a02c94c10a941 : q11EdgeS003G025082P06AtanPositive.hi = N3.frac (2365756287006761288540645883060452656447147691263369433074444179184653238996394975818110326781951379314662683814029062454201103092513444942197508362695074963340025662762813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G025082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P06AtanPositive_exact : atanP q11EdgeS003G025082P06AtanMagnitude = q11EdgeS003G025082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G025082P06AtanMagnitude q11EdgeS003G025082P06AtanReduced q11EdgeS003G025082P06AtanShifted q11EdgeS003G025082P06AtanPositive
    q11EdgeS003G025082P06AtanReduced_exact q11EdgeS003G025082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G025082P06AtanMagnitude = N3.frac (6888875995119216650961) (1806300669650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1806300669650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1806300669649999999999 rfl
  have hInt7 : (1 : Int) * 1806300669650000000000 < (6888875995119216650961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5082575325469216650960 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G025082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G025082P06AtanShifted.lo = N3.frac (461559750402967340615444640356507708811251341802881318853483267977776214239181084050853433121541251807045723980436668843364822298477163835440292862789501197369021150564547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5f196ac7eea83c73
  have hBridge24 : q11EdgeS003G025082P06AtanShifted.hi = N3.frac (461559750404604363135839287743176545778526772544187688384127674552495172302871726666231610082028006379567369126523328357098324286052801898667695066049024369528437252255549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_068554a975faa449
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (461559750404604363135839287743176545778526772544187688384127674552495172302871726666231610082028006379567369126523328357098324286052801898667695066049024369528437252255549 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2365756287005124266011251609213048851795866881500236940264283253996408288901315486786967358143055898831208610609542723206650359241746526153957277099309245179236811738484931 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G025082P06AtanShifted.hi) = N3.frac (2365756287005124266011251609213048851795866881500236940264283253996408288901315486786967358143055898831208610609542723206650359241746526153957277099309245179236811738484931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (461559750402967340615444640356507708811251341802881318853483267977776214239181084050853433121541251807045723980436668843364822298477163835440292862789501197369021150564547 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2365756287006761288540645883060452656447147691263369433074444179184653238996394975818110326781951379314662683814029062454201103092513444942197508362695074963340025662762813 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G025082P06AtanShifted.lo) = N3.frac (2365756287006761288540645883060452656447147691263369433074444179184653238996394975818110326781951379314662683814029062454201103092513444942197508362695074963340025662762813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G025082P06AtanPositive.lo = N3.frac (2365756287005124266011251609213048851795866881500236940264283253996408288901315486786967358143055898831208610609542723206650359241746526153957277099309245179236811738484931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1b6b47e61b2924bd
  have hBridge46 : q11EdgeS003G025082P06AtanPositive.hi = N3.frac (2365756287006761288540645883060452656447147691263369433074444179184653238996394975818110326781951379314662683814029062454201103092513444942197508362695074963340025662762813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_710a02c94c10a941
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (2365756287005124266011251609213048851795866881500236940264283253996408288901315486786967358143055898831208610609542723206650359241746526153957277099309245179236811738484931 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2365756287005124266011251609213048851795866881500236940264283253996408288901315486786967358143055898831208610609542723206650359241746526153957277099309245179236811738484931 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G025082P06AtanShifted.hi) = q11EdgeS003G025082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2365756287006761288540645883060452656447147691263369433074444179184653238996394975818110326781951379314662683814029062454201103092513444942197508362695074963340025662762813 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2365756287006761288540645883060452656447147691263369433074444179184653238996394975818110326781951379314662683814029062454201103092513444942197508362695074963340025662762813 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G025082P06AtanShifted.lo) = q11EdgeS003G025082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G025082P06AtanValue_exact : atanI q11EdgeS003G025082P06AtanArgument = q11EdgeS003G025082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G025082P06AtanArgument q11EdgeS003G025082P06AtanMagnitude q11EdgeS003G025082P06AtanPositive q11EdgeS003G025082P06AtanValue
    q11EdgeS003G025082P06AtanMagnitude_exact q11EdgeS003G025082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G025082P06AtanArgument = N3.frac (6888875995119216650961) (1806300669650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1806300669650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1806300669649999999999 rfl
  have hInt7 : (0 : Int) * 1806300669650000000000 ≤ (6888875995119216650961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6888875995119216650961 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G025082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G025082P06AtanPositive.lo = N3.frac (2365756287005124266011251609213048851795866881500236940264283253996408288901315486786967358143055898831208610609542723206650359241746526153957277099309245179236811738484931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1b6b47e61b2924bd
  have hBridge10 : q11EdgeS003G025082P06AtanPositive.hi = N3.frac (2365756287006761288540645883060452656447147691263369433074444179184653238996394975818110326781951379314662683814029062454201103092513444942197508362695074963340025662762813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_710a02c94c10a941
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1445158061501 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (2365756287005124266011251609213048851795866881500236940264283253996408288901315486786967358143055898831208610609542723206650359241746526153957277099309245179236811738484931 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 539739786569873489136403876293211741053050607692070043677289320134158743588676839245283114348770116730323526950769340785280558439339557518152981087171751962030907857043456 rfl
  have hInt13 : (2365756287005124266011251609213048851795866881500236940264283253996408288901315486786967358143055898831208610609542723206650359241746526153957277099309245179236811738484931 : Int) * 1099511627776 < ((1445158061501 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1260185505577120047664671928072012914850253115013128362600479963018799592093068342941202497331165830033124845687486804217285253585921764870606583430204248037969092142956543 rfl
  have hBridge14 : (rdn q11EdgeS003G025082P06AtanPositive.lo) = N3.frac (1445158061501) 1099511627776 := root129_rdn_cert (1445158061501 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1445158061503 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2365756287006761288540645883060452656447147691263369433074444179184653238996394975818110326781951379314662683814029062454201103092513444942197508362695074963340025662762813 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 539739800423162797587791555633270271082947047443527043636884336633935360649274262987686395761061633969114526342386588299072049244092358065432111621583142237953751030693887 rfl
  have hInt17 : (2365756287006761288540645883060452656447147691263369433074444179184653238996394975818110326781951379314662683814029062454201103092513444942197508362695074963340025662762813 : Int) * 1099511627776 ≤ (1445158061503 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1260185491723830739213284248731954384820356675261671362640884946519022975032470919198799215918874312794333846295869556703493762781168964323327452895792857762046248969306112 rfl
  have hBridge18 : (rup q11EdgeS003G025082P06AtanPositive.hi) = N3.frac (1445158061503) 1099511627776 := root129_rup_cert (1445158061503 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G025082P06AtanValue.lo = N3.frac (1445158061501) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G025082P06AtanValue.hi = N3.frac (1445158061503) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1445158061501 : Int) * 1099511627776 = (1445158061501 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G025082P06AtanPositive.lo) = q11EdgeS003G025082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1445158061503 : Int) * 1099511627776 = (1445158061503 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G025082P06AtanPositive.hi) = q11EdgeS003G025082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G025082P06 : EV := ⟨⟨((-241101811925 : Rat) / 549755813888), ((-241101811923 : Rat) / 549755813888)⟩, ⟨((723772247871 : Rat) / 2199023255552), ((723772247873 : Rat) / 2199023255552)⟩, ⟨((1445158061501 : Rat) / 1099511627776), ((1445158061503 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G025082P06AtU_exact : edge q11EdgeS003G025082P06U q11EdgeS003G025082Y = q11EdgeS003G025082P06 := by
  refine q11Edge082_exact q11EdgeS003G025082P06U q11EdgeS003G025082Y q11EdgeS003G025082P06LogArgument q11EdgeS003G025082P06AtanArgument q11EdgeS003G025082P06LogValue q11EdgeS003G025082P06AtanValue q11EdgeS003G025082P06
    q11EdgeS003G025082P06LogArgument_exact q11EdgeS003G025082P06AtanArgument_exact q11EdgeS003G025082P06LogValue_exact q11EdgeS003G025082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G025082P06U = N3.frac (6888875995119216650961) (5124434015719686445000) := rfl
  have hBridge5 : q11EdgeS003G025082Y = N3.frac (361260133930000000) (1024886803143937289) := rfl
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
  have hInt17 : 0 < (5124434015719686445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5124434015719686444999 rfl
  have hInt18 : (0 : Int) * 5124434015719686445000 ≤ (6888875995119216650961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6888875995119216650961 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G025082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1024886803143937289 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1024886803143937288 rfl
  have hInt22 : (0 : Int) * 1024886803143937289 ≤ (361260133930000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 361260133930000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G025082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G025082P06LogValue.lo = N3.frac (723772247871) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G025082P06LogValue.hi = N3.frac (723772247873) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (723772247871 : Int) * (2199023255552 : Int) = (723772247871 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P06LogValue.lo) = N3.frac (723772247871) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (723772247873 : Int) * (2199023255552 : Int) = (723772247873 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P06LogValue.hi) = N3.frac (723772247873) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G025082P06AtanValue.lo = N3.frac (1445158061501) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G025082P06AtanValue.hi = N3.frac (1445158061503) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((723772247871 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1475251007681 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1475251007681) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11268749572109313630540545392640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6888875995119216650961 : Int) * (-1475251007681 : Int) * (11268749572109313630540545392640000 : Int) = (-10162821253589076002057569307031441 : Int) * 5124434015719686445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G025082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P06LogValue.lo) - (1 : Rat))) = N3.frac (-10162821253589076002057569307031441) (11268749572109313630540545392640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1024886803143937289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8803710603210401273859801088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (361260133930000000 : Int) * (1445158061501 : Int) * (8803710603210401273859801088 : Int) = (4078734334748987787726015625 : Int) * 1024886803143937289 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G025082Y * q11EdgeS003G025082P06AtanValue.lo) = N3.frac (4078734334748987787726015625) (8803710603210401273859801088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11268749572109313630540545392640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8803710603210401273859801088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11268749572109313630540545392640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-10162821253589076002057569307031441 : Int) * 8803710603210401273859801088 + (4078734334748987787726015625 : Int) * 11268749572109313630540545392640000) * (11268749572109313630540545392640000 : Int) = (-4942041305110371633768269307031441 : Int) * 11268749572109313630540545392640000 * 8803710603210401273859801088 := rfl
  have hBridge57 : ((q11EdgeS003G025082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G025082Y * q11EdgeS003G025082P06AtanValue.lo)) = N3.frac (-4942041305110371633768269307031441) (11268749572109313630540545392640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((723772247873 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1475251007679 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1475251007679) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11268749572109313630540545392640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (6888875995119216650961 : Int) * (-1475251007679 : Int) * (11268749572109313630540545392640000 : Int) = (-10162821253575298250067330873729519 : Int) * 5124434015719686445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G025082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P06LogValue.hi) - (1 : Rat))) = N3.frac (-10162821253575298250067330873729519) (11268749572109313630540545392640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1024886803143937289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8803710603210401273859801088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (361260133930000000 : Int) * (1445158061503 : Int) * (8803710603210401273859801088 : Int) = (4078734334754632477318671875 : Int) * 1024886803143937289 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G025082Y * q11EdgeS003G025082P06AtanValue.hi) = N3.frac (4078734334754632477318671875) (8803710603210401273859801088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11268749572109313630540545392640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8803710603210401273859801088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11268749572109313630540545392640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-10162821253575298250067330873729519 : Int) * 8803710603210401273859801088 + (4078734334754632477318671875 : Int) * 11268749572109313630540545392640000) * (11268749572109313630540545392640000 : Int) = (-4942041305089368679099430873729519 : Int) * 11268749572109313630540545392640000 * 8803710603210401273859801088 := rfl
  have hBridge77 : ((q11EdgeS003G025082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G025082Y * q11EdgeS003G025082P06AtanValue.hi)) = N3.frac (-4942041305089368679099430873729519) (11268749572109313630540545392640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11268749572109313630540545392640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-482203623850 : Int) * 11268749572109313630540545392640000 ≤ (-4942041305110371633768269307031441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11115738598004708133949902143094784 rfl
  have hInt80 : (-4942041305110371633768269307031441 : Int) * 1099511627776 < ((-482203623850 : Int)+1) * 11268749572109313630540545392640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 153010974104605496590643249545215 rfl
  have hBridge81 : (rdn ((q11EdgeS003G025082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G025082Y * q11EdgeS003G025082P06AtanValue.lo))) = N3.frac (-482203623850) 1099511627776 := root129_rdn_cert (-482203623850 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11268749572109313630540545392640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-482203623846 : Int)-1) * 11268749572109313630540545392640000 < (-4942041305089368679099430873729519 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 402482757716852065274130654560255 rfl
  have hInt84 : (-4942041305089368679099430873729519 : Int) * 1099511627776 ≤ (-482203623846 : Int) * 11268749572109313630540545392640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10866266814392461565266414738079744 rfl
  have hBridge85 : (rup ((q11EdgeS003G025082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G025082Y * q11EdgeS003G025082P06AtanValue.hi))) = N3.frac (-482203623846) 1099511627776 := root129_rup_cert (-482203623846 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G025082P06.g.lo = N3.frac (-241101811925) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-482203623850 : Int) * 549755813888 = (-241101811925 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G025082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G025082Y * q11EdgeS003G025082P06AtanValue.lo))) = q11EdgeS003G025082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G025082P06.g.hi = N3.frac (-241101811923) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-482203623846 : Int) * 549755813888 = (-241101811923 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G025082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G025082Y * q11EdgeS003G025082P06AtanValue.hi))) = q11EdgeS003G025082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G025082P06.l.lo = N3.frac (723772247871) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (723772247871 : Int) * 2199023255552 = (723772247871 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P06LogValue.lo) = q11EdgeS003G025082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G025082P06.l.hi = N3.frac (723772247873) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (723772247873 : Int) * 2199023255552 = (723772247873 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P06LogValue.hi) = q11EdgeS003G025082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G025082P06.a.lo = N3.frac (1445158061501) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1445158061501 : Int) * 1099511627776 = (1445158061501 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G025082P06AtanValue.lo = q11EdgeS003G025082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G025082P06.a.hi = N3.frac (1445158061503) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1445158061503 : Int) * 1099511627776 = (1445158061503 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G025082P06AtanValue.hi = q11EdgeS003G025082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G025082P06_exact : edge (q11EdgeS003G025082X - pinnedEdge 6) q11EdgeS003G025082Y = q11EdgeS003G025082P06 := by
  rw [q11EdgeS003G025082P06U_exact]
  exact q11EdgeS003G025082P06AtU_exact

end Li2Lean.P0.Q11Data
end
