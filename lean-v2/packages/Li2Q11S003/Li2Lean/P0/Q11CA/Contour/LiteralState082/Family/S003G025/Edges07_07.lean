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
def q11EdgeS003G025082P07U : Rat := ((781040217894281980667 : Rat) / 640554251964960805625)
def q11EdgeS003G025082P07LogArgument : Rat := ((661003854924254324764716292923692561764889 : Rat) / 410309749710390494114106280142449031640625)
def q11EdgeS003G025082P07AtanArgument : Rat := ((781040217894281980667 : Rat) / 225787583706250000000)
theorem q11EdgeS003G025082P07U_exact : q11EdgeS003G025082X - pinnedEdge 7 = q11EdgeS003G025082P07U := by
  have hBridge1 : q11EdgeS003G025082X = N3.frac (12013310010838903095961) (5124434015719686445000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (640554251964960805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12013310010838903095961 : Int) * 32 - (36 : Int) * 5124434015719686445000) * (640554251964960805625 : Int) = (781040217894281980667 : Int) * 5124434015719686445000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G025082X - pinnedEdge 7) = N3.frac (781040217894281980667) (640554251964960805625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G025082P07U = N3.frac (781040217894281980667) (640554251964960805625) := rfl
  have hInt9 : (640554251964960805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (640554251964960805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (781040217894281980667 : Int) * 640554251964960805625 = (781040217894281980667 : Int) * 640554251964960805625 := rfl
  have hBridge12 : (q11EdgeS003G025082X - pinnedEdge 7) = q11EdgeS003G025082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G025082P07LogArgument_exact : q11EdgeS003G025082P07U ^ 2 + q11EdgeS003G025082Y ^ 2 = q11EdgeS003G025082P07LogArgument := by
  have hBridge1 : q11EdgeS003G025082P07U = N3.frac (781040217894281980667) (640554251964960805625) := rfl
  have hInt2 : (640554251964960805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (640554251964960805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (410309749710390494114106280142449031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (781040217894281980667 : Int) * (781040217894281980667 : Int) * (410309749710390494114106280142449031640625 : Int) = (610023821968347474278427230423692561764889 : Int) * 640554251964960805625 * 640554251964960805625 := rfl
  have hBridge6 : (q11EdgeS003G025082P07U * q11EdgeS003G025082P07U) = N3.frac (610023821968347474278427230423692561764889) (410309749710390494114106280142449031640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P07U ^ 2) = (q11EdgeS003G025082P07U * q11EdgeS003G025082P07U) := pow_two q11EdgeS003G025082P07U
  have hBridge8 : (q11EdgeS003G025082P07U ^ 2) = N3.frac (610023821968347474278427230423692561764889) (410309749710390494114106280142449031640625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082Y = N3.frac (361260133930000000) (1024886803143937289) := rfl
  have hInt10 : (1024886803143937289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1024886803143937289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1050392959258599664932112077164669521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (361260133930000000 : Int) * (361260133930000000 : Int) * (1050392959258599664932112077164669521 : Int) = (130508884367121537244900000000000000 : Int) * 1024886803143937289 * 1024886803143937289 := rfl
  have hBridge14 : (q11EdgeS003G025082Y * q11EdgeS003G025082Y) = N3.frac (130508884367121537244900000000000000) (1050392959258599664932112077164669521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G025082Y ^ 2) = (q11EdgeS003G025082Y * q11EdgeS003G025082Y) := pow_two q11EdgeS003G025082Y
  have hBridge16 : (q11EdgeS003G025082Y ^ 2) = N3.frac (130508884367121537244900000000000000) (1050392959258599664932112077164669521) := hBridge15.trans hBridge14
  have hInt17 : (410309749710390494114106280142449031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1050392959258599664932112077164669521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (410309749710390494114106280142449031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((610023821968347474278427230423692561764889 : Int) * 1050392959258599664932112077164669521 + (130508884367121537244900000000000000 : Int) * 410309749710390494114106280142449031640625) * (410309749710390494114106280142449031640625 : Int) = (661003854924254324764716292923692561764889 : Int) * 410309749710390494114106280142449031640625 * 1050392959258599664932112077164669521 := rfl
  have hBridge21 : ((q11EdgeS003G025082P07U ^ 2) + (q11EdgeS003G025082Y ^ 2)) = N3.frac (661003854924254324764716292923692561764889) (410309749710390494114106280142449031640625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G025082P07LogArgument = N3.frac (661003854924254324764716292923692561764889) (410309749710390494114106280142449031640625) := rfl
  have hInt23 : (410309749710390494114106280142449031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (410309749710390494114106280142449031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (661003854924254324764716292923692561764889 : Int) * 410309749710390494114106280142449031640625 = (661003854924254324764716292923692561764889 : Int) * 410309749710390494114106280142449031640625 := rfl
  have hBridge26 : ((q11EdgeS003G025082P07U ^ 2) + (q11EdgeS003G025082Y ^ 2)) = q11EdgeS003G025082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G025082P07AtanArgument_exact : q11EdgeS003G025082P07U / q11EdgeS003G025082Y = q11EdgeS003G025082P07AtanArgument := by
  have hBridge1 : q11EdgeS003G025082P07U = N3.frac (781040217894281980667) (640554251964960805625) := rfl
  have hBridge2 : q11EdgeS003G025082Y = N3.frac (361260133930000000) (1024886803143937289) := rfl
  have hInt3 : (640554251964960805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1024886803143937289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (225787583706250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (361260133930000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (781040217894281980667 : Int) * 1024886803143937289 * (225787583706250000000 : Int) = (781040217894281980667 : Int) * 640554251964960805625 * (361260133930000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G025082P07U / q11EdgeS003G025082Y) = N3.frac (781040217894281980667) (225787583706250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G025082P07AtanArgument = N3.frac (781040217894281980667) (225787583706250000000) := rfl
  have hInt10 : (225787583706250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (225787583706250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (781040217894281980667 : Int) * 225787583706250000000 = (781040217894281980667 : Int) * 225787583706250000000 := rfl
  have hBridge13 : (q11EdgeS003G025082P07U / q11EdgeS003G025082Y) = q11EdgeS003G025082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G025082P07LogK : Int := 1
def q11EdgeS003G025082P07LogDown : Rat := ((442824856713 : Rat) / 549755813888)
def q11EdgeS003G025082P07LogUp : Rat := ((885649713427 : Rat) / 1099511627776)
def q11EdgeS003G025082P07LogY : Rat := ((-106930957175 : Rat) / 992580670601)
theorem q11EdgeS003G025082P07LogK_exact : logRed q11EdgeS003G025082P07LogArgument = q11EdgeS003G025082P07LogK := by
  have hBridge1 : q11EdgeS003G025082P07LogArgument = N3.frac (661003854924254324764716292923692561764889) (410309749710390494114106280142449031640625) := rfl
  have hInt2 : (410309749710390494114106280142449031640625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-11525099029975505366421014241079760284116 : Int) * 661003854924254324764716292923692561764889 + (18566789827867146765423712552877489842885 : Int) * 410309749710390494114106280142449031640625 = 1 := rfl
  have hBridge4 : q11EdgeS003G025082P07LogArgument.num = (661003854924254324764716292923692561764889 : Int) ∧ q11EdgeS003G025082P07LogArgument.den = (410309749710390494114106280142449031640625 : Nat) := N3.canonical hInt2 (-11525099029975505366421014241079760284116) (18566789827867146765423712552877489842885) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 661003854924254324764716292923692561764889 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (661003854924254324764716292923692561764889 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 661003854924254324764716292923692561764889 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 410309749710390494114106280142449031640625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (410309749710390494114106280142449031640625 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 410309749710390494114106280142449031640625 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (410309749710390494114106280142449031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (410309749710390494114106280142449031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (661003854924254324764716292923692561764889 : Int) * 1 * (410309749710390494114106280142449031640625 : Int) = (661003854924254324764716292923692561764889 : Int) * 410309749710390494114106280142449031640625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS003G025082P07LogArgument / pow2z (0 : Int)) = N3.frac (661003854924254324764716292923692561764889) (410309749710390494114106280142449031640625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (410309749710390494114106280142449031640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 410309749710390494114106280142449031640624 rfl
  have hInt41 : (4 : Int) * 410309749710390494114106280142449031640625 < (661003854924254324764716292923692561764889 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 341772565931200997837723758201281558732166 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G025082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (138 : Int) - 138 = 0 := rfl
  have he : (Nat.log2 q11EdgeS003G025082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G025082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 661003854924254324764716292923692561764889 : Int) - (Nat.log2 410309749710390494114106280142449031640625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G025082P07LogArgument (0) he hBridge42
theorem q11EdgeS003G025082P07LogDown_exact : rdn (q11EdgeS003G025082P07LogArgument / pow2z q11EdgeS003G025082P07LogK) = q11EdgeS003G025082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G025082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G025082P07LogK]
  have hBridge8 : pow2z q11EdgeS003G025082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082P07LogArgument = N3.frac (661003854924254324764716292923692561764889) (410309749710390494114106280142449031640625) := rfl
  have hInt10 : (410309749710390494114106280142449031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (820619499420780988228212560284898063281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (661003854924254324764716292923692561764889 : Int) * 1 * (820619499420780988228212560284898063281250 : Int) = (661003854924254324764716292923692561764889 : Int) * 410309749710390494114106280142449031640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082P07LogArgument / pow2z q11EdgeS003G025082P07LogK) = N3.frac (661003854924254324764716292923692561764889) (820619499420780988228212560284898063281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (820619499420780988228212560284898063281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (885649713426 : Int) * 820619499420780988228212560284898063281250 ≤ (661003854924254324764716292923692561764889 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 175570591635425938823920082035048054894364 rfl
  have hInt18 : (661003854924254324764716292923692561764889 : Int) * 1099511627776 < ((885649713426 : Int)+1) * 820619499420780988228212560284898063281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 645048907785355049404292478249850008386885 rfl
  have hBridge19 : (rdn (q11EdgeS003G025082P07LogArgument / pow2z q11EdgeS003G025082P07LogK)) = N3.frac (885649713426) 1099511627776 := root129_rdn_cert (885649713426 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G025082P07LogDown = N3.frac (442824856713) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (885649713426 : Int) * 549755813888 = (442824856713 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G025082P07LogArgument / pow2z q11EdgeS003G025082P07LogK)) = q11EdgeS003G025082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G025082P07LogUp_exact : rup (q11EdgeS003G025082P07LogArgument / pow2z q11EdgeS003G025082P07LogK) = q11EdgeS003G025082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G025082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G025082P07LogK]
  have hBridge8 : pow2z q11EdgeS003G025082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082P07LogArgument = N3.frac (661003854924254324764716292923692561764889) (410309749710390494114106280142449031640625) := rfl
  have hInt10 : (410309749710390494114106280142449031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (820619499420780988228212560284898063281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (661003854924254324764716292923692561764889 : Int) * 1 * (820619499420780988228212560284898063281250 : Int) = (661003854924254324764716292923692561764889 : Int) * 410309749710390494114106280142449031640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082P07LogArgument / pow2z q11EdgeS003G025082P07LogK) = N3.frac (661003854924254324764716292923692561764889) (820619499420780988228212560284898063281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (820619499420780988228212560284898063281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((885649713427 : Int)-1) * 820619499420780988228212560284898063281250 < (661003854924254324764716292923692561764889 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175570591635425938823920082035048054894363 rfl
  have hInt18 : (661003854924254324764716292923692561764889 : Int) * 1099511627776 ≤ (885649713427 : Int) * 820619499420780988228212560284898063281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 645048907785355049404292478249850008386886 rfl
  have hBridge19 : (rup (q11EdgeS003G025082P07LogArgument / pow2z q11EdgeS003G025082P07LogK)) = N3.frac (885649713427) 1099511627776 := root129_rup_cert (885649713427 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G025082P07LogUp = N3.frac (885649713427) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (885649713427 : Int) * 1099511627776 = (885649713427 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G025082P07LogArgument / pow2z q11EdgeS003G025082P07LogK)) = q11EdgeS003G025082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G025082P07LogY_exact : logCoordinate q11EdgeS003G025082P07LogDown = q11EdgeS003G025082P07LogY := by
  have hBridge1 : q11EdgeS003G025082P07LogDown = N3.frac (442824856713) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((442824856713 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-106930957175 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G025082P07LogDown - (1 : Rat)) = N3.frac (-106930957175) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((442824856713 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (992580670601 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G025082P07LogDown + (1 : Rat)) = N3.frac (992580670601) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (992580670601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (992580670601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-106930957175 : Int) * 549755813888 * (992580670601 : Int) = (-106930957175 : Int) * 549755813888 * (992580670601 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G025082P07LogDown - (1 : Rat)) / (q11EdgeS003G025082P07LogDown + (1 : Rat))) = N3.frac (-106930957175) (992580670601) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G025082P07LogDown = ((q11EdgeS003G025082P07LogDown - (1 : Rat)) / (q11EdgeS003G025082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G025082P07LogDown = N3.frac (-106930957175) (992580670601) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G025082P07LogY = N3.frac (-106930957175) (992580670601) := rfl
  have hInt23 : (992580670601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (992580670601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-106930957175 : Int) * 992580670601 = (-106930957175 : Int) * 992580670601 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G025082P07LogDown = q11EdgeS003G025082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G025082P07LogH0 : Rat := ((92253308995838361159653861147767930454536674724858038348669009989477537147709559948601035974540152844999711601017212554724 : Rat) / 91895306378795347538183074776836961392196696277063171802786015583968080673398217846652312565810418300816034939365867694099)
def q11EdgeS003G025082P07LogH1 : Rat := ((31309727851631555375261987902662039871734687436791168233440341379804113750088367790398787850210433 : Rat) / 93274236533886360185834600688193385978233440706063452148893122060606115204713309334328500281035299)
def q11EdgeS003G025082P07LogH2 : Rat := ((95465843026426232897512686837298448602054130989969341915120149180512414624 : Rat) / 473369290762107261371793865598825090743427493249136793482192722077864682495)
def q11EdgeS003G025082P07LogH3 : Rat := ((96970138099875137251574003428008575256653809765199 : Rat) / 672661372033419749618361293588501284976383099783893)
def q11EdgeS003G025082P07LogH4 : Rat := ((10940288330579294678538836 : Rat) / 97536422377422355704418899)
def q11EdgeS003G025082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G025082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G025082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G025082P07LogP1 : Rat := ((11434229602361683980625 : Rat) / 985216387650730865701201)
def q11EdgeS003G025082P07LogP2 : Rat := ((130741606599524233759793954224340745375390625 : Rat) / 970651330495555194254489601137808492029412842401)
def q11EdgeS003G025082P07LogP3 : Rat := ((1494929548440605697480827483909985187149704681742032091164306640625 : Rat) / 956301597499206588629886597169343617663489885351791501984227721369423601)
def q11EdgeS003G025082P07LogP4 : Rat := ((17093367696224758674779066474029651549288129859205823051510534562148350097949371337890625 : Rat) / 942164005392791517028632330183771575537711522283469213625183051117233486916296053882106063444801)
def q11EdgeS003G025082P07LogP5 : Rat := ((195449490916226076555122449189449698525364024019979543338895207987810487964991757964201765888485813140869140625 : Rat) / 928235417967629773112960351281181428204007033101648200028141571555233138115133513602548611775862811119353888276422906001)
def q11EdgeS003G025082P07LogP6 : Rat := ((2234814354800833256556609719027629323625832542990948986614751820916050858870142092365596962488607356509568412493305265903472900390625 : Rat) / 914512745379534525128572407735366784423139668350839835131176039200063171984992983652544629862226671795750345908974585713277940928160438975807201)
theorem q11EdgeS003G025082P07LogH6_exact : hsum (q11EdgeS003G025082P07LogY ^ 2) 6 0 = q11EdgeS003G025082P07LogH6 := by
  have hBridge1 : q11EdgeS003G025082P07LogY = N3.frac (-106930957175) (992580670601) := rfl
  have hInt2 : (992580670601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (992580670601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (985216387650730865701201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-106930957175 : Int) * (-106930957175 : Int) * (985216387650730865701201 : Int) = (11434229602361683980625 : Int) * 992580670601 * 992580670601 := rfl
  have hBridge6 : (q11EdgeS003G025082P07LogY * q11EdgeS003G025082P07LogY) = N3.frac (11434229602361683980625) (985216387650730865701201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P07LogY ^ 2) = (q11EdgeS003G025082P07LogY * q11EdgeS003G025082P07LogY) := pow_two q11EdgeS003G025082P07LogY
  have hBridge8 : (q11EdgeS003G025082P07LogY ^ 2) = N3.frac (11434229602361683980625) (985216387650730865701201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G025082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G025082P07LogH5_exact : hsum (q11EdgeS003G025082P07LogY ^ 2) 5 1 = q11EdgeS003G025082P07LogH5 := by
  have hBridge1 : q11EdgeS003G025082P07LogY = N3.frac (-106930957175) (992580670601) := rfl
  have hInt2 : (992580670601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (992580670601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (985216387650730865701201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-106930957175 : Int) * (-106930957175 : Int) * (985216387650730865701201 : Int) = (11434229602361683980625 : Int) * 992580670601 * 992580670601 := rfl
  have hBridge6 : (q11EdgeS003G025082P07LogY * q11EdgeS003G025082P07LogY) = N3.frac (11434229602361683980625) (985216387650730865701201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P07LogY ^ 2) = (q11EdgeS003G025082P07LogY * q11EdgeS003G025082P07LogY) := pow_two q11EdgeS003G025082P07LogY
  have hBridge8 : (q11EdgeS003G025082P07LogY ^ 2) = N3.frac (11434229602361683980625) (985216387650730865701201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G025082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (985216387650730865701201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11434229602361683980625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 985216387650730865701201 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G025082P07LogY ^ 2) * q11EdgeS003G025082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G025082P07LogY ^ 2) * q11EdgeS003G025082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G025082P07LogY ^ 2) * q11EdgeS003G025082P07LogH6)) = q11EdgeS003G025082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G025082P07LogY ^ 2) 5 0 q11EdgeS003G025082P07LogH6 q11EdgeS003G025082P07LogH5 q11EdgeS003G025082P07LogH6_exact hBridge32
theorem q11EdgeS003G025082P07LogH4_exact : hsum (q11EdgeS003G025082P07LogY ^ 2) 4 2 = q11EdgeS003G025082P07LogH4 := by
  have hBridge1 : q11EdgeS003G025082P07LogY = N3.frac (-106930957175) (992580670601) := rfl
  have hInt2 : (992580670601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (992580670601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (985216387650730865701201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-106930957175 : Int) * (-106930957175 : Int) * (985216387650730865701201 : Int) = (11434229602361683980625 : Int) * 992580670601 * 992580670601 := rfl
  have hBridge6 : (q11EdgeS003G025082P07LogY * q11EdgeS003G025082P07LogY) = N3.frac (11434229602361683980625) (985216387650730865701201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P07LogY ^ 2) = (q11EdgeS003G025082P07LogY * q11EdgeS003G025082P07LogY) := pow_two q11EdgeS003G025082P07LogY
  have hBridge8 : (q11EdgeS003G025082P07LogY ^ 2) = N3.frac (11434229602361683980625) (985216387650730865701201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082P07LogH4 = N3.frac (10940288330579294678538836) (97536422377422355704418899) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G025082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (985216387650730865701201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10837380264158039522713211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11434229602361683980625 : Int) * (1 : Int) * (10837380264158039522713211 : Int) = (11434229602361683980625 : Int) * 985216387650730865701201 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G025082P07LogY ^ 2) * q11EdgeS003G025082P07LogH5) = N3.frac (11434229602361683980625) (10837380264158039522713211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10837380264158039522713211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (97536422377422355704418899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10837380264158039522713211 + (11434229602361683980625 : Int) * 9) * (97536422377422355704418899 : Int) = (10940288330579294678538836 : Int) * 9 * 10837380264158039522713211 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G025082P07LogY ^ 2) * q11EdgeS003G025082P07LogH5)) = N3.frac (10940288330579294678538836) (97536422377422355704418899) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (97536422377422355704418899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (97536422377422355704418899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10940288330579294678538836 : Int) * 97536422377422355704418899 = (10940288330579294678538836 : Int) * 97536422377422355704418899 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G025082P07LogY ^ 2) * q11EdgeS003G025082P07LogH5)) = q11EdgeS003G025082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G025082P07LogY ^ 2) 4 1 q11EdgeS003G025082P07LogH5 q11EdgeS003G025082P07LogH4 q11EdgeS003G025082P07LogH5_exact hBridge32
theorem q11EdgeS003G025082P07LogH3_exact : hsum (q11EdgeS003G025082P07LogY ^ 2) 3 3 = q11EdgeS003G025082P07LogH3 := by
  have hBridge1 : q11EdgeS003G025082P07LogY = N3.frac (-106930957175) (992580670601) := rfl
  have hInt2 : (992580670601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (992580670601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (985216387650730865701201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-106930957175 : Int) * (-106930957175 : Int) * (985216387650730865701201 : Int) = (11434229602361683980625 : Int) * 992580670601 * 992580670601 := rfl
  have hBridge6 : (q11EdgeS003G025082P07LogY * q11EdgeS003G025082P07LogY) = N3.frac (11434229602361683980625) (985216387650730865701201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P07LogY ^ 2) = (q11EdgeS003G025082P07LogY * q11EdgeS003G025082P07LogY) := pow_two q11EdgeS003G025082P07LogY
  have hBridge8 : (q11EdgeS003G025082P07LogY ^ 2) = N3.frac (11434229602361683980625) (985216387650730865701201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082P07LogH3 = N3.frac (96970138099875137251574003428008575256653809765199) (672661372033419749618361293588501284976383099783893) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G025082P07LogH4 = N3.frac (10940288330579294678538836) (97536422377422355704418899) := rfl
  have hInt19 : (985216387650730865701201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (97536422377422355704418899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (96094481719059964231194470512643040710911871397699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11434229602361683980625 : Int) * (10940288330579294678538836 : Int) * (96094481719059964231194470512643040710911871397699 : Int) = (125093768687881860054218987909362077963134052500 : Int) * 985216387650730865701201 * 97536422377422355704418899 := rfl
  have hBridge23 : ((q11EdgeS003G025082P07LogY ^ 2) * q11EdgeS003G025082P07LogH4) = N3.frac (125093768687881860054218987909362077963134052500) (96094481719059964231194470512643040710911871397699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (96094481719059964231194470512643040710911871397699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (672661372033419749618361293588501284976383099783893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 96094481719059964231194470512643040710911871397699 + (125093768687881860054218987909362077963134052500 : Int) * 7) * (672661372033419749618361293588501284976383099783893 : Int) = (96970138099875137251574003428008575256653809765199 : Int) * 7 * 96094481719059964231194470512643040710911871397699 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G025082P07LogY ^ 2) * q11EdgeS003G025082P07LogH4)) = N3.frac (96970138099875137251574003428008575256653809765199) (672661372033419749618361293588501284976383099783893) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (672661372033419749618361293588501284976383099783893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (672661372033419749618361293588501284976383099783893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (96970138099875137251574003428008575256653809765199 : Int) * 672661372033419749618361293588501284976383099783893 = (96970138099875137251574003428008575256653809765199 : Int) * 672661372033419749618361293588501284976383099783893 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G025082P07LogY ^ 2) * q11EdgeS003G025082P07LogH4)) = q11EdgeS003G025082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G025082P07LogY ^ 2) 3 2 q11EdgeS003G025082P07LogH4 q11EdgeS003G025082P07LogH3 q11EdgeS003G025082P07LogH4_exact hBridge32
theorem q11EdgeS003G025082P07LogH2_exact : hsum (q11EdgeS003G025082P07LogY ^ 2) 2 4 = q11EdgeS003G025082P07LogH2 := by
  have hBridge1 : q11EdgeS003G025082P07LogY = N3.frac (-106930957175) (992580670601) := rfl
  have hInt2 : (992580670601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (992580670601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (985216387650730865701201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-106930957175 : Int) * (-106930957175 : Int) * (985216387650730865701201 : Int) = (11434229602361683980625 : Int) * 992580670601 * 992580670601 := rfl
  have hBridge6 : (q11EdgeS003G025082P07LogY * q11EdgeS003G025082P07LogY) = N3.frac (11434229602361683980625) (985216387650730865701201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P07LogY ^ 2) = (q11EdgeS003G025082P07LogY * q11EdgeS003G025082P07LogY) := pow_two q11EdgeS003G025082P07LogY
  have hBridge8 : (q11EdgeS003G025082P07LogY ^ 2) = N3.frac (11434229602361683980625) (985216387650730865701201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082P07LogH2 = N3.frac (95465843026426232897512686837298448602054130989969341915120149180512414624) (473369290762107261371793865598825090743427493249136793482192722077864682495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G025082P07LogH3 = N3.frac (96970138099875137251574003428008575256653809765199) (672661372033419749618361293588501284976383099783893) := rfl
  have hInt19 : (985216387650730865701201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (672661372033419749618361293588501284976383099783893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (94673858152421452274358773119765018148685498649827358696438544415572936499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11434229602361683980625 : Int) * (96970138099875137251574003428008575256653809765199 : Int) * (94673858152421452274358773119765018148685498649827358696438544415572936499 : Int) = (158396974800956124630782743506686090673726468028396643736320952987895625 : Int) * 985216387650730865701201 * 672661372033419749618361293588501284976383099783893 := rfl
  have hBridge23 : ((q11EdgeS003G025082P07LogY ^ 2) * q11EdgeS003G025082P07LogH3) = N3.frac (158396974800956124630782743506686090673726468028396643736320952987895625) (94673858152421452274358773119765018148685498649827358696438544415572936499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (94673858152421452274358773119765018148685498649827358696438544415572936499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (473369290762107261371793865598825090743427493249136793482192722077864682495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 94673858152421452274358773119765018148685498649827358696438544415572936499 + (158396974800956124630782743506686090673726468028396643736320952987895625 : Int) * 5) * (473369290762107261371793865598825090743427493249136793482192722077864682495 : Int) = (95465843026426232897512686837298448602054130989969341915120149180512414624 : Int) * 5 * 94673858152421452274358773119765018148685498649827358696438544415572936499 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G025082P07LogY ^ 2) * q11EdgeS003G025082P07LogH3)) = N3.frac (95465843026426232897512686837298448602054130989969341915120149180512414624) (473369290762107261371793865598825090743427493249136793482192722077864682495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (473369290762107261371793865598825090743427493249136793482192722077864682495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (473369290762107261371793865598825090743427493249136793482192722077864682495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (95465843026426232897512686837298448602054130989969341915120149180512414624 : Int) * 473369290762107261371793865598825090743427493249136793482192722077864682495 = (95465843026426232897512686837298448602054130989969341915120149180512414624 : Int) * 473369290762107261371793865598825090743427493249136793482192722077864682495 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G025082P07LogY ^ 2) * q11EdgeS003G025082P07LogH3)) = q11EdgeS003G025082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G025082P07LogY ^ 2) 2 3 q11EdgeS003G025082P07LogH3 q11EdgeS003G025082P07LogH2 q11EdgeS003G025082P07LogH3_exact hBridge32
theorem q11EdgeS003G025082P07LogH1_exact : hsum (q11EdgeS003G025082P07LogY ^ 2) 1 5 = q11EdgeS003G025082P07LogH1 := by
  have hBridge1 : q11EdgeS003G025082P07LogY = N3.frac (-106930957175) (992580670601) := rfl
  have hInt2 : (992580670601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (992580670601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (985216387650730865701201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-106930957175 : Int) * (-106930957175 : Int) * (985216387650730865701201 : Int) = (11434229602361683980625 : Int) * 992580670601 * 992580670601 := rfl
  have hBridge6 : (q11EdgeS003G025082P07LogY * q11EdgeS003G025082P07LogY) = N3.frac (11434229602361683980625) (985216387650730865701201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P07LogY ^ 2) = (q11EdgeS003G025082P07LogY * q11EdgeS003G025082P07LogY) := pow_two q11EdgeS003G025082P07LogY
  have hBridge8 : (q11EdgeS003G025082P07LogY ^ 2) = N3.frac (11434229602361683980625) (985216387650730865701201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082P07LogH1 = N3.frac (31309727851631555375261987902662039871734687436791168233440341379804113750088367790398787850210433) (93274236533886360185834600688193385978233440706063452148893122060606115204713309334328500281035299) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G025082P07LogH2 = N3.frac (95465843026426232897512686837298448602054130989969341915120149180512414624) (473369290762107261371793865598825090743427493249136793482192722077864682495) := rfl
  have hInt19 : (985216387650730865701201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (473369290762107261371793865598825090743427493249136793482192722077864682495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (93274236533886360185834600688193385978233440706063452148893122060606115204713309334328500281035299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11434229602361683980625 : Int) * (95465843026426232897512686837298448602054130989969341915120149180512414624 : Int) * (93274236533886360185834600688193385978233440706063452148893122060606115204713309334328500281035299 : Int) = (218315673669435313317121006597577878990207201436684183809300692935408681850598012289287756532000 : Int) * 985216387650730865701201 * 473369290762107261371793865598825090743427493249136793482192722077864682495 := rfl
  have hBridge23 : ((q11EdgeS003G025082P07LogY ^ 2) * q11EdgeS003G025082P07LogH2) = N3.frac (218315673669435313317121006597577878990207201436684183809300692935408681850598012289287756532000) (93274236533886360185834600688193385978233440706063452148893122060606115204713309334328500281035299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (93274236533886360185834600688193385978233440706063452148893122060606115204713309334328500281035299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (93274236533886360185834600688193385978233440706063452148893122060606115204713309334328500281035299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 93274236533886360185834600688193385978233440706063452148893122060606115204713309334328500281035299 + (218315673669435313317121006597577878990207201436684183809300692935408681850598012289287756532000 : Int) * 3) * (93274236533886360185834600688193385978233440706063452148893122060606115204713309334328500281035299 : Int) = (31309727851631555375261987902662039871734687436791168233440341379804113750088367790398787850210433 : Int) * 3 * 93274236533886360185834600688193385978233440706063452148893122060606115204713309334328500281035299 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G025082P07LogY ^ 2) * q11EdgeS003G025082P07LogH2)) = N3.frac (31309727851631555375261987902662039871734687436791168233440341379804113750088367790398787850210433) (93274236533886360185834600688193385978233440706063452148893122060606115204713309334328500281035299) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (93274236533886360185834600688193385978233440706063452148893122060606115204713309334328500281035299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (93274236533886360185834600688193385978233440706063452148893122060606115204713309334328500281035299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (31309727851631555375261987902662039871734687436791168233440341379804113750088367790398787850210433 : Int) * 93274236533886360185834600688193385978233440706063452148893122060606115204713309334328500281035299 = (31309727851631555375261987902662039871734687436791168233440341379804113750088367790398787850210433 : Int) * 93274236533886360185834600688193385978233440706063452148893122060606115204713309334328500281035299 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G025082P07LogY ^ 2) * q11EdgeS003G025082P07LogH2)) = q11EdgeS003G025082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G025082P07LogY ^ 2) 1 4 q11EdgeS003G025082P07LogH2 q11EdgeS003G025082P07LogH1 q11EdgeS003G025082P07LogH2_exact hBridge32
theorem q11EdgeS003G025082P07LogH0_exact : hsum (q11EdgeS003G025082P07LogY ^ 2) 0 6 = q11EdgeS003G025082P07LogH0 := by
  have hBridge1 : q11EdgeS003G025082P07LogY = N3.frac (-106930957175) (992580670601) := rfl
  have hInt2 : (992580670601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (992580670601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (985216387650730865701201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-106930957175 : Int) * (-106930957175 : Int) * (985216387650730865701201 : Int) = (11434229602361683980625 : Int) * 992580670601 * 992580670601 := rfl
  have hBridge6 : (q11EdgeS003G025082P07LogY * q11EdgeS003G025082P07LogY) = N3.frac (11434229602361683980625) (985216387650730865701201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P07LogY ^ 2) = (q11EdgeS003G025082P07LogY * q11EdgeS003G025082P07LogY) := pow_two q11EdgeS003G025082P07LogY
  have hBridge8 : (q11EdgeS003G025082P07LogY ^ 2) = N3.frac (11434229602361683980625) (985216387650730865701201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082P07LogH0 = N3.frac (92253308995838361159653861147767930454536674724858038348669009989477537147709559948601035974540152844999711601017212554724) (91895306378795347538183074776836961392196696277063171802786015583968080673398217846652312565810418300816034939365867694099) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G025082P07LogH1 = N3.frac (31309727851631555375261987902662039871734687436791168233440341379804113750088367790398787850210433) (93274236533886360185834600688193385978233440706063452148893122060606115204713309334328500281035299) := rfl
  have hInt19 : (985216387650730865701201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (93274236533886360185834600688193385978233440706063452148893122060606115204713309334328500281035299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (91895306378795347538183074776836961392196696277063171802786015583968080673398217846652312565810418300816034939365867694099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11434229602361683980625 : Int) * (31309727851631555375261987902662039871734687436791168233440341379804113750088367790398787850210433 : Int) * (91895306378795347538183074776836961392196696277063171802786015583968080673398217846652312565810418300816034939365867694099 : Int) = (358002617043013621470786370930969062339978447794866545882994405509456474311342101948723408729734544183676661651344860625 : Int) * 985216387650730865701201 * 93274236533886360185834600688193385978233440706063452148893122060606115204713309334328500281035299 := rfl
  have hBridge23 : ((q11EdgeS003G025082P07LogY ^ 2) * q11EdgeS003G025082P07LogH1) = N3.frac (358002617043013621470786370930969062339978447794866545882994405509456474311342101948723408729734544183676661651344860625) (91895306378795347538183074776836961392196696277063171802786015583968080673398217846652312565810418300816034939365867694099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (91895306378795347538183074776836961392196696277063171802786015583968080673398217846652312565810418300816034939365867694099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (91895306378795347538183074776836961392196696277063171802786015583968080673398217846652312565810418300816034939365867694099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 91895306378795347538183074776836961392196696277063171802786015583968080673398217846652312565810418300816034939365867694099 + (358002617043013621470786370930969062339978447794866545882994405509456474311342101948723408729734544183676661651344860625 : Int) * 1) * (91895306378795347538183074776836961392196696277063171802786015583968080673398217846652312565810418300816034939365867694099 : Int) = (92253308995838361159653861147767930454536674724858038348669009989477537147709559948601035974540152844999711601017212554724 : Int) * 1 * 91895306378795347538183074776836961392196696277063171802786015583968080673398217846652312565810418300816034939365867694099 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G025082P07LogY ^ 2) * q11EdgeS003G025082P07LogH1)) = N3.frac (92253308995838361159653861147767930454536674724858038348669009989477537147709559948601035974540152844999711601017212554724) (91895306378795347538183074776836961392196696277063171802786015583968080673398217846652312565810418300816034939365867694099) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (91895306378795347538183074776836961392196696277063171802786015583968080673398217846652312565810418300816034939365867694099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (91895306378795347538183074776836961392196696277063171802786015583968080673398217846652312565810418300816034939365867694099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (92253308995838361159653861147767930454536674724858038348669009989477537147709559948601035974540152844999711601017212554724 : Int) * 91895306378795347538183074776836961392196696277063171802786015583968080673398217846652312565810418300816034939365867694099 = (92253308995838361159653861147767930454536674724858038348669009989477537147709559948601035974540152844999711601017212554724 : Int) * 91895306378795347538183074776836961392196696277063171802786015583968080673398217846652312565810418300816034939365867694099 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G025082P07LogY ^ 2) * q11EdgeS003G025082P07LogH1)) = q11EdgeS003G025082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G025082P07LogY ^ 2) 0 5 q11EdgeS003G025082P07LogH1 q11EdgeS003G025082P07LogH0 q11EdgeS003G025082P07LogH1_exact hBridge32
theorem q11EdgeS003G025082P07LogP0_exact : (q11EdgeS003G025082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G025082P07LogP0 := by
  have hBridge1 : q11EdgeS003G025082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G025082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G025082P07LogP1_exact : (q11EdgeS003G025082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G025082P07LogP1 := by
  have hBridge1 : q11EdgeS003G025082P07LogP1 = N3.frac (11434229602361683980625) (985216387650730865701201) := rfl
  have hBridge2 : q11EdgeS003G025082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G025082P07LogY = N3.frac (-106930957175) (992580670601) := rfl
  have hInt4 : (992580670601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (992580670601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (985216387650730865701201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-106930957175 : Int) * (-106930957175 : Int) * (985216387650730865701201 : Int) = (11434229602361683980625 : Int) * 992580670601 * 992580670601 := rfl
  have hBridge8 : (q11EdgeS003G025082P07LogY * q11EdgeS003G025082P07LogY) = N3.frac (11434229602361683980625) (985216387650730865701201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P07LogY ^ 2) = (q11EdgeS003G025082P07LogY * q11EdgeS003G025082P07LogY) := pow_two q11EdgeS003G025082P07LogY
  have hBridge10 : (q11EdgeS003G025082P07LogY ^ 2) = N3.frac (11434229602361683980625) (985216387650730865701201) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (985216387650730865701201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (985216387650730865701201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (11434229602361683980625 : Int) * (985216387650730865701201 : Int) = (11434229602361683980625 : Int) * 1 * 985216387650730865701201 := rfl
  have hBridge15 : (q11EdgeS003G025082P07LogP0 * (q11EdgeS003G025082P07LogY ^ 2)) = N3.frac (11434229602361683980625) (985216387650730865701201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (985216387650730865701201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (985216387650730865701201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11434229602361683980625 : Int) * 985216387650730865701201 = (11434229602361683980625 : Int) * 985216387650730865701201 := rfl
  have hBridge19 : (q11EdgeS003G025082P07LogP0 * (q11EdgeS003G025082P07LogY ^ 2)) = q11EdgeS003G025082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P07LogY ^ 2) 0 q11EdgeS003G025082P07LogP0 q11EdgeS003G025082P07LogP1 q11EdgeS003G025082P07LogP0_exact hBridge19
theorem q11EdgeS003G025082P07LogP2_exact : (q11EdgeS003G025082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G025082P07LogP2 := by
  have hBridge1 : q11EdgeS003G025082P07LogP2 = N3.frac (130741606599524233759793954224340745375390625) (970651330495555194254489601137808492029412842401) := rfl
  have hBridge2 : q11EdgeS003G025082P07LogP1 = N3.frac (11434229602361683980625) (985216387650730865701201) := rfl
  have hBridge3 : q11EdgeS003G025082P07LogY = N3.frac (-106930957175) (992580670601) := rfl
  have hInt4 : (992580670601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (992580670601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (985216387650730865701201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-106930957175 : Int) * (-106930957175 : Int) * (985216387650730865701201 : Int) = (11434229602361683980625 : Int) * 992580670601 * 992580670601 := rfl
  have hBridge8 : (q11EdgeS003G025082P07LogY * q11EdgeS003G025082P07LogY) = N3.frac (11434229602361683980625) (985216387650730865701201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P07LogY ^ 2) = (q11EdgeS003G025082P07LogY * q11EdgeS003G025082P07LogY) := pow_two q11EdgeS003G025082P07LogY
  have hBridge10 : (q11EdgeS003G025082P07LogY ^ 2) = N3.frac (11434229602361683980625) (985216387650730865701201) := hBridge9.trans hBridge8
  have hInt11 : (985216387650730865701201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (985216387650730865701201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (970651330495555194254489601137808492029412842401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11434229602361683980625 : Int) * (11434229602361683980625 : Int) * (970651330495555194254489601137808492029412842401 : Int) = (130741606599524233759793954224340745375390625 : Int) * 985216387650730865701201 * 985216387650730865701201 := rfl
  have hBridge15 : (q11EdgeS003G025082P07LogP1 * (q11EdgeS003G025082P07LogY ^ 2)) = N3.frac (130741606599524233759793954224340745375390625) (970651330495555194254489601137808492029412842401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (970651330495555194254489601137808492029412842401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (970651330495555194254489601137808492029412842401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (130741606599524233759793954224340745375390625 : Int) * 970651330495555194254489601137808492029412842401 = (130741606599524233759793954224340745375390625 : Int) * 970651330495555194254489601137808492029412842401 := rfl
  have hBridge19 : (q11EdgeS003G025082P07LogP1 * (q11EdgeS003G025082P07LogY ^ 2)) = q11EdgeS003G025082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P07LogY ^ 2) 1 q11EdgeS003G025082P07LogP1 q11EdgeS003G025082P07LogP2 q11EdgeS003G025082P07LogP1_exact hBridge19
theorem q11EdgeS003G025082P07LogP3_exact : (q11EdgeS003G025082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G025082P07LogP3 := by
  have hBridge1 : q11EdgeS003G025082P07LogP3 = N3.frac (1494929548440605697480827483909985187149704681742032091164306640625) (956301597499206588629886597169343617663489885351791501984227721369423601) := rfl
  have hBridge2 : q11EdgeS003G025082P07LogP2 = N3.frac (130741606599524233759793954224340745375390625) (970651330495555194254489601137808492029412842401) := rfl
  have hBridge3 : q11EdgeS003G025082P07LogY = N3.frac (-106930957175) (992580670601) := rfl
  have hInt4 : (992580670601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (992580670601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (985216387650730865701201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-106930957175 : Int) * (-106930957175 : Int) * (985216387650730865701201 : Int) = (11434229602361683980625 : Int) * 992580670601 * 992580670601 := rfl
  have hBridge8 : (q11EdgeS003G025082P07LogY * q11EdgeS003G025082P07LogY) = N3.frac (11434229602361683980625) (985216387650730865701201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P07LogY ^ 2) = (q11EdgeS003G025082P07LogY * q11EdgeS003G025082P07LogY) := pow_two q11EdgeS003G025082P07LogY
  have hBridge10 : (q11EdgeS003G025082P07LogY ^ 2) = N3.frac (11434229602361683980625) (985216387650730865701201) := hBridge9.trans hBridge8
  have hInt11 : (970651330495555194254489601137808492029412842401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (985216387650730865701201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (956301597499206588629886597169343617663489885351791501984227721369423601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (130741606599524233759793954224340745375390625 : Int) * (11434229602361683980625 : Int) * (956301597499206588629886597169343617663489885351791501984227721369423601 : Int) = (1494929548440605697480827483909985187149704681742032091164306640625 : Int) * 970651330495555194254489601137808492029412842401 * 985216387650730865701201 := rfl
  have hBridge15 : (q11EdgeS003G025082P07LogP2 * (q11EdgeS003G025082P07LogY ^ 2)) = N3.frac (1494929548440605697480827483909985187149704681742032091164306640625) (956301597499206588629886597169343617663489885351791501984227721369423601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (956301597499206588629886597169343617663489885351791501984227721369423601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (956301597499206588629886597169343617663489885351791501984227721369423601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1494929548440605697480827483909985187149704681742032091164306640625 : Int) * 956301597499206588629886597169343617663489885351791501984227721369423601 = (1494929548440605697480827483909985187149704681742032091164306640625 : Int) * 956301597499206588629886597169343617663489885351791501984227721369423601 := rfl
  have hBridge19 : (q11EdgeS003G025082P07LogP2 * (q11EdgeS003G025082P07LogY ^ 2)) = q11EdgeS003G025082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P07LogY ^ 2) 2 q11EdgeS003G025082P07LogP2 q11EdgeS003G025082P07LogP3 q11EdgeS003G025082P07LogP2_exact hBridge19
theorem q11EdgeS003G025082P07LogP4_exact : (q11EdgeS003G025082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G025082P07LogP4 := by
  have hBridge1 : q11EdgeS003G025082P07LogP4 = N3.frac (17093367696224758674779066474029651549288129859205823051510534562148350097949371337890625) (942164005392791517028632330183771575537711522283469213625183051117233486916296053882106063444801) := rfl
  have hBridge2 : q11EdgeS003G025082P07LogP3 = N3.frac (1494929548440605697480827483909985187149704681742032091164306640625) (956301597499206588629886597169343617663489885351791501984227721369423601) := rfl
  have hBridge3 : q11EdgeS003G025082P07LogY = N3.frac (-106930957175) (992580670601) := rfl
  have hInt4 : (992580670601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (992580670601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (985216387650730865701201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-106930957175 : Int) * (-106930957175 : Int) * (985216387650730865701201 : Int) = (11434229602361683980625 : Int) * 992580670601 * 992580670601 := rfl
  have hBridge8 : (q11EdgeS003G025082P07LogY * q11EdgeS003G025082P07LogY) = N3.frac (11434229602361683980625) (985216387650730865701201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P07LogY ^ 2) = (q11EdgeS003G025082P07LogY * q11EdgeS003G025082P07LogY) := pow_two q11EdgeS003G025082P07LogY
  have hBridge10 : (q11EdgeS003G025082P07LogY ^ 2) = N3.frac (11434229602361683980625) (985216387650730865701201) := hBridge9.trans hBridge8
  have hInt11 : (956301597499206588629886597169343617663489885351791501984227721369423601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (985216387650730865701201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (942164005392791517028632330183771575537711522283469213625183051117233486916296053882106063444801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1494929548440605697480827483909985187149704681742032091164306640625 : Int) * (11434229602361683980625 : Int) * (942164005392791517028632330183771575537711522283469213625183051117233486916296053882106063444801 : Int) = (17093367696224758674779066474029651549288129859205823051510534562148350097949371337890625 : Int) * 956301597499206588629886597169343617663489885351791501984227721369423601 * 985216387650730865701201 := rfl
  have hBridge15 : (q11EdgeS003G025082P07LogP3 * (q11EdgeS003G025082P07LogY ^ 2)) = N3.frac (17093367696224758674779066474029651549288129859205823051510534562148350097949371337890625) (942164005392791517028632330183771575537711522283469213625183051117233486916296053882106063444801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (942164005392791517028632330183771575537711522283469213625183051117233486916296053882106063444801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (942164005392791517028632330183771575537711522283469213625183051117233486916296053882106063444801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17093367696224758674779066474029651549288129859205823051510534562148350097949371337890625 : Int) * 942164005392791517028632330183771575537711522283469213625183051117233486916296053882106063444801 = (17093367696224758674779066474029651549288129859205823051510534562148350097949371337890625 : Int) * 942164005392791517028632330183771575537711522283469213625183051117233486916296053882106063444801 := rfl
  have hBridge19 : (q11EdgeS003G025082P07LogP3 * (q11EdgeS003G025082P07LogY ^ 2)) = q11EdgeS003G025082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P07LogY ^ 2) 3 q11EdgeS003G025082P07LogP3 q11EdgeS003G025082P07LogP4 q11EdgeS003G025082P07LogP3_exact hBridge19
theorem q11EdgeS003G025082P07LogP5_exact : (q11EdgeS003G025082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G025082P07LogP5 := by
  have hBridge1 : q11EdgeS003G025082P07LogP5 = N3.frac (195449490916226076555122449189449698525364024019979543338895207987810487964991757964201765888485813140869140625) (928235417967629773112960351281181428204007033101648200028141571555233138115133513602548611775862811119353888276422906001) := rfl
  have hBridge2 : q11EdgeS003G025082P07LogP4 = N3.frac (17093367696224758674779066474029651549288129859205823051510534562148350097949371337890625) (942164005392791517028632330183771575537711522283469213625183051117233486916296053882106063444801) := rfl
  have hBridge3 : q11EdgeS003G025082P07LogY = N3.frac (-106930957175) (992580670601) := rfl
  have hInt4 : (992580670601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (992580670601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (985216387650730865701201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-106930957175 : Int) * (-106930957175 : Int) * (985216387650730865701201 : Int) = (11434229602361683980625 : Int) * 992580670601 * 992580670601 := rfl
  have hBridge8 : (q11EdgeS003G025082P07LogY * q11EdgeS003G025082P07LogY) = N3.frac (11434229602361683980625) (985216387650730865701201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P07LogY ^ 2) = (q11EdgeS003G025082P07LogY * q11EdgeS003G025082P07LogY) := pow_two q11EdgeS003G025082P07LogY
  have hBridge10 : (q11EdgeS003G025082P07LogY ^ 2) = N3.frac (11434229602361683980625) (985216387650730865701201) := hBridge9.trans hBridge8
  have hInt11 : (942164005392791517028632330183771575537711522283469213625183051117233486916296053882106063444801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (985216387650730865701201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (928235417967629773112960351281181428204007033101648200028141571555233138115133513602548611775862811119353888276422906001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17093367696224758674779066474029651549288129859205823051510534562148350097949371337890625 : Int) * (11434229602361683980625 : Int) * (928235417967629773112960351281181428204007033101648200028141571555233138115133513602548611775862811119353888276422906001 : Int) = (195449490916226076555122449189449698525364024019979543338895207987810487964991757964201765888485813140869140625 : Int) * 942164005392791517028632330183771575537711522283469213625183051117233486916296053882106063444801 * 985216387650730865701201 := rfl
  have hBridge15 : (q11EdgeS003G025082P07LogP4 * (q11EdgeS003G025082P07LogY ^ 2)) = N3.frac (195449490916226076555122449189449698525364024019979543338895207987810487964991757964201765888485813140869140625) (928235417967629773112960351281181428204007033101648200028141571555233138115133513602548611775862811119353888276422906001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (928235417967629773112960351281181428204007033101648200028141571555233138115133513602548611775862811119353888276422906001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (928235417967629773112960351281181428204007033101648200028141571555233138115133513602548611775862811119353888276422906001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (195449490916226076555122449189449698525364024019979543338895207987810487964991757964201765888485813140869140625 : Int) * 928235417967629773112960351281181428204007033101648200028141571555233138115133513602548611775862811119353888276422906001 = (195449490916226076555122449189449698525364024019979543338895207987810487964991757964201765888485813140869140625 : Int) * 928235417967629773112960351281181428204007033101648200028141571555233138115133513602548611775862811119353888276422906001 := rfl
  have hBridge19 : (q11EdgeS003G025082P07LogP4 * (q11EdgeS003G025082P07LogY ^ 2)) = q11EdgeS003G025082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P07LogY ^ 2) 4 q11EdgeS003G025082P07LogP4 q11EdgeS003G025082P07LogP5 q11EdgeS003G025082P07LogP4_exact hBridge19
theorem q11EdgeS003G025082P07LogP6_exact : (q11EdgeS003G025082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G025082P07LogP6 := by
  have hBridge1 : q11EdgeS003G025082P07LogP6 = N3.frac (2234814354800833256556609719027629323625832542990948986614751820916050858870142092365596962488607356509568412493305265903472900390625) (914512745379534525128572407735366784423139668350839835131176039200063171984992983652544629862226671795750345908974585713277940928160438975807201) := rfl
  have hBridge2 : q11EdgeS003G025082P07LogP5 = N3.frac (195449490916226076555122449189449698525364024019979543338895207987810487964991757964201765888485813140869140625) (928235417967629773112960351281181428204007033101648200028141571555233138115133513602548611775862811119353888276422906001) := rfl
  have hBridge3 : q11EdgeS003G025082P07LogY = N3.frac (-106930957175) (992580670601) := rfl
  have hInt4 : (992580670601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (992580670601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (985216387650730865701201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-106930957175 : Int) * (-106930957175 : Int) * (985216387650730865701201 : Int) = (11434229602361683980625 : Int) * 992580670601 * 992580670601 := rfl
  have hBridge8 : (q11EdgeS003G025082P07LogY * q11EdgeS003G025082P07LogY) = N3.frac (11434229602361683980625) (985216387650730865701201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P07LogY ^ 2) = (q11EdgeS003G025082P07LogY * q11EdgeS003G025082P07LogY) := pow_two q11EdgeS003G025082P07LogY
  have hBridge10 : (q11EdgeS003G025082P07LogY ^ 2) = N3.frac (11434229602361683980625) (985216387650730865701201) := hBridge9.trans hBridge8
  have hInt11 : (928235417967629773112960351281181428204007033101648200028141571555233138115133513602548611775862811119353888276422906001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (985216387650730865701201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (914512745379534525128572407735366784423139668350839835131176039200063171984992983652544629862226671795750345908974585713277940928160438975807201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (195449490916226076555122449189449698525364024019979543338895207987810487964991757964201765888485813140869140625 : Int) * (11434229602361683980625 : Int) * (914512745379534525128572407735366784423139668350839835131176039200063171984992983652544629862226671795750345908974585713277940928160438975807201 : Int) = (2234814354800833256556609719027629323625832542990948986614751820916050858870142092365596962488607356509568412493305265903472900390625 : Int) * 928235417967629773112960351281181428204007033101648200028141571555233138115133513602548611775862811119353888276422906001 * 985216387650730865701201 := rfl
  have hBridge15 : (q11EdgeS003G025082P07LogP5 * (q11EdgeS003G025082P07LogY ^ 2)) = N3.frac (2234814354800833256556609719027629323625832542990948986614751820916050858870142092365596962488607356509568412493305265903472900390625) (914512745379534525128572407735366784423139668350839835131176039200063171984992983652544629862226671795750345908974585713277940928160438975807201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (914512745379534525128572407735366784423139668350839835131176039200063171984992983652544629862226671795750345908974585713277940928160438975807201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (914512745379534525128572407735366784423139668350839835131176039200063171984992983652544629862226671795750345908974585713277940928160438975807201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2234814354800833256556609719027629323625832542990948986614751820916050858870142092365596962488607356509568412493305265903472900390625 : Int) * 914512745379534525128572407735366784423139668350839835131176039200063171984992983652544629862226671795750345908974585713277940928160438975807201 = (2234814354800833256556609719027629323625832542990948986614751820916050858870142092365596962488607356509568412493305265903472900390625 : Int) * 914512745379534525128572407735366784423139668350839835131176039200063171984992983652544629862226671795750345908974585713277940928160438975807201 := rfl
  have hBridge19 : (q11EdgeS003G025082P07LogP5 * (q11EdgeS003G025082P07LogY ^ 2)) = q11EdgeS003G025082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P07LogY ^ 2) 5 q11EdgeS003G025082P07LogP5 q11EdgeS003G025082P07LogP6 q11EdgeS003G025082P07LogP5_exact hBridge19
def q11EdgeS003G025082P07LogPositive : QI := ⟨((524299162273 : Rat) / 1099511627776), ((524299162277 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G025082P07LogPositive_exact : logPos q11EdgeS003G025082P07LogArgument q11EdgeS003G025082P07LogK = q11EdgeS003G025082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G025082P07LogArgument q11EdgeS003G025082P07LogK q11EdgeS003G025082P07LogDown q11EdgeS003G025082P07LogUp q11EdgeS003G025082P07LogY q11EdgeS003G025082P07LogH0 q11EdgeS003G025082P07LogP6 q11EdgeS003G025082P07LogPositive
    q11EdgeS003G025082P07LogDown_exact q11EdgeS003G025082P07LogUp_exact q11EdgeS003G025082P07LogY_exact q11EdgeS003G025082P07LogH0_exact q11EdgeS003G025082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G025082P07LogDown = N3.frac (442824856713) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G025082P07LogUp = N3.frac (885649713427) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G025082P07LogY = N3.frac (-106930957175) (992580670601) := rfl
  have hBridge7 : q11EdgeS003G025082P07LogH0 = N3.frac (92253308995838361159653861147767930454536674724858038348669009989477537147709559948601035974540152844999711601017212554724) (91895306378795347538183074776836961392196696277063171802786015583968080673398217846652312565810418300816034939365867694099) := rfl
  have hBridge8 : q11EdgeS003G025082P07LogP6 = N3.frac (2234814354800833256556609719027629323625832542990948986614751820916050858870142092365596962488607356509568412493305265903472900390625) (914512745379534525128572407735366784423139668350839835131176039200063171984992983652544629862226671795750345908974585713277940928160438975807201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (442824856713 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 442824856712 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G025082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (992580670601 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 992580670600 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-106930957175 : Int) * 1 < (0 : Int) * 992580670601 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106930957174 rfl
  have hBridge16 : q11EdgeS003G025082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G025082P07LogY) = N3.frac (106930957175) (992580670601) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-106930957175) (992580670601))
  have hInt18 : (992580670601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (91895306378795347538183074776836961392196696277063171802786015583968080673398217846652312565810418300816034939365867694099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (91213504830549038985988610815100959560309743359184083162849417468439874139380470731748438589459563942056302905649619329499026950483499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-106930957175 : Int) * (92253308995838361159653861147767930454536674724858038348669009989477537147709559948601035974540152844999711601017212554724 : Int) * (91213504830549038985988610815100959560309743359184083162849417468439874139380470731748438589459563942056302905649619329499026950483499 : Int) = (-9864734633486034050385130364215368918272439449470699806616033625434469725366202604201952578954187474186618574095722242127064387944700 : Int) * 992580670601 * 91895306378795347538183074776836961392196696277063171802786015583968080673398217846652312565810418300816034939365867694099 := rfl
  have hBridge22 : (q11EdgeS003G025082P07LogY * q11EdgeS003G025082P07LogH0) = N3.frac (-9864734633486034050385130364215368918272439449470699806616033625434469725366202604201952578954187474186618574095722242127064387944700) (91213504830549038985988610815100959560309743359184083162849417468439874139380470731748438589459563942056302905649619329499026950483499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (91213504830549038985988610815100959560309743359184083162849417468439874139380470731748438589459563942056302905649619329499026950483499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (91213504830549038985988610815100959560309743359184083162849417468439874139380470731748438589459563942056302905649619329499026950483499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-9864734633486034050385130364215368918272439449470699806616033625434469725366202604201952578954187474186618574095722242127064387944700 : Int) * (91213504830549038985988610815100959560309743359184083162849417468439874139380470731748438589459563942056302905649619329499026950483499 : Int) = (-19729469266972068100770260728430737836544878898941399613232067250868939450732405208403905157908374948373237148191444484254128775889400 : Int) * 1 * 91213504830549038985988610815100959560309743359184083162849417468439874139380470731748438589459563942056302905649619329499026950483499 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G025082P07LogY * q11EdgeS003G025082P07LogH0)) = N3.frac (-19729469266972068100770260728430737836544878898941399613232067250868939450732405208403905157908374948373237148191444484254128775889400) (91213504830549038985988610815100959560309743359184083162849417468439874139380470731748438589459563942056302905649619329499026950483499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (992580670601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (914512745379534525128572407735366784423139668350839835131176039200063171984992983652544629862226671795750345908974585713277940928160438975807201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (907727674081979943213350486215755562627420972953561339296046991790981766850427532022122579088730280130094211244307711191551572516373952883925249183864797801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (106930957175 : Int) * (2234814354800833256556609719027629323625832542990948986614751820916050858870142092365596962488607356509568412493305265903472900390625 : Int) * (907727674081979943213350486215755562627420972953561339296046991790981766850427532022122579088730280130094211244307711191551572516373952883925249183864797801 : Int) = (238970838067283156611170621828532213846408115378286512500311675185627503659965132964910543239179354664314617394054360362526248395442962646484375 : Int) * 992580670601 * 914512745379534525128572407735366784423139668350839835131176039200063171984992983652544629862226671795750345908974585713277940928160438975807201 := rfl
  have hBridge32 : ((-q11EdgeS003G025082P07LogY) * q11EdgeS003G025082P07LogP6) = N3.frac (238970838067283156611170621828532213846408115378286512500311675185627503659965132964910543239179354664314617394054360362526248395442962646484375) (907727674081979943213350486215755562627420972953561339296046991790981766850427532022122579088730280130094211244307711191551572516373952883925249183864797801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (992580670601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (992580670601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (985216387650730865701201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-106930957175 : Int) * (-106930957175 : Int) * (985216387650730865701201 : Int) = (11434229602361683980625 : Int) * 992580670601 * 992580670601 := rfl
  have hBridge37 : (q11EdgeS003G025082P07LogY * q11EdgeS003G025082P07LogY) = N3.frac (11434229602361683980625) (985216387650730865701201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G025082P07LogY ^ 2) = (q11EdgeS003G025082P07LogY * q11EdgeS003G025082P07LogY) := pow_two q11EdgeS003G025082P07LogY
  have hBridge39 : (q11EdgeS003G025082P07LogY ^ 2) = N3.frac (11434229602361683980625) (985216387650730865701201) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (985216387650730865701201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (985216387650730865701201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 985216387650730865701201 - (11434229602361683980625 : Int) * 1) * (985216387650730865701201 : Int) = (973782158048369181720576 : Int) * 1 * 985216387650730865701201 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G025082P07LogY ^ 2)) = N3.frac (973782158048369181720576) (985216387650730865701201) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (907727674081979943213350486215755562627420972953561339296046991790981766850427532022122579088730280130094211244307711191551572516373952883925249183864797801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (985216387650730865701201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (897192763404519091910319034907254497831626849592736737881865128616874983748719388624457349568906817978140311378767336132357882880939373449249972166827442176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (973782158048369181720576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (238970838067283156611170621828532213846408115378286512500311675185627503659965132964910543239179354664314617394054360362526248395442962646484375 : Int) * 985216387650730865701201 * (897192763404519091910319034907254497831626849592736737881865128616874983748719388624457349568906817978140311378767336132357882880939373449249972166827442176 : Int) = (238970838067283156611170621828532213846408115378286512500311675185627503659965132964910543239179354664314617394054360362526248395442962646484375 : Int) * 907727674081979943213350486215755562627420972953561339296046991790981766850427532022122579088730280130094211244307711191551572516373952883925249183864797801 * (973782158048369181720576 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G025082P07LogY) * q11EdgeS003G025082P07LogP6) / ((1 : Rat) - (q11EdgeS003G025082P07LogY ^ 2))) = N3.frac (238970838067283156611170621828532213846408115378286512500311675185627503659965132964910543239179354664314617394054360362526248395442962646484375) (897192763404519091910319034907254497831626849592736737881865128616874983748719388624457349568906817978140311378767336132357882880939373449249972166827442176) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (897192763404519091910319034907254497831626849592736737881865128616874983748719388624457349568906817978140311378767336132357882880939373449249972166827442176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (448596381702259545955159517453627248915813424796368368940932564308437491874359694312228674784453408989070155689383668066178941440469686724624986083413721088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (238970838067283156611170621828532213846408115378286512500311675185627503659965132964910543239179354664314617394054360362526248395442962646484375 : Int) * (448596381702259545955159517453627248915813424796368368940932564308437491874359694312228674784453408989070155689383668066178941440469686724624986083413721088 : Int) = (238970838067283156611170621828532213846408115378286512500311675185627503659965132964910543239179354664314617394054360362526248395442962646484375 : Int) * 1 * 897192763404519091910319034907254497831626849592736737881865128616874983748719388624457349568906817978140311378767336132357882880939373449249972166827442176 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G025082P07LogY) * q11EdgeS003G025082P07LogP6) / ((1 : Rat) - (q11EdgeS003G025082P07LogY ^ 2)))) = N3.frac (238970838067283156611170621828532213846408115378286512500311675185627503659965132964910543239179354664314617394054360362526248395442962646484375) (448596381702259545955159517453627248915813424796368368940932564308437491874359694312228674784453408989070155689383668066178941440469686724624986083413721088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS003G025082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G025082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS003G025082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G025082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((885649713427 : Int) * 549755813888 - (442824856713 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G025082P07LogUp - q11EdgeS003G025082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (885649713426 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (442824856713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (885649713426 : Int) = (1 : Int) * 1099511627776 * (442824856713 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G025082P07LogUp - q11EdgeS003G025082P07LogDown) / q11EdgeS003G025082P07LogDown) = N3.frac (1) (885649713426) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (91213504830549038985988610815100959560309743359184083162849417468439874139380470731748438589459563942056302905649619329499026950483499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (448596381702259545955159517453627248915813424796368368940932564308437491874359694312228674784453408989070155689383668066178941440469686724624986083413721088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (4934560198724855005506754691989899738073947672760052058350258207392812410617956637434515422628987498879771712583220348727968355845166553970874846917550931968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-19729469266972068100770260728430737836544878898941399613232067250868939450732405208403905157908374948373237148191444484254128775889400 : Int) * 448596381702259545955159517453627248915813424796368368940932564308437491874359694312228674784453408989070155689383668066178941440469686724624986083413721088 - (238970838067283156611170621828532213846408115378286512500311675185627503659965132964910543239179354664314617394054360362526248395442962646484375 : Int) * 91213504830549038985988610815100959560309743359184083162849417468439874139380470731748438589459563942056302905649619329499026950483499) * (4934560198724855005506754691989899738073947672760052058350258207392812410617956637434515422628987498879771712583220348727968355845166553970874846917550931968 : Int) = (-1067344731110464061725168852766171975083125689746139102619473803088705264931002927834851155575776957566774616899660047290777490852933133552872423777815788925 : Int) * 91213504830549038985988610815100959560309743359184083162849417468439874139380470731748438589459563942056302905649619329499026950483499 * 448596381702259545955159517453627248915813424796368368940932564308437491874359694312228674784453408989070155689383668066178941440469686724624986083413721088 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G025082P07LogY * q11EdgeS003G025082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G025082P07LogY) * q11EdgeS003G025082P07LogP6) / ((1 : Rat) - (q11EdgeS003G025082P07LogY ^ 2))))) = N3.frac (-1067344731110464061725168852766171975083125689746139102619473803088705264931002927834851155575776957566774616899660047290777490852933133552872423777815788925) (4934560198724855005506754691989899738073947672760052058350258207392812410617956637434515422628987498879771712583220348727968355845166553970874846917550931968) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G025082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (4934560198724855005506754691989899738073947672760052058350258207392812410617956637434515422628987498879771712583220348727968355845166553970874846917550931968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2352981662142207625153901430125188702618573986415887860465172866531759457882860487668283187212461232604871612826929258693679979250510479913175033053184000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1067344731110464061725168852766171975083125689746139102619473803088705264931002927834851155575776957566774616899660047290777490852933133552872423777815788925 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 4934560198724855005506754691989899738073947672760052058350258207392812410617956637434515422628987498879771712583220348727968355845166553970874846917550931968) * (2352981662142207625153901430125188702618573986415887860465172866531759457882860487668283187212461232604871612826929258693679979250510479913175033053184000000000000000000000 : Int) = (1122012976617332753449690140650432878368077617344702569737194794582100334290622651524770274071966427295894257247366125694926105814530116719180977393692721480570609821643103 : Int) * 4934560198724855005506754691989899738073947672760052058350258207392812410617956637434515422628987498879771712583220348727968355845166553970874846917550931968 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G025082P07LogY * q11EdgeS003G025082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G025082P07LogY) * q11EdgeS003G025082P07LogP6) / ((1 : Rat) - (q11EdgeS003G025082P07LogY ^ 2))))) + ((q11EdgeS003G025082P07LogK : Rat) * L2.lo)) = N3.frac (1122012976617332753449690140650432878368077617344702569737194794582100334290622651524770274071966427295894257247366125694926105814530116719180977393692721480570609821643103) (2352981662142207625153901430125188702618573986415887860465172866531759457882860487668283187212461232604871612826929258693679979250510479913175033053184000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (91213504830549038985988610815100959560309743359184083162849417468439874139380470731748438589459563942056302905649619329499026950483499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (448596381702259545955159517453627248915813424796368368940932564308437491874359694312228674784453408989070155689383668066178941440469686724624986083413721088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (4934560198724855005506754691989899738073947672760052058350258207392812410617956637434515422628987498879771712583220348727968355845166553970874846917550931968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-19729469266972068100770260728430737836544878898941399613232067250868939450732405208403905157908374948373237148191444484254128775889400 : Int) * 448596381702259545955159517453627248915813424796368368940932564308437491874359694312228674784453408989070155689383668066178941440469686724624986083413721088 + (238970838067283156611170621828532213846408115378286512500311675185627503659965132964910543239179354664314617394054360362526248395442962646484375 : Int) * 91213504830549038985988610815100959560309743359184083162849417468439874139380470731748438589459563942056302905649619329499026950483499) * (4934560198724855005506754691989899738073947672760052058350258207392812410617956637434515422628987498879771712583220348727968355845166553970874846917550931968 : Int) = (-1067344731105206703287688623320726221402897981041518124081151499813698408076919122754331922650548925615512671097045125708108294924957556088172678599593132675 : Int) * 91213504830549038985988610815100959560309743359184083162849417468439874139380470731748438589459563942056302905649619329499026950483499 * 448596381702259545955159517453627248915813424796368368940932564308437491874359694312228674784453408989070155689383668066178941440469686724624986083413721088 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G025082P07LogY * q11EdgeS003G025082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G025082P07LogY) * q11EdgeS003G025082P07LogP6) / ((1 : Rat) - (q11EdgeS003G025082P07LogY ^ 2))))) = N3.frac (-1067344731105206703287688623320726221402897981041518124081151499813698408076919122754331922650548925615512671097045125708108294924957556088172678599593132675) (4934560198724855005506754691989899738073947672760052058350258207392812410617956637434515422628987498879771712583220348727968355845166553970874846917550931968) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (4934560198724855005506754691989899738073947672760052058350258207392812410617956637434515422628987498879771712583220348727968355845166553970874846917550931968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (885649713426 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1644853399574951668502251563996633246024649224253350686116752735797604136872652212478171807542995832959923904194406782909322785281722184656958282305850310656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1067344731105206703287688623320726221402897981041518124081151499813698408076919122754331922650548925615512671097045125708108294924957556088172678599593132675 : Int) * 885649713426 + (1 : Int) * 4934560198724855005506754691989899738073947672760052058350258207392812410617956637434515422628987498879771712583220348727968355845166553970874846917550931968) * (1644853399574951668502251563996633246024649224253350686116752735797604136872652212478171807542995832959923904194406782909322785281722184656958282305850310656 : Int) = (-355781577033211673148277855682699910431819537861840565153650327761647344960989750267699996652433903880058981874087977440620703280621181125373592767721450369 : Int) * 4934560198724855005506754691989899738073947672760052058350258207392812410617956637434515422628987498879771712583220348727968355845166553970874846917550931968 * 885649713426 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G025082P07LogY * q11EdgeS003G025082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G025082P07LogY) * q11EdgeS003G025082P07LogP6) / ((1 : Rat) - (q11EdgeS003G025082P07LogY ^ 2))))) + ((q11EdgeS003G025082P07LogUp - q11EdgeS003G025082P07LogDown) / q11EdgeS003G025082P07LogDown)) = N3.frac (-355781577033211673148277855682699910431819537861840565153650327761647344960989750267699996652433903880058981874087977440620703280621181125373592767721450369) (1644853399574951668502251563996633246024649224253350686116752735797604136872652212478171807542995832959923904194406782909322785281722184656958282305850310656) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G025082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1644853399574951668502251563996633246024649224253350686116752735797604136872652212478171807542995832959923904194406782909322785281722184656958282305850310656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (784327220714069208384633810041729567539524662138629286821724288843919819294286829222761062404153744201623870942309752897893326416836826637725011017728000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-355781577033211673148277855682699910431819537861840565153650327761647344960989750267699996652433903880058981874087977440620703280621181125373592767721450369 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 1644853399574951668502251563996633246024649224253350686116752735797604136872652212478171807542995832959923904194406782909322785281722184656958282305850310656) * (784327220714069208384633810041729567539524662138629286821724288843919819294286829222761062404153744201623870942309752897893326416836826637725011017728000000000000000000000 : Int) = (374004325540832147733019896151563916290369755780265329746579218756987915414910604179639658584541597286935078314916844002590310634741190888618380059184087532423733135159179 : Int) * 1644853399574951668502251563996633246024649224253350686116752735797604136872652212478171807542995832959923904194406782909322785281722184656958282305850310656 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G025082P07LogY * q11EdgeS003G025082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G025082P07LogY) * q11EdgeS003G025082P07LogP6) / ((1 : Rat) - (q11EdgeS003G025082P07LogY ^ 2))))) + ((q11EdgeS003G025082P07LogUp - q11EdgeS003G025082P07LogDown) / q11EdgeS003G025082P07LogDown)) + ((q11EdgeS003G025082P07LogK : Rat) * L2.hi)) = N3.frac (374004325540832147733019896151563916290369755780265329746579218756987915414910604179639658584541597286935078314916844002590310634741190888618380059184087532423733135159179) (784327220714069208384633810041729567539524662138629286821724288843919819294286829222761062404153744201623870942309752897893326416836826637725011017728000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2352981662142207625153901430125188702618573986415887860465172866531759457882860487668283187212461232604871612826929258693679979250510479913175033053184000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (524299162273 : Int) * 2352981662142207625153901430125188702618573986415887860465172866531759457882860487668283187212461232604871612826929258693679979250510479913175033053184000000000000000000000 ≤ (1122012976617332753449690140650432878368077617344702569737194794582100334290622651524770274071966427295894257247366125694926105814530116719180977393692721480570609821643103 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1427985537885563357122759194551976994865486322912755108227561512107881981164250261701603924108672563744602283341506347576159960397085530270285535338359962299781214453628928 rfl
  have hInt115 : (1122012976617332753449690140650432878368077617344702569737194794582100334290622651524770274071966427295894257247366125694926105814530116719180977393692721480570609821643103 : Int) * 1099511627776 < ((524299162273 : Int)+1) * 2352981662142207625153901430125188702618573986415887860465172866531759457882860487668283187212461232604871612826929258693679979250510479913175033053184000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 924996124256644268031142235573211707753087663503132752237611354423877476718610225966679263103788668860269329485422911117520018853424949642889497714824037700218785546371071 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G025082P07LogY * q11EdgeS003G025082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G025082P07LogY) * q11EdgeS003G025082P07LogP6) / ((1 : Rat) - (q11EdgeS003G025082P07LogY ^ 2))))) + ((q11EdgeS003G025082P07LogK : Rat) * L2.lo))) = N3.frac (524299162273) 1099511627776 := root129_rdn_cert (524299162273 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (784327220714069208384633810041729567539524662138629286821724288843919819294286829222761062404153744201623870942309752897893326416836826637725011017728000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((524299162277 : Int)-1) * 784327220714069208384633810041729567539524662138629286821724288843919819294286829222761062404153744201623870942309752897893326416836826637725011017728000000000000000000000 < (374004325540832147733019896151563916290369755780265329746579218756987915414910604179639658584541597286935078314916844002590310634741190888618380059184087532423733135159179 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15525824372832485895590745417310772353848027289339184521160480501474748725328917204657116120865322170916122498701200891201582476069955498054716383557998013496719157755903 rfl
  have hInt119 : (374004325540832147733019896151563916290369755780265329746579218756987915414910604179639658584541597286935078314916844002590310634741190888618380059184087532423733135159179 : Int) * 1099511627776 ≤ (524299162277 : Int) * 784327220714069208384633810041729567539524662138629286821724288843919819294286829222761062404153744201623870942309752897893326416836826637725011017728000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 768801396341236722489043064624418795185676634849290102300563808342445070568957912018103946283288422030707748443608552006691743940766871139670294634170001986503280842244096 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G025082P07LogY * q11EdgeS003G025082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G025082P07LogY) * q11EdgeS003G025082P07LogP6) / ((1 : Rat) - (q11EdgeS003G025082P07LogY ^ 2))))) + ((q11EdgeS003G025082P07LogUp - q11EdgeS003G025082P07LogDown) / q11EdgeS003G025082P07LogDown)) + ((q11EdgeS003G025082P07LogK : Rat) * L2.hi))) = N3.frac (524299162277) 1099511627776 := root129_rup_cert (524299162277 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G025082P07LogPositive.lo = N3.frac (524299162273) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G025082P07LogPositive.hi = N3.frac (524299162277) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (524299162273 : Int) * 1099511627776 = (524299162273 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G025082P07LogY * q11EdgeS003G025082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G025082P07LogY) * q11EdgeS003G025082P07LogP6) / ((1 : Rat) - (q11EdgeS003G025082P07LogY ^ 2))))) + ((q11EdgeS003G025082P07LogK : Rat) * L2.lo))) = q11EdgeS003G025082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (524299162277 : Int) * 1099511627776 = (524299162277 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G025082P07LogY * q11EdgeS003G025082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G025082P07LogY) * q11EdgeS003G025082P07LogP6) / ((1 : Rat) - (q11EdgeS003G025082P07LogY ^ 2))))) + ((q11EdgeS003G025082P07LogUp - q11EdgeS003G025082P07LogDown) / q11EdgeS003G025082P07LogDown)) + ((q11EdgeS003G025082P07LogK : Rat) * L2.hi))) = q11EdgeS003G025082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G025082P07LogValue : QI := ⟨((524299162273 : Rat) / 1099511627776), ((524299162277 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G025082P07LogValue_exact : logI q11EdgeS003G025082P07LogArgument = q11EdgeS003G025082P07LogValue := by
  refine q11LogI082_exact q11EdgeS003G025082P07LogArgument q11EdgeS003G025082P07LogK q11EdgeS003G025082P07LogPositive q11EdgeS003G025082P07LogValue q11EdgeS003G025082P07LogK_exact q11EdgeS003G025082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G025082P07LogArgument = N3.frac (661003854924254324764716292923692561764889) (410309749710390494114106280142449031640625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (410309749710390494114106280142449031640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 410309749710390494114106280142449031640624 rfl
  have hInt7 : (0 : Int) * 410309749710390494114106280142449031640625 < (661003854924254324764716292923692561764889 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 661003854924254324764716292923692561764888 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G025082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G025082P07LogPositive.lo = N3.frac (524299162273) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G025082P07LogPositive.hi = N3.frac (524299162277) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G025082P07LogValue.lo = N3.frac (524299162273) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G025082P07LogValue.hi = N3.frac (524299162277) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (524299162273 : Int) * 1099511627776 = (524299162273 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G025082P07LogPositive.lo = q11EdgeS003G025082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (524299162277 : Int) * 1099511627776 = (524299162277 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G025082P07LogPositive.hi = q11EdgeS003G025082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G025082P07AtanMagnitude : Rat := ((781040217894281980667 : Rat) / 225787583706250000000)
def q11EdgeS003G025082P07AtanReduced : Rat := ((225787583706250000000 : Rat) / 781040217894281980667)
def q11EdgeS003G025082P07AtanRatio : Rat := ((122110116930718019333 : Rat) / 3349948455283377922668)
def q11EdgeS003G025082P07AtanDown : Rat := ((40078674411 : Rat) / 1099511627776)
def q11EdgeS003G025082P07AtanUp : Rat := ((10019668603 : Rat) / 274877906944)
def q11EdgeS003G025082P07AtanIndex : Nat := 1
theorem q11EdgeS003G025082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G025082P07AtanArgument = q11EdgeS003G025082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS003G025082P07AtanArgument = N3.frac (781040217894281980667) (225787583706250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (225787583706250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 225787583706249999999 rfl
  have hInt5 : (0 : Int) * 225787583706250000000 ≤ (781040217894281980667 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 781040217894281980667 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G025082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G025082P07AtanMagnitude = N3.frac (781040217894281980667) (225787583706250000000) := rfl
  have hInt8 : (225787583706250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (225787583706250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (781040217894281980667 : Int) * 225787583706250000000 = (781040217894281980667 : Int) * 225787583706250000000 := rfl
  have hBridge11 : q11EdgeS003G025082P07AtanArgument = q11EdgeS003G025082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G025082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS003G025082P07AtanMagnitude = q11EdgeS003G025082P07AtanReduced := by
  have hBridge1 : q11EdgeS003G025082P07AtanMagnitude = N3.frac (781040217894281980667) (225787583706250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (225787583706250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 225787583706249999999 rfl
  have hInt5 : (1 : Int) * 225787583706250000000 < (781040217894281980667 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 555252634188031980666 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G025082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (225787583706250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (781040217894281980667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (781040217894281980667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 225787583706250000000 * (781040217894281980667 : Int) = (225787583706250000000 : Int) * 1 * (781040217894281980667 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G025082P07AtanMagnitude) = N3.frac (225787583706250000000) (781040217894281980667) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G025082P07AtanReduced = N3.frac (225787583706250000000) (781040217894281980667) := rfl
  have hInt14 : (781040217894281980667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (781040217894281980667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (225787583706250000000 : Int) * 781040217894281980667 = (225787583706250000000 : Int) * 781040217894281980667 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G025082P07AtanMagnitude) = q11EdgeS003G025082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G025082P07AtanIndex_exact : atIdx q11EdgeS003G025082P07AtanReduced = q11EdgeS003G025082P07AtanIndex := by
  have hBridge1 : q11EdgeS003G025082P07AtanReduced = N3.frac (225787583706250000000) (781040217894281980667) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (781040217894281980667 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 781040217894281980666 rfl
  have hInt12 : (1 : Int) * 781040217894281980667 ≤ (225787583706250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1025260451755718019333 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G025082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (781040217894281980667 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 781040217894281980666 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (225787583706250000000 : Int) * 8 < (3 : Int) * 781040217894281980667 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 536819984032845942000 rfl
  have hBridge25 : q11EdgeS003G025082P07AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G025082P07AtanIndex]
theorem q11EdgeS003G025082P07AtanRatio_exact : (q11EdgeS003G025082P07AtanReduced - (q11EdgeS003G025082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS003G025082P07AtanReduced * ((q11EdgeS003G025082P07AtanIndex : Rat) / 4)) = q11EdgeS003G025082P07AtanRatio := by
  have hBridge1 : q11EdgeS003G025082P07AtanReduced = N3.frac (225787583706250000000) (781040217894281980667) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G025082P07AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G025082P07AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G025082P07AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G025082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (781040217894281980667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3124160871577127922668 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((225787583706250000000 : Int) * 4 - (1 : Int) * 781040217894281980667) * (3124160871577127922668 : Int) = (122110116930718019333 : Int) * 781040217894281980667 * 4 := rfl
  have hBridge16 : (q11EdgeS003G025082P07AtanReduced - ((q11EdgeS003G025082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (122110116930718019333) (3124160871577127922668) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (781040217894281980667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (781040217894281980667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (225787583706250000000 : Int) * (1 : Int) * (781040217894281980667 : Int) = (56446895926562500000 : Int) * 781040217894281980667 * 4 := rfl
  have hBridge22 : (q11EdgeS003G025082P07AtanReduced * ((q11EdgeS003G025082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (56446895926562500000) (781040217894281980667) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (781040217894281980667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (781040217894281980667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 781040217894281980667 + (56446895926562500000 : Int) * 1) * (781040217894281980667 : Int) = (837487113820844480667 : Int) * 1 * 781040217894281980667 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G025082P07AtanReduced * ((q11EdgeS003G025082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (837487113820844480667) (781040217894281980667) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3124160871577127922668 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (781040217894281980667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3349948455283377922668 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (837487113820844480667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (122110116930718019333 : Int) * 781040217894281980667 * (3349948455283377922668 : Int) = (122110116930718019333 : Int) * 3124160871577127922668 * (837487113820844480667 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G025082P07AtanReduced - ((q11EdgeS003G025082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G025082P07AtanReduced * ((q11EdgeS003G025082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (122110116930718019333) (3349948455283377922668) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G025082P07AtanRatio = N3.frac (122110116930718019333) (3349948455283377922668) := rfl
  have hInt35 : (3349948455283377922668 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3349948455283377922668 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (122110116930718019333 : Int) * 3349948455283377922668 = (122110116930718019333 : Int) * 3349948455283377922668 := rfl
  have hBridge38 : ((q11EdgeS003G025082P07AtanReduced - ((q11EdgeS003G025082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G025082P07AtanReduced * ((q11EdgeS003G025082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G025082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G025082P07AtanDown_exact : rdn q11EdgeS003G025082P07AtanRatio = q11EdgeS003G025082P07AtanDown := by
  have hBridge1 : q11EdgeS003G025082P07AtanRatio = N3.frac (122110116930718019333) (3349948455283377922668) := rfl
  have hInt2 : 0 < (3349948455283377922668 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (40078674411 : Int) * 3349948455283377922668 ≤ (122110116930718019333 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1476569950405159344860 rfl
  have hInt4 : (122110116930718019333 : Int) * 1099511627776 < ((40078674411 : Int)+1) * 3349948455283377922668 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1873378504878218577807 rfl
  have hBridge5 : (rdn q11EdgeS003G025082P07AtanRatio) = N3.frac (40078674411) 1099511627776 := root129_rdn_cert (40078674411 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G025082P07AtanDown = N3.frac (40078674411) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (40078674411 : Int) * 1099511627776 = (40078674411 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G025082P07AtanRatio) = q11EdgeS003G025082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G025082P07AtanUp_exact : rup q11EdgeS003G025082P07AtanRatio = q11EdgeS003G025082P07AtanUp := by
  have hBridge1 : q11EdgeS003G025082P07AtanRatio = N3.frac (122110116930718019333) (3349948455283377922668) := rfl
  have hInt2 : 0 < (3349948455283377922668 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((40078674412 : Int)-1) * 3349948455283377922668 < (122110116930718019333 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1476569950405159344859 rfl
  have hInt4 : (122110116930718019333 : Int) * 1099511627776 ≤ (40078674412 : Int) * 3349948455283377922668 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1873378504878218577808 rfl
  have hBridge5 : (rup q11EdgeS003G025082P07AtanRatio) = N3.frac (40078674412) 1099511627776 := root129_rup_cert (40078674412 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G025082P07AtanUp = N3.frac (10019668603) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (40078674412 : Int) * 274877906944 = (10019668603 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G025082P07AtanRatio) = q11EdgeS003G025082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G025082P07AtanH0 : Rat := ((993726237437084835628750717936425651778332023758812612993917170072695372737346610403335787524327291356870685457187010734997 : Rat) / (385 * 2 ^ 400))
def q11EdgeS003G025082P07AtanH1 : Rat := ((821700032370896259778111343173255289868553946552375708119503295232141343281989184468945969497432009 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS003G025082P07AtanH2 : Rat := ((135918238712478652815514918802667575792435585282770903716590328596206647077 : Rat) / (385 * 2 ^ 240))
def q11EdgeS003G025082P07AtanH3 : Rat := ((16059922058245350560036095153708795416355934014935 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G025082P07AtanH4 : Rat := ((13283727314478034405995647 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G025082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G025082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G025082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G025082P07AtanP1 : Rat := ((1606300142542946196921 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G025082P07AtanP2 : Rat := ((2580200147933489270719915098314977309880241 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G025082P07AtanP3 : Rat := ((4144575865414894679728365661442227715993533867068106168912937961 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G025082P07AtanP4 : Rat := ((6657432803395999916940297683548846754203655308106057362947770841296629364677762218081 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G025082P07AtanP5 : Rat := ((10693835261065080570674158023053550115106042910260123212616108189494197568839880801153628674469820372728601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G025082P07AtanP6 : Rat := ((17177509104179623177410315747883339283209657950333436964113919565402681091633312682754364878597469557690848011124342616634837521 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G025082P07AtanH6_exact : hsum (-q11EdgeS003G025082P07AtanDown ^ 2) 6 0 = q11EdgeS003G025082P07AtanH6 := by
  have hBridge1 : q11EdgeS003G025082P07AtanDown = N3.frac (40078674411) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40078674411 : Int) * (40078674411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1606300142542946196921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G025082P07AtanDown * q11EdgeS003G025082P07AtanDown) = N3.frac (1606300142542946196921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P07AtanDown ^ 2) = (q11EdgeS003G025082P07AtanDown * q11EdgeS003G025082P07AtanDown) := pow_two q11EdgeS003G025082P07AtanDown
  have hBridge8 : (q11EdgeS003G025082P07AtanDown ^ 2) = N3.frac (1606300142542946196921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082P07AtanDown ^ 2)) = N3.frac (-1606300142542946196921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1606300142542946196921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G025082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G025082P07AtanH5_exact : hsum (-q11EdgeS003G025082P07AtanDown ^ 2) 5 1 = q11EdgeS003G025082P07AtanH5 := by
  have hBridge1 : q11EdgeS003G025082P07AtanDown = N3.frac (40078674411) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40078674411 : Int) * (40078674411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1606300142542946196921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G025082P07AtanDown * q11EdgeS003G025082P07AtanDown) = N3.frac (1606300142542946196921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P07AtanDown ^ 2) = (q11EdgeS003G025082P07AtanDown * q11EdgeS003G025082P07AtanDown) := pow_two q11EdgeS003G025082P07AtanDown
  have hBridge8 : (q11EdgeS003G025082P07AtanDown ^ 2) = N3.frac (1606300142542946196921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082P07AtanDown ^ 2)) = N3.frac (-1606300142542946196921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1606300142542946196921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G025082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1606300142542946196921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G025082P07AtanDown ^ 2)) * q11EdgeS003G025082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G025082P07AtanDown ^ 2)) * q11EdgeS003G025082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G025082P07AtanDown ^ 2)) * q11EdgeS003G025082P07AtanH6)) = q11EdgeS003G025082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G025082P07AtanDown ^ 2) 5 0 q11EdgeS003G025082P07AtanH6 q11EdgeS003G025082P07AtanH5 q11EdgeS003G025082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b6cff5cf54c29be9 : q11EdgeS003G025082P07AtanH4 = N3.frac (13283727314478034405995647) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G025082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P07AtanH4_exact : hsum (-q11EdgeS003G025082P07AtanDown ^ 2) 4 2 = q11EdgeS003G025082P07AtanH4 := by
  have hBridge1 : q11EdgeS003G025082P07AtanDown = N3.frac (40078674411) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40078674411 : Int) * (40078674411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1606300142542946196921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G025082P07AtanDown * q11EdgeS003G025082P07AtanDown) = N3.frac (1606300142542946196921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P07AtanDown ^ 2) = (q11EdgeS003G025082P07AtanDown * q11EdgeS003G025082P07AtanDown) := pow_two q11EdgeS003G025082P07AtanDown
  have hBridge8 : (q11EdgeS003G025082P07AtanDown ^ 2) = N3.frac (1606300142542946196921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082P07AtanDown ^ 2)) = N3.frac (-1606300142542946196921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1606300142542946196921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082P07AtanH4 = N3.frac (13283727314478034405995647) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b6cff5cf54c29be9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G025082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1606300142542946196921 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1606300142542946196921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G025082P07AtanDown ^ 2)) * q11EdgeS003G025082P07AtanH5) = N3.frac (-1606300142542946196921) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1606300142542946196921 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13283727314478034405995647 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G025082P07AtanDown ^ 2)) * q11EdgeS003G025082P07AtanH5)) = N3.frac (13283727314478034405995647) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13283727314478034405995647 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13283727314478034405995647 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G025082P07AtanDown ^ 2)) * q11EdgeS003G025082P07AtanH5)) = q11EdgeS003G025082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G025082P07AtanDown ^ 2) 4 1 q11EdgeS003G025082P07AtanH5 q11EdgeS003G025082P07AtanH4 q11EdgeS003G025082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_13361e37f8be26e5 : q11EdgeS003G025082P07AtanH3 = N3.frac (16059922058245350560036095153708795416355934014935) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G025082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P07AtanH3_exact : hsum (-q11EdgeS003G025082P07AtanDown ^ 2) 3 3 = q11EdgeS003G025082P07AtanH3 := by
  have hBridge1 : q11EdgeS003G025082P07AtanDown = N3.frac (40078674411) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40078674411 : Int) * (40078674411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1606300142542946196921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G025082P07AtanDown * q11EdgeS003G025082P07AtanDown) = N3.frac (1606300142542946196921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P07AtanDown ^ 2) = (q11EdgeS003G025082P07AtanDown * q11EdgeS003G025082P07AtanDown) := pow_two q11EdgeS003G025082P07AtanDown
  have hBridge8 : (q11EdgeS003G025082P07AtanDown ^ 2) = N3.frac (1606300142542946196921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082P07AtanDown ^ 2)) = N3.frac (-1606300142542946196921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1606300142542946196921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082P07AtanH3 = N3.frac (16059922058245350560036095153708795416355934014935) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_13361e37f8be26e5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G025082P07AtanH4 = N3.frac (13283727314478034405995647) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b6cff5cf54c29be9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1606300142542946196921 : Int) * (13283727314478034405995647 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-2370850342083077172062572310045399979903422543 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G025082P07AtanDown ^ 2)) * q11EdgeS003G025082P07AtanH4) = N3.frac (-2370850342083077172062572310045399979903422543) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-2370850342083077172062572310045399979903422543 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16059922058245350560036095153708795416355934014935 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G025082P07AtanDown ^ 2)) * q11EdgeS003G025082P07AtanH4)) = N3.frac (16059922058245350560036095153708795416355934014935) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16059922058245350560036095153708795416355934014935 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16059922058245350560036095153708795416355934014935 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G025082P07AtanDown ^ 2)) * q11EdgeS003G025082P07AtanH4)) = q11EdgeS003G025082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G025082P07AtanDown ^ 2) 3 2 q11EdgeS003G025082P07AtanH4 q11EdgeS003G025082P07AtanH3 q11EdgeS003G025082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d7f1a36a2db287e9 : q11EdgeS003G025082P07AtanH2 = N3.frac (135918238712478652815514918802667575792435585282770903716590328596206647077) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G025082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P07AtanH2_exact : hsum (-q11EdgeS003G025082P07AtanDown ^ 2) 2 4 = q11EdgeS003G025082P07AtanH2 := by
  have hBridge1 : q11EdgeS003G025082P07AtanDown = N3.frac (40078674411) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40078674411 : Int) * (40078674411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1606300142542946196921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G025082P07AtanDown * q11EdgeS003G025082P07AtanDown) = N3.frac (1606300142542946196921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P07AtanDown ^ 2) = (q11EdgeS003G025082P07AtanDown * q11EdgeS003G025082P07AtanDown) := pow_two q11EdgeS003G025082P07AtanDown
  have hBridge8 : (q11EdgeS003G025082P07AtanDown ^ 2) = N3.frac (1606300142542946196921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082P07AtanDown ^ 2)) = N3.frac (-1606300142542946196921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1606300142542946196921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082P07AtanH2 = N3.frac (135918238712478652815514918802667575792435585282770903716590328596206647077) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d7f1a36a2db287e9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G025082P07AtanH3 = N3.frac (16059922058245350560036095153708795416355934014935) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_13361e37f8be26e5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1606300142542946196921 : Int) * (16059922058245350560036095153708795416355934014935 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-25797055091388112479797750907429985256134955330351211754669780665015135 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G025082P07AtanDown ^ 2)) * q11EdgeS003G025082P07AtanH3) = N3.frac (-25797055091388112479797750907429985256134955330351211754669780665015135) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-25797055091388112479797750907429985256134955330351211754669780665015135 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135918238712478652815514918802667575792435585282770903716590328596206647077 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G025082P07AtanDown ^ 2)) * q11EdgeS003G025082P07AtanH3)) = N3.frac (135918238712478652815514918802667575792435585282770903716590328596206647077) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135918238712478652815514918802667575792435585282770903716590328596206647077 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135918238712478652815514918802667575792435585282770903716590328596206647077 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G025082P07AtanDown ^ 2)) * q11EdgeS003G025082P07AtanH3)) = q11EdgeS003G025082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G025082P07AtanDown ^ 2) 2 3 q11EdgeS003G025082P07AtanH3 q11EdgeS003G025082P07AtanH2 q11EdgeS003G025082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_46901ee55201f12f : q11EdgeS003G025082P07AtanH1 = N3.frac (821700032370896259778111343173255289868553946552375708119503295232141343281989184468945969497432009) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G025082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P07AtanH1_exact : hsum (-q11EdgeS003G025082P07AtanDown ^ 2) 1 5 = q11EdgeS003G025082P07AtanH1 := by
  have hBridge1 : q11EdgeS003G025082P07AtanDown = N3.frac (40078674411) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40078674411 : Int) * (40078674411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1606300142542946196921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G025082P07AtanDown * q11EdgeS003G025082P07AtanDown) = N3.frac (1606300142542946196921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P07AtanDown ^ 2) = (q11EdgeS003G025082P07AtanDown * q11EdgeS003G025082P07AtanDown) := pow_two q11EdgeS003G025082P07AtanDown
  have hBridge8 : (q11EdgeS003G025082P07AtanDown ^ 2) = N3.frac (1606300142542946196921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082P07AtanDown ^ 2)) = N3.frac (-1606300142542946196921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1606300142542946196921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082P07AtanH1 = N3.frac (821700032370896259778111343173255289868553946552375708119503295232141343281989184468945969497432009) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_46901ee55201f12f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G025082P07AtanH2 = N3.frac (135918238712478652815514918802667575792435585282770903716590328596206647077) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d7f1a36a2db287e9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1606300142542946196921 : Int) * (135918238712478652815514918802667575792435585282770903716590328596206647077 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-218325486218040647990671234007424751162431518311869436702574593137750381185809096631477991049917 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G025082P07AtanDown ^ 2)) * q11EdgeS003G025082P07AtanH2) = N3.frac (-218325486218040647990671234007424751162431518311869436702574593137750381185809096631477991049917) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-218325486218040647990671234007424751162431518311869436702574593137750381185809096631477991049917 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (821700032370896259778111343173255289868553946552375708119503295232141343281989184468945969497432009 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G025082P07AtanDown ^ 2)) * q11EdgeS003G025082P07AtanH2)) = N3.frac (821700032370896259778111343173255289868553946552375708119503295232141343281989184468945969497432009) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (821700032370896259778111343173255289868553946552375708119503295232141343281989184468945969497432009 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (821700032370896259778111343173255289868553946552375708119503295232141343281989184468945969497432009 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G025082P07AtanDown ^ 2)) * q11EdgeS003G025082P07AtanH2)) = q11EdgeS003G025082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G025082P07AtanDown ^ 2) 1 4 q11EdgeS003G025082P07AtanH2 q11EdgeS003G025082P07AtanH1 q11EdgeS003G025082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_aec188e9a06d606c : q11EdgeS003G025082P07AtanH0 = N3.frac (993726237437084835628750717936425651778332023758812612993917170072695372737346610403335787524327291356870685457187010734997) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G025082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P07AtanH0_exact : hsum (-q11EdgeS003G025082P07AtanDown ^ 2) 0 6 = q11EdgeS003G025082P07AtanH0 := by
  have hBridge1 : q11EdgeS003G025082P07AtanDown = N3.frac (40078674411) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40078674411 : Int) * (40078674411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1606300142542946196921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G025082P07AtanDown * q11EdgeS003G025082P07AtanDown) = N3.frac (1606300142542946196921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P07AtanDown ^ 2) = (q11EdgeS003G025082P07AtanDown * q11EdgeS003G025082P07AtanDown) := pow_two q11EdgeS003G025082P07AtanDown
  have hBridge8 : (q11EdgeS003G025082P07AtanDown ^ 2) = N3.frac (1606300142542946196921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082P07AtanDown ^ 2)) = N3.frac (-1606300142542946196921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1606300142542946196921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082P07AtanH0 = N3.frac (993726237437084835628750717936425651778332023758812612993917170072695372737346610403335787524327291356870685457187010734997) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_aec188e9a06d606c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G025082P07AtanH1 = N3.frac (821700032370896259778111343173255289868553946552375708119503295232141343281989184468945969497432009) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_46901ee55201f12f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1606300142542946196921 : Int) * (821700032370896259778111343173255289868553946552375708119503295232141343281989184468945969497432009 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-439965626374971388778163284733919838604706480438439445886682195453961739137249529077673488525773745952035752320774214763 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G025082P07AtanDown ^ 2)) * q11EdgeS003G025082P07AtanH1) = N3.frac (-439965626374971388778163284733919838604706480438439445886682195453961739137249529077673488525773745952035752320774214763) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-439965626374971388778163284733919838604706480438439445886682195453961739137249529077673488525773745952035752320774214763 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993726237437084835628750717936425651778332023758812612993917170072695372737346610403335787524327291356870685457187010734997 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G025082P07AtanDown ^ 2)) * q11EdgeS003G025082P07AtanH1)) = N3.frac (993726237437084835628750717936425651778332023758812612993917170072695372737346610403335787524327291356870685457187010734997) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993726237437084835628750717936425651778332023758812612993917170072695372737346610403335787524327291356870685457187010734997 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993726237437084835628750717936425651778332023758812612993917170072695372737346610403335787524327291356870685457187010734997 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G025082P07AtanDown ^ 2)) * q11EdgeS003G025082P07AtanH1)) = q11EdgeS003G025082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G025082P07AtanDown ^ 2) 0 5 q11EdgeS003G025082P07AtanH1 q11EdgeS003G025082P07AtanH0 q11EdgeS003G025082P07AtanH1_exact hBridge33
theorem q11EdgeS003G025082P07AtanP0_exact : (q11EdgeS003G025082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G025082P07AtanP0 := by
  have hBridge1 : q11EdgeS003G025082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G025082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d6acfa0748a91532 : q11EdgeS003G025082P07AtanP1 = N3.frac (1606300142542946196921) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G025082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P07AtanP1_exact : (q11EdgeS003G025082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G025082P07AtanP1 := by
  have hBridge1 : q11EdgeS003G025082P07AtanP1 = N3.frac (1606300142542946196921) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d6acfa0748a91532
  have hBridge2 : q11EdgeS003G025082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G025082P07AtanDown = N3.frac (40078674411) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40078674411 : Int) * (40078674411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1606300142542946196921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G025082P07AtanDown * q11EdgeS003G025082P07AtanDown) = N3.frac (1606300142542946196921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P07AtanDown ^ 2) = (q11EdgeS003G025082P07AtanDown * q11EdgeS003G025082P07AtanDown) := pow_two q11EdgeS003G025082P07AtanDown
  have hBridge10 : (q11EdgeS003G025082P07AtanDown ^ 2) = N3.frac (1606300142542946196921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1606300142542946196921 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1606300142542946196921 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082P07AtanP0 * (q11EdgeS003G025082P07AtanDown ^ 2)) = N3.frac (1606300142542946196921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1606300142542946196921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1606300142542946196921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G025082P07AtanP0 * (q11EdgeS003G025082P07AtanDown ^ 2)) = q11EdgeS003G025082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P07AtanDown ^ 2) 0 q11EdgeS003G025082P07AtanP0 q11EdgeS003G025082P07AtanP1 q11EdgeS003G025082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8b9d4baa55092ac7 : q11EdgeS003G025082P07AtanP2 = N3.frac (2580200147933489270719915098314977309880241) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G025082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P07AtanP2_exact : (q11EdgeS003G025082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G025082P07AtanP2 := by
  have hBridge1 : q11EdgeS003G025082P07AtanP2 = N3.frac (2580200147933489270719915098314977309880241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8b9d4baa55092ac7
  have hBridge2 : q11EdgeS003G025082P07AtanP1 = N3.frac (1606300142542946196921) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d6acfa0748a91532
  have hBridge3 : q11EdgeS003G025082P07AtanDown = N3.frac (40078674411) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40078674411 : Int) * (40078674411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1606300142542946196921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G025082P07AtanDown * q11EdgeS003G025082P07AtanDown) = N3.frac (1606300142542946196921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P07AtanDown ^ 2) = (q11EdgeS003G025082P07AtanDown * q11EdgeS003G025082P07AtanDown) := pow_two q11EdgeS003G025082P07AtanDown
  have hBridge10 : (q11EdgeS003G025082P07AtanDown ^ 2) = N3.frac (1606300142542946196921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1606300142542946196921 : Int) * (1606300142542946196921 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (2580200147933489270719915098314977309880241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082P07AtanP1 * (q11EdgeS003G025082P07AtanDown ^ 2)) = N3.frac (2580200147933489270719915098314977309880241) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2580200147933489270719915098314977309880241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (2580200147933489270719915098314977309880241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G025082P07AtanP1 * (q11EdgeS003G025082P07AtanDown ^ 2)) = q11EdgeS003G025082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P07AtanDown ^ 2) 1 q11EdgeS003G025082P07AtanP1 q11EdgeS003G025082P07AtanP2 q11EdgeS003G025082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_06fabbc81fba4611 : q11EdgeS003G025082P07AtanP3 = N3.frac (4144575865414894679728365661442227715993533867068106168912937961) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G025082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P07AtanP3_exact : (q11EdgeS003G025082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G025082P07AtanP3 := by
  have hBridge1 : q11EdgeS003G025082P07AtanP3 = N3.frac (4144575865414894679728365661442227715993533867068106168912937961) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_06fabbc81fba4611
  have hBridge2 : q11EdgeS003G025082P07AtanP2 = N3.frac (2580200147933489270719915098314977309880241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8b9d4baa55092ac7
  have hBridge3 : q11EdgeS003G025082P07AtanDown = N3.frac (40078674411) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40078674411 : Int) * (40078674411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1606300142542946196921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G025082P07AtanDown * q11EdgeS003G025082P07AtanDown) = N3.frac (1606300142542946196921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P07AtanDown ^ 2) = (q11EdgeS003G025082P07AtanDown * q11EdgeS003G025082P07AtanDown) := pow_two q11EdgeS003G025082P07AtanDown
  have hBridge10 : (q11EdgeS003G025082P07AtanDown ^ 2) = N3.frac (1606300142542946196921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2580200147933489270719915098314977309880241 : Int) * (1606300142542946196921 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (4144575865414894679728365661442227715993533867068106168912937961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082P07AtanP2 * (q11EdgeS003G025082P07AtanDown ^ 2)) = N3.frac (4144575865414894679728365661442227715993533867068106168912937961) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4144575865414894679728365661442227715993533867068106168912937961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (4144575865414894679728365661442227715993533867068106168912937961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G025082P07AtanP2 * (q11EdgeS003G025082P07AtanDown ^ 2)) = q11EdgeS003G025082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P07AtanDown ^ 2) 2 q11EdgeS003G025082P07AtanP2 q11EdgeS003G025082P07AtanP3 q11EdgeS003G025082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_cff4d1e5c366e28d : q11EdgeS003G025082P07AtanP4 = N3.frac (6657432803395999916940297683548846754203655308106057362947770841296629364677762218081) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G025082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P07AtanP4_exact : (q11EdgeS003G025082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G025082P07AtanP4 := by
  have hBridge1 : q11EdgeS003G025082P07AtanP4 = N3.frac (6657432803395999916940297683548846754203655308106057362947770841296629364677762218081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cff4d1e5c366e28d
  have hBridge2 : q11EdgeS003G025082P07AtanP3 = N3.frac (4144575865414894679728365661442227715993533867068106168912937961) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_06fabbc81fba4611
  have hBridge3 : q11EdgeS003G025082P07AtanDown = N3.frac (40078674411) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40078674411 : Int) * (40078674411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1606300142542946196921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G025082P07AtanDown * q11EdgeS003G025082P07AtanDown) = N3.frac (1606300142542946196921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P07AtanDown ^ 2) = (q11EdgeS003G025082P07AtanDown * q11EdgeS003G025082P07AtanDown) := pow_two q11EdgeS003G025082P07AtanDown
  have hBridge10 : (q11EdgeS003G025082P07AtanDown ^ 2) = N3.frac (1606300142542946196921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4144575865414894679728365661442227715993533867068106168912937961 : Int) * (1606300142542946196921 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (6657432803395999916940297683548846754203655308106057362947770841296629364677762218081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082P07AtanP3 * (q11EdgeS003G025082P07AtanDown ^ 2)) = N3.frac (6657432803395999916940297683548846754203655308106057362947770841296629364677762218081) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6657432803395999916940297683548846754203655308106057362947770841296629364677762218081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (6657432803395999916940297683548846754203655308106057362947770841296629364677762218081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G025082P07AtanP3 * (q11EdgeS003G025082P07AtanDown ^ 2)) = q11EdgeS003G025082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P07AtanDown ^ 2) 3 q11EdgeS003G025082P07AtanP3 q11EdgeS003G025082P07AtanP4 q11EdgeS003G025082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7bf239c6f749a147 : q11EdgeS003G025082P07AtanP5 = N3.frac (10693835261065080570674158023053550115106042910260123212616108189494197568839880801153628674469820372728601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G025082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P07AtanP5_exact : (q11EdgeS003G025082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G025082P07AtanP5 := by
  have hBridge1 : q11EdgeS003G025082P07AtanP5 = N3.frac (10693835261065080570674158023053550115106042910260123212616108189494197568839880801153628674469820372728601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7bf239c6f749a147
  have hBridge2 : q11EdgeS003G025082P07AtanP4 = N3.frac (6657432803395999916940297683548846754203655308106057362947770841296629364677762218081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cff4d1e5c366e28d
  have hBridge3 : q11EdgeS003G025082P07AtanDown = N3.frac (40078674411) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40078674411 : Int) * (40078674411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1606300142542946196921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G025082P07AtanDown * q11EdgeS003G025082P07AtanDown) = N3.frac (1606300142542946196921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P07AtanDown ^ 2) = (q11EdgeS003G025082P07AtanDown * q11EdgeS003G025082P07AtanDown) := pow_two q11EdgeS003G025082P07AtanDown
  have hBridge10 : (q11EdgeS003G025082P07AtanDown ^ 2) = N3.frac (1606300142542946196921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6657432803395999916940297683548846754203655308106057362947770841296629364677762218081 : Int) * (1606300142542946196921 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (10693835261065080570674158023053550115106042910260123212616108189494197568839880801153628674469820372728601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082P07AtanP4 * (q11EdgeS003G025082P07AtanDown ^ 2)) = N3.frac (10693835261065080570674158023053550115106042910260123212616108189494197568839880801153628674469820372728601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10693835261065080570674158023053550115106042910260123212616108189494197568839880801153628674469820372728601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (10693835261065080570674158023053550115106042910260123212616108189494197568839880801153628674469820372728601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G025082P07AtanP4 * (q11EdgeS003G025082P07AtanDown ^ 2)) = q11EdgeS003G025082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P07AtanDown ^ 2) 4 q11EdgeS003G025082P07AtanP4 q11EdgeS003G025082P07AtanP5 q11EdgeS003G025082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_af206bda34635de8 : q11EdgeS003G025082P07AtanP6 = N3.frac (17177509104179623177410315747883339283209657950333436964113919565402681091633312682754364878597469557690848011124342616634837521) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G025082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P07AtanP6_exact : (q11EdgeS003G025082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G025082P07AtanP6 := by
  have hBridge1 : q11EdgeS003G025082P07AtanP6 = N3.frac (17177509104179623177410315747883339283209657950333436964113919565402681091633312682754364878597469557690848011124342616634837521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_af206bda34635de8
  have hBridge2 : q11EdgeS003G025082P07AtanP5 = N3.frac (10693835261065080570674158023053550115106042910260123212616108189494197568839880801153628674469820372728601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7bf239c6f749a147
  have hBridge3 : q11EdgeS003G025082P07AtanDown = N3.frac (40078674411) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40078674411 : Int) * (40078674411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1606300142542946196921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G025082P07AtanDown * q11EdgeS003G025082P07AtanDown) = N3.frac (1606300142542946196921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P07AtanDown ^ 2) = (q11EdgeS003G025082P07AtanDown * q11EdgeS003G025082P07AtanDown) := pow_two q11EdgeS003G025082P07AtanDown
  have hBridge10 : (q11EdgeS003G025082P07AtanDown ^ 2) = N3.frac (1606300142542946196921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10693835261065080570674158023053550115106042910260123212616108189494197568839880801153628674469820372728601 : Int) * (1606300142542946196921 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (17177509104179623177410315747883339283209657950333436964113919565402681091633312682754364878597469557690848011124342616634837521 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082P07AtanP5 * (q11EdgeS003G025082P07AtanDown ^ 2)) = N3.frac (17177509104179623177410315747883339283209657950333436964113919565402681091633312682754364878597469557690848011124342616634837521) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17177509104179623177410315747883339283209657950333436964113919565402681091633312682754364878597469557690848011124342616634837521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (17177509104179623177410315747883339283209657950333436964113919565402681091633312682754364878597469557690848011124342616634837521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G025082P07AtanP5 * (q11EdgeS003G025082P07AtanDown ^ 2)) = q11EdgeS003G025082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P07AtanDown ^ 2) 5 q11EdgeS003G025082P07AtanP5 q11EdgeS003G025082P07AtanP6 q11EdgeS003G025082P07AtanP5_exact hBridge19
def q11EdgeS003G025082P07AtanSeries : QI := ⟨((625926171810059945236512836939299804203382007013880850522679442512525968912925909177905443313413049590149040550191051057730588200545593558474078115856531423461 : Rat) / (5005 * 2 ^ 520)), ((625926171825684297260952259882735313711331752333486768734986243154986449803762731229307210437204129950353043852815158890998500741038674678508889006529452605211 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS003G025082P07AtanShifted : QI := ⟨((461049354336896210213218274575860862152401839525121230121691071672135673818462843271037107776012653181172154044257251701978458019759329630177794521524712989286091504670677461 : Rat) / (477313995361328125 * 2 ^ 520)), ((461049354338386264540114726071259308343372656978411052820736283876084431415895562660440013312349203788956178693317948101755801824977782352203723633063743348938795077096236587 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G025082P07AtanPositive : QI := ⟨((2112436532157224505456881788136007186871008766791803009166795085754206363493515732073849536432082724154007913084221284610491888781659117137474473253449028222559529337586653653 : Rat) / (477313995361328125 * 2 ^ 520)), ((2112436532158714559791969899627665728091687591461403898744262444678377890726630388111913016793921972835387321139327556163539326513906788937200968549494136778328187550304626219 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G025082P07AtanValue : QI := ⟨((1417690999813 : Rat) / 1099511627776), ((1417690999815 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_8bd16d4f01f57cba : q11EdgeS003G025082P07AtanSeries.lo = N3.frac (625926171810059945236512836939299804203382007013880850522679442512525968912925909177905443313413049590149040550191051057730588200545593558474078115856531423461) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G025082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_61928158abab09df : q11EdgeS003G025082P07AtanSeries.hi = N3.frac (625926171825684297260952259882735313711331752333486768734986243154986449803762731229307210437204129950353043852815158890998500741038674678508889006529452605211) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G025082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P07AtanSeries_exact : atser q11EdgeS003G025082P07AtanRatio = q11EdgeS003G025082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G025082P07AtanRatio q11EdgeS003G025082P07AtanDown q11EdgeS003G025082P07AtanUp q11EdgeS003G025082P07AtanH0 q11EdgeS003G025082P07AtanP6 q11EdgeS003G025082P07AtanSeries
    q11EdgeS003G025082P07AtanDown_exact q11EdgeS003G025082P07AtanUp_exact q11EdgeS003G025082P07AtanH0_exact q11EdgeS003G025082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G025082P07AtanDown = N3.frac (40078674411) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G025082P07AtanUp = N3.frac (10019668603) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G025082P07AtanH0 = N3.frac (993726237437084835628750717936425651778332023758812612993917170072695372737346610403335787524327291356870685457187010734997) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_aec188e9a06d606c
  have hBridge7 : q11EdgeS003G025082P07AtanP6 = N3.frac (17177509104179623177410315747883339283209657950333436964113919565402681091633312682754364878597469557690848011124342616634837521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_af206bda34635de8
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (40078674411 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40078674411 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G025082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (40078674411 : Int) * (993726237437084835628750717936425651778332023758812612993917170072695372737346610403335787524327291356870685457187010734997 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (39827230323909002224150152494856501494732232324884167108143354182846071045126400618409760416491789252093554610268990883186306566061767 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G025082P07AtanDown * q11EdgeS003G025082P07AtanH0) = N3.frac (39827230323909002224150152494856501494732232324884167108143354182846071045126400618409760416491789252093554610268990883186306566061767) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (40078674411 : Int) * (17177509104179623177410315747883339283209657950333436964113919565402681091633312682754364878597469557690848011124342616634837521 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (688451794578403396588097335012122317543206000042091428971314073374816675578037595213469124658401524731175678432339433768519445484045375131 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G025082P07AtanDown * q11EdgeS003G025082P07AtanP6) = N3.frac (688451794578403396588097335012122317543206000042091428971314073374816675578037595213469124658401524731175678432339433768519445484045375131) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (688451794578403396588097335012122317543206000042091428971314073374816675578037595213469124658401524731175678432339433768519445484045375131 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (688451794578403396588097335012122317543206000042091428971314073374816675578037595213469124658401524731175678432339433768519445484045375131 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G025082P07AtanDown * q11EdgeS003G025082P07AtanP6) / (13 : Rat)) = N3.frac (688451794578403396588097335012122317543206000042091428971314073374816675578037595213469124658401524731175678432339433768519445484045375131) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((39827230323909002224150152494856501494732232324884167108143354182846071045126400618409760416491789252093554610268990883186306566061767 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (688451794578403396588097335012122317543206000042091428971314073374816675578037595213469124658401524731175678432339433768519445484045375131 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (625926171810059945236512836939299804203382007013880850522679442512525968912925909177905443313413049590149040550191051057730588200545593558474078115856531423461 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G025082P07AtanDown * q11EdgeS003G025082P07AtanH0) - ((q11EdgeS003G025082P07AtanDown * q11EdgeS003G025082P07AtanP6) / (13 : Rat))) = N3.frac (625926171810059945236512836939299804203382007013880850522679442512525968912925909177905443313413049590149040550191051057730588200545593558474078115856531423461) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((39827230323909002224150152494856501494732232324884167108143354182846071045126400618409760416491789252093554610268990883186306566061767 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (688451794578403396588097335012122317543206000042091428971314073374816675578037595213469124658401524731175678432339433768519445484045375131 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (625926171810059945766620718764670419576216954973215035030948062544936369220837745676514283508501997904520266537160225100735860593446957560234051138571470274331 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G025082P07AtanDown * q11EdgeS003G025082P07AtanH0) + ((q11EdgeS003G025082P07AtanDown * q11EdgeS003G025082P07AtanP6) / (13 : Rat))) = N3.frac (625926171810059945766620718764670419576216954973215035030948062544936369220837745676514283508501997904520266537160225100735860593446957560234051138571470274331) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((10019668603 : Int) * 1099511627776 - (40078674411 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G025082P07AtanUp - q11EdgeS003G025082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((625926171810059945766620718764670419576216954973215035030948062544936369220837745676514283508501997904520266537160225100735860593446957560234051138571470274331 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (625926171825684297260952259882735313711331752333486768734986243154986449803762731229307210437204129950353043852815158890998500741038674678508889006529452605211 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G025082P07AtanDown * q11EdgeS003G025082P07AtanH0) + ((q11EdgeS003G025082P07AtanDown * q11EdgeS003G025082P07AtanP6) / (13 : Rat))) + (q11EdgeS003G025082P07AtanUp - q11EdgeS003G025082P07AtanDown)) = N3.frac (625926171825684297260952259882735313711331752333486768734986243154986449803762731229307210437204129950353043852815158890998500741038674678508889006529452605211) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G025082P07AtanSeries.lo = N3.frac (625926171810059945236512836939299804203382007013880850522679442512525968912925909177905443313413049590149040550191051057730588200545593558474078115856531423461) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8bd16d4f01f57cba
  have hBridge52 : q11EdgeS003G025082P07AtanSeries.hi = N3.frac (625926171825684297260952259882735313711331752333486768734986243154986449803762731229307210437204129950353043852815158890998500741038674678508889006529452605211) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_61928158abab09df
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (625926171810059945236512836939299804203382007013880850522679442512525968912925909177905443313413049590149040550191051057730588200545593558474078115856531423461 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (625926171810059945236512836939299804203382007013880850522679442512525968912925909177905443313413049590149040550191051057730588200545593558474078115856531423461 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G025082P07AtanDown * q11EdgeS003G025082P07AtanH0) - ((q11EdgeS003G025082P07AtanDown * q11EdgeS003G025082P07AtanP6) / (13 : Rat))) = q11EdgeS003G025082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (625926171825684297260952259882735313711331752333486768734986243154986449803762731229307210437204129950353043852815158890998500741038674678508889006529452605211 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (625926171825684297260952259882735313711331752333486768734986243154986449803762731229307210437204129950353043852815158890998500741038674678508889006529452605211 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G025082P07AtanDown * q11EdgeS003G025082P07AtanH0) + ((q11EdgeS003G025082P07AtanDown * q11EdgeS003G025082P07AtanP6) / (13 : Rat))) + (q11EdgeS003G025082P07AtanUp - q11EdgeS003G025082P07AtanDown)) = q11EdgeS003G025082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f53a1285a36d443f : q11EdgeS003G025082P07AtanShifted.lo = N3.frac (461049354336896210213218274575860862152401839525121230121691071672135673818462843271037107776012653181172154044257251701978458019759329630177794521524712989286091504670677461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G025082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7f5168995d5fdc33 : q11EdgeS003G025082P07AtanShifted.hi = N3.frac (461049354338386264540114726071259308343372656978411052820736283876084431415895562660440013312349203788956178693317948101755801824977782352203723633063743348938795077096236587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G025082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P07AtanShifted_exact : atanS q11EdgeS003G025082P07AtanReduced = q11EdgeS003G025082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G025082P07AtanReduced q11EdgeS003G025082P07AtanRatio q11EdgeS003G025082P07AtanIndex q11EdgeS003G025082P07AtanSeries q11EdgeS003G025082P07AtanShifted
    q11EdgeS003G025082P07AtanIndex_exact q11EdgeS003G025082P07AtanRatio_exact q11EdgeS003G025082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G025082P07AtanSeries.lo = N3.frac (625926171810059945236512836939299804203382007013880850522679442512525968912925909177905443313413049590149040550191051057730588200545593558474078115856531423461) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8bd16d4f01f57cba
  have hBridge9 : q11EdgeS003G025082P07AtanSeries.hi = N3.frac (625926171825684297260952259882735313711331752333486768734986243154986449803762731229307210437204129950353043852815158890998500741038674678508889006529452605211) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_61928158abab09df
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (625926171810059945236512836939299804203382007013880850522679442512525968912925909177905443313413049590149040550191051057730588200545593558474078115856531423461 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (461049354336896210213218274575860862152401839525121230121691071672135673818462843271037107776012653181172154044257251701978458019759329630177794521524712989286091504670677461 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G025082P07AtanSeries.lo) = N3.frac (461049354336896210213218274575860862152401839525121230121691071672135673818462843271037107776012653181172154044257251701978458019759329630177794521524712989286091504670677461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (625926171825684297260952259882735313711331752333486768734986243154986449803762731229307210437204129950353043852815158890998500741038674678508889006529452605211 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (461049354338386264540114726071259308343372656978411052820736283876084431415895562660440013312349203788956178693317948101755801824977782352203723633063743348938795077096236587 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G025082P07AtanSeries.hi) = N3.frac (461049354338386264540114726071259308343372656978411052820736283876084431415895562660440013312349203788956178693317948101755801824977782352203723633063743348938795077096236587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G025082P07AtanShifted.lo = N3.frac (461049354336896210213218274575860862152401839525121230121691071672135673818462843271037107776012653181172154044257251701978458019759329630177794521524712989286091504670677461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f53a1285a36d443f
  have hBridge21 : q11EdgeS003G025082P07AtanShifted.hi = N3.frac (461049354338386264540114726071259308343372656978411052820736283876084431415895562660440013312349203788956178693317948101755801824977782352203723633063743348938795077096236587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7f5168995d5fdc33
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (461049354336896210213218274575860862152401839525121230121691071672135673818462843271037107776012653181172154044257251701978458019759329630177794521524712989286091504670677461 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (461049354336896210213218274575860862152401839525121230121691071672135673818462843271037107776012653181172154044257251701978458019759329630177794521524712989286091504670677461 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G025082P07AtanSeries.lo) = q11EdgeS003G025082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (461049354338386264540114726071259308343372656978411052820736283876084431415895562660440013312349203788956178693317948101755801824977782352203723633063743348938795077096236587 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (461049354338386264540114726071259308343372656978411052820736283876084431415895562660440013312349203788956178693317948101755801824977782352203723633063743348938795077096236587 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G025082P07AtanSeries.hi) = q11EdgeS003G025082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G025082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_29dc1569deb3550a : q11EdgeS003G025082P07AtanPositive.lo = N3.frac (2112436532157224505456881788136007186871008766791803009166795085754206363493515732073849536432082724154007913084221284610491888781659117137474473253449028222559529337586653653) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G025082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1c7b244e0de97776 : q11EdgeS003G025082P07AtanPositive.hi = N3.frac (2112436532158714559791969899627665728091687591461403898744262444678377890726630388111913016793921972835387321139327556163539326513906788937200968549494136778328187550304626219) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G025082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P07AtanPositive_exact : atanP q11EdgeS003G025082P07AtanMagnitude = q11EdgeS003G025082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G025082P07AtanMagnitude q11EdgeS003G025082P07AtanReduced q11EdgeS003G025082P07AtanShifted q11EdgeS003G025082P07AtanPositive
    q11EdgeS003G025082P07AtanReduced_exact q11EdgeS003G025082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G025082P07AtanMagnitude = N3.frac (781040217894281980667) (225787583706250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (225787583706250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 225787583706249999999 rfl
  have hInt7 : (1 : Int) * 225787583706250000000 < (781040217894281980667 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 555252634188031980666 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G025082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G025082P07AtanShifted.lo = N3.frac (461049354336896210213218274575860862152401839525121230121691071672135673818462843271037107776012653181172154044257251701978458019759329630177794521524712989286091504670677461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f53a1285a36d443f
  have hBridge24 : q11EdgeS003G025082P07AtanShifted.hi = N3.frac (461049354338386264540114726071259308343372656978411052820736283876084431415895562660440013312349203788956178693317948101755801824977782352203723633063743348938795077096236587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7f5168995d5fdc33
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (461049354338386264540114726071259308343372656978411052820736283876084431415895562660440013312349203788956178693317948101755801824977782352203723633063743348938795077096236587 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2112436532157224505456881788136007186871008766791803009166795085754206363493515732073849536432082724154007913084221284610491888781659117137474473253449028222559529337586653653 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G025082P07AtanShifted.hi) = N3.frac (2112436532157224505456881788136007186871008766791803009166795085754206363493515732073849536432082724154007913084221284610491888781659117137474473253449028222559529337586653653) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (461049354336896210213218274575860862152401839525121230121691071672135673818462843271037107776012653181172154044257251701978458019759329630177794521524712989286091504670677461 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2112436532158714559791969899627665728091687591461403898744262444678377890726630388111913016793921972835387321139327556163539326513906788937200968549494136778328187550304626219 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G025082P07AtanShifted.lo) = N3.frac (2112436532158714559791969899627665728091687591461403898744262444678377890726630388111913016793921972835387321139327556163539326513906788937200968549494136778328187550304626219) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G025082P07AtanPositive.lo = N3.frac (2112436532157224505456881788136007186871008766791803009166795085754206363493515732073849536432082724154007913084221284610491888781659117137474473253449028222559529337586653653) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_29dc1569deb3550a
  have hBridge46 : q11EdgeS003G025082P07AtanPositive.hi = N3.frac (2112436532158714559791969899627665728091687591461403898744262444678377890726630388111913016793921972835387321139327556163539326513906788937200968549494136778328187550304626219) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1c7b244e0de97776
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2112436532157224505456881788136007186871008766791803009166795085754206363493515732073849536432082724154007913084221284610491888781659117137474473253449028222559529337586653653 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2112436532157224505456881788136007186871008766791803009166795085754206363493515732073849536432082724154007913084221284610491888781659117137474473253449028222559529337586653653 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G025082P07AtanShifted.hi) = q11EdgeS003G025082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2112436532158714559791969899627665728091687591461403898744262444678377890726630388111913016793921972835387321139327556163539326513906788937200968549494136778328187550304626219 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2112436532158714559791969899627665728091687591461403898744262444678377890726630388111913016793921972835387321139327556163539326513906788937200968549494136778328187550304626219 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G025082P07AtanShifted.lo) = q11EdgeS003G025082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G025082P07AtanValue_exact : atanI q11EdgeS003G025082P07AtanArgument = q11EdgeS003G025082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G025082P07AtanArgument q11EdgeS003G025082P07AtanMagnitude q11EdgeS003G025082P07AtanPositive q11EdgeS003G025082P07AtanValue
    q11EdgeS003G025082P07AtanMagnitude_exact q11EdgeS003G025082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G025082P07AtanArgument = N3.frac (781040217894281980667) (225787583706250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (225787583706250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 225787583706249999999 rfl
  have hInt7 : (0 : Int) * 225787583706250000000 ≤ (781040217894281980667 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 781040217894281980667 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G025082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G025082P07AtanPositive.lo = N3.frac (2112436532157224505456881788136007186871008766791803009166795085754206363493515732073849536432082724154007913084221284610491888781659117137474473253449028222559529337586653653) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_29dc1569deb3550a
  have hBridge10 : q11EdgeS003G025082P07AtanPositive.hi = N3.frac (2112436532158714559791969899627665728091687591461403898744262444678377890726630388111913016793921972835387321139327556163539326513906788937200968549494136778328187550304626219) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1c7b244e0de97776
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1417690999813 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2112436532157224505456881788136007186871008766791803009166795085754206363493515732073849536432082724154007913084221284610491888781659117137474473253449028222559529337586653653 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 452492060945351865859754016377045383542285723337408725897581035329416136680964737378133767639597861122261397481833332646643852338170201126238740760054763030328577462766665728 rfl
  have hInt13 : (2112436532157224505456881788136007186871008766791803009166795085754206363493515732073849536432082724154007913084221284610491888781659117137474473253449028222559529337586653653 : Int) * 1099511627776 < ((1417690999813 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1185839938306667140081847426885167992142143620707145201238806294402698828419574877340942913569517169531757387924010482893469384563045438096952187298427924969671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS003G025082P07AtanPositive.lo) = N3.frac (1417690999813) 1099511627776 := root129_rdn_cert (1417690999813 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1417690999815 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2112436532158714559791969899627665728091687591461403898744262444678377890726630388111913016793921972835387321139327556163539326513906788937200968549494136778328187550304626219 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 452492129140747678497406676637000552025235862871623460984669765911110042433949430124738877338817362185465556033461311436170283140444876453212135977393941379257458715938258943 rfl
  have hInt17 : (2112436532158714559791969899627665728091687591461403898744262444678377890726630388111913016793921972835387321139327556163539326513906788937200968549494136778328187550304626219 : Int) * 1099511627776 ≤ (1417690999815 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1185839870111271327444194766625212823659193481172930466151717563821004922666590184594337803870297668468553229372382504103942953760770762769978792081088746620742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS003G025082P07AtanPositive.hi) = N3.frac (1417690999815) 1099511627776 := root129_rup_cert (1417690999815 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G025082P07AtanValue.lo = N3.frac (1417690999813) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G025082P07AtanValue.hi = N3.frac (1417690999815) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1417690999813 : Int) * 1099511627776 = (1417690999813 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G025082P07AtanPositive.lo) = q11EdgeS003G025082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1417690999815 : Int) * 1099511627776 = (1417690999815 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G025082P07AtanPositive.hi) = q11EdgeS003G025082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G025082P07 : EV := ⟨⟨((-130323235327 : Rat) / 274877906944), ((-65161617663 : Rat) / 137438953472)⟩, ⟨((524299162273 : Rat) / 2199023255552), ((524299162277 : Rat) / 2199023255552)⟩, ⟨((1417690999813 : Rat) / 1099511627776), ((1417690999815 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G025082P07AtU_exact : edge q11EdgeS003G025082P07U q11EdgeS003G025082Y = q11EdgeS003G025082P07 := by
  refine q11Edge082_exact q11EdgeS003G025082P07U q11EdgeS003G025082Y q11EdgeS003G025082P07LogArgument q11EdgeS003G025082P07AtanArgument q11EdgeS003G025082P07LogValue q11EdgeS003G025082P07AtanValue q11EdgeS003G025082P07
    q11EdgeS003G025082P07LogArgument_exact q11EdgeS003G025082P07AtanArgument_exact q11EdgeS003G025082P07LogValue_exact q11EdgeS003G025082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G025082P07U = N3.frac (781040217894281980667) (640554251964960805625) := rfl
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
  have hInt17 : 0 < (640554251964960805625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 640554251964960805624 rfl
  have hInt18 : (0 : Int) * 640554251964960805625 ≤ (781040217894281980667 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 781040217894281980667 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G025082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1024886803143937289 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1024886803143937288 rfl
  have hInt22 : (0 : Int) * 1024886803143937289 ≤ (361260133930000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 361260133930000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G025082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G025082P07LogValue.lo = N3.frac (524299162273) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G025082P07LogValue.hi = N3.frac (524299162277) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (524299162273 : Int) * (2199023255552 : Int) = (524299162273 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P07LogValue.lo) = N3.frac (524299162273) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (524299162277 : Int) * (2199023255552 : Int) = (524299162277 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P07LogValue.hi) = N3.frac (524299162277) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G025082P07AtanValue.lo = N3.frac (1417690999813) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G025082P07AtanValue.hi = N3.frac (1417690999815) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((524299162273 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1674724093279 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1674724093279) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (640554251964960805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1408593696513664203817568174080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (781040217894281980667 : Int) * (-1674724093279 : Int) * (1408593696513664203817568174080000 : Int) = (-1308026870727433980751289782637093 : Int) * 640554251964960805625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G025082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P07LogValue.lo) - (1 : Rat))) = N3.frac (-1308026870727433980751289782637093) (1408593696513664203817568174080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1024886803143937289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8803710603210401273859801088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (361260133930000000 : Int) * (1417690999813 : Int) * (8803710603210401273859801088 : Int) = (4001212816123437382461640625 : Int) * 1024886803143937289 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G025082Y * q11EdgeS003G025082P07AtanValue.lo) = N3.frac (4001212816123437382461640625) (8803710603210401273859801088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1408593696513664203817568174080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8803710603210401273859801088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1408593696513664203817568174080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1308026870727433980751289782637093 : Int) * 8803710603210401273859801088 + (4001212816123437382461640625 : Int) * 1408593696513664203817568174080000) * (1408593696513664203817568174080000 : Int) = (-667832820147683999557427282637093 : Int) * 1408593696513664203817568174080000 * 8803710603210401273859801088 := rfl
  have hBridge57 : ((q11EdgeS003G025082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G025082Y * q11EdgeS003G025082P07AtanValue.lo)) = N3.frac (-667832820147683999557427282637093) (1408593696513664203817568174080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((524299162277 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1674724093275 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1674724093275) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (640554251964960805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (56343747860546568152702726963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (781040217894281980667 : Int) * (-1674724093275 : Int) * (56343747860546568152702726963200 : Int) = (-52321074828972392795188506188577 : Int) * 640554251964960805625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G025082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P07LogValue.hi) - (1 : Rat))) = N3.frac (-52321074828972392795188506188577) (56343747860546568152702726963200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1024886803143937289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8803710603210401273859801088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (361260133930000000 : Int) * (1417690999815 : Int) * (8803710603210401273859801088 : Int) = (4001212816129082072054296875 : Int) * 1024886803143937289 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G025082Y * q11EdgeS003G025082P07AtanValue.hi) = N3.frac (4001212816129082072054296875) (8803710603210401273859801088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (56343747860546568152702726963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8803710603210401273859801088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (56343747860546568152702726963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-52321074828972392795188506188577 : Int) * 8803710603210401273859801088 + (4001212816129082072054296875 : Int) * 56343747860546568152702726963200) * (56343747860546568152702726963200 : Int) = (-26713312805746267534041006188577 : Int) * 56343747860546568152702726963200 * 8803710603210401273859801088 := rfl
  have hBridge77 : ((q11EdgeS003G025082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G025082Y * q11EdgeS003G025082P07AtanValue.hi)) = N3.frac (-26713312805746267534041006188577) (56343747860546568152702726963200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1408593696513664203817568174080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-521292941308 : Int) * 1408593696513664203817568174080000 ≤ (-667832820147683999557427282637093 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 699634950835180586911620589944832 rfl
  have hInt80 : (-667832820147683999557427282637093 : Int) * 1099511627776 < ((-521292941308 : Int)+1) * 1408593696513664203817568174080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 708958745678483616905947584135167 rfl
  have hBridge81 : (rdn ((q11EdgeS003G025082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G025082Y * q11EdgeS003G025082P07AtanValue.lo))) = N3.frac (-521292941308) 1099511627776 := root129_rdn_cert (-521292941308 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (56343747860546568152702726963200 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-521292941304 : Int)-1) * 56343747860546568152702726963200 < (-26713312805746267534041006188577 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36077174456236718405671607861247 rfl
  have hInt84 : (-26713312805746267534041006188577 : Int) * 1099511627776 ≤ (-521292941304 : Int) * 56343747860546568152702726963200 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20266573404309849747031119101952 rfl
  have hBridge85 : (rup ((q11EdgeS003G025082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G025082Y * q11EdgeS003G025082P07AtanValue.hi))) = N3.frac (-521292941304) 1099511627776 := root129_rup_cert (-521292941304 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G025082P07.g.lo = N3.frac (-130323235327) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-521292941308 : Int) * 274877906944 = (-130323235327 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G025082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G025082Y * q11EdgeS003G025082P07AtanValue.lo))) = q11EdgeS003G025082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G025082P07.g.hi = N3.frac (-65161617663) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-521292941304 : Int) * 137438953472 = (-65161617663 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G025082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G025082Y * q11EdgeS003G025082P07AtanValue.hi))) = q11EdgeS003G025082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G025082P07.l.lo = N3.frac (524299162273) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (524299162273 : Int) * 2199023255552 = (524299162273 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P07LogValue.lo) = q11EdgeS003G025082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G025082P07.l.hi = N3.frac (524299162277) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (524299162277 : Int) * 2199023255552 = (524299162277 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P07LogValue.hi) = q11EdgeS003G025082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G025082P07.a.lo = N3.frac (1417690999813) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1417690999813 : Int) * 1099511627776 = (1417690999813 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G025082P07AtanValue.lo = q11EdgeS003G025082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G025082P07.a.hi = N3.frac (1417690999815) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1417690999815 : Int) * 1099511627776 = (1417690999815 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G025082P07AtanValue.hi = q11EdgeS003G025082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G025082P07_exact : edge (q11EdgeS003G025082X - pinnedEdge 7) q11EdgeS003G025082Y = q11EdgeS003G025082P07 := by
  rw [q11EdgeS003G025082P07U_exact]
  exact q11EdgeS003G025082P07AtU_exact

end Li2Lean.P0.Q11Data
end
