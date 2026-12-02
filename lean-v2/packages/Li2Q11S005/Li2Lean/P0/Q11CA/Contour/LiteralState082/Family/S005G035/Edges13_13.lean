/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G035.Coordinates
-- ROOT-158 N3 literal encoding shape=LiteralState082 generator_sha256=ffe575e50e7a4914aee3ed00f793399555b3f61f230d20872b76ae9719eaf364
import Li2Lean.P0.Q11CA.Contour.LiteralState082.DyadicCertificate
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
private theorem root129_rdn_floor (x : Rat) :
    rdn x = (((⌊x * (1099511627776 : Rat)⌋ : Int) : Rat) / 1099511627776) := by
  have hx : x * (1099511627776 : Rat) =
      ((x.num * (1099511627776 : Int) : Int) : Rat) / (x.den : Rat) := by
    rw [Int.cast_mul]
    calc
      x * (1099511627776 : Rat) = ((x.num : Rat) / x.den) * 1099511627776 :=
        (congrArg (fun r : Rat => r * (1099511627776 : Rat)) (Rat.num_div_den x)).symm
      _ = _ := by push_cast <;> ring
  change ((x.num * 1099511627776 / (x.den : Int) : Int) : Rat) / 1099511627776 = _
  rw [hx, Rat.floor_intCast_div_natCast]

private theorem root129_rdn_cert {x : Rat} {a : Int} {b : Nat} (m : Int)
    (hd : 0 < b) (h : x = N3.frac a b)
    (hl : m * (b : Int) ≤ a * 1099511627776)
    (hu : a * 1099511627776 < (m + 1) * (b : Int)) :
    rdn x = N3.frac m 1099511627776 := by
  rw [root129_rdn_floor, N3.floor_mul m hd h hl hu]
  rfl

private theorem root129_rup_cert {x : Rat} {a : Int} {b : Nat} (m : Int)
    (hd : 0 < b) (h : x = N3.frac a b)
    (hl : (m - 1) * (b : Int) < a * 1099511627776)
    (hu : a * 1099511627776 ≤ m * (b : Int)) :
    rup x = N3.frac m 1099511627776 := by
  have hn : -x = N3.frac (-a) b := (congrArg (fun u : Rat => -u) h).trans (N3.neg a b)
  have hnlo : (-m) * (b : Int) ≤ (-a) * 1099511627776 := by nlinarith only [hu]
  have hnhi : (-a) * 1099511627776 < (-m + 1) * (b : Int) := by nlinarith only [hl]
  rw [rup, root129_rdn_cert (-m) hd hn hnlo hnhi, N3.neg, neg_neg]

private theorem root129_pow2z_nonneg (k : Int) (h : 0 ≤ k) :
    pow2z k = (2 : Rat) ^ k.toNat := by rw [pow2z, if_pos h]

private theorem root129_pow2z_neg (k : Int) (h : k < 0) :
    pow2z k = 1 / (2 : Rat) ^ (-k).toNat := by rw [pow2z, if_neg (not_le_of_gt h)]

private theorem root129_logRed_upper (q : Rat) (k : Int)
    (hk : (Nat.log2 q.num.natAbs : Int) - (Nat.log2 q.den : Int) = k)
    (hu : (4 : Rat) / 3 < q / pow2z k) : logRed q = k + 1 := by
  unfold logRed
  dsimp only
  rw [hk, if_pos hu]

private theorem root129_logRed_lower (q : Rat) (k : Int)
    (hk : (Nat.log2 q.num.natAbs : Int) - (Nat.log2 q.den : Int) = k)
    (hu : q / pow2z k ≤ (4 : Rat) / 3) (hl : q / pow2z k < (2 : Rat) / 3) :
    logRed q = k - 1 := by
  unfold logRed
  dsimp only
  rw [hk, if_neg (not_lt_of_ge hu), if_pos hl]

private theorem root129_logRed_middle (q : Rat) (k : Int)
    (hk : (Nat.log2 q.num.natAbs : Int) - (Nat.log2 q.den : Int) = k)
    (hu : q / pow2z k ≤ (4 : Rat) / 3) (hl : (2 : Rat) / 3 ≤ q / pow2z k) :
    logRed q = k := by
  unfold logRed
  dsimp only
  rw [hk, if_neg (not_lt_of_ge hu), if_neg (not_lt_of_ge hl)]

private theorem root129_logRed_zero : logRed (0 : Rat) = -1 := by
  change logRed (0 : Rat) = (0 : Int) - 1
  apply root129_logRed_lower
  · rfl
  · simpa only [zero_div, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat] using
      (N3.le (a := 0) (b := 1) (c := 4) (d := 3)
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · simpa only [zero_div, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat] using
      (N3.lt (a := 0) (b := 1) (c := 2) (d := 3)
        (by decide +kernel) (by decide +kernel) (by decide +kernel))

def q11EdgeS005G035082F04U : Rat := ((1126863170957367173269 : Rat) / 257224193286442405000)
def q11EdgeS005G035082F04LogArgument : Rat := ((1273984735996071993289430172413075468146361 : Rat) / 66164285611861082016257581382184025000000)
def q11EdgeS005G035082F04AtanArgument : Rat := ((11617146092343991477 : Rat) / 665258453750000000)
theorem q11EdgeS005G035082F04U_exact : q11EdgeS005G035082X + frequencyEdge 4 = q11EdgeS005G035082F04U := by
  have hBridge1 : q11EdgeS005G035082X = N3.frac (-30645698831623649231) (257224193286442405000) := by simp only [q11EdgeS005G035082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-30645698831623649231 : Int) * 2 + (9 : Int) * 257224193286442405000) * (257224193286442405000 : Int) = (1126863170957367173269 : Int) * 257224193286442405000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G035082X + frequencyEdge 4) = N3.frac (1126863170957367173269) (257224193286442405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G035082F04U = N3.frac (1126863170957367173269) (257224193286442405000) := by simp only [q11EdgeS005G035082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1126863170957367173269 : Int) * 257224193286442405000 = (1126863170957367173269 : Int) * 257224193286442405000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G035082X + frequencyEdge 4) = q11EdgeS005G035082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G035082F04LogArgument_exact : q11EdgeS005G035082F04U ^ 2 + q11EdgeS005G035082Y ^ 2 = q11EdgeS005G035082F04LogArgument := by
  have hBridge1 : q11EdgeS005G035082F04U = N3.frac (1126863170957367173269) (257224193286442405000) := by simp only [q11EdgeS005G035082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (66164285611861082016257581382184025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1126863170957367173269 : Int) * (1126863170957367173269 : Int) * (66164285611861082016257581382184025000000 : Int) = (1269820606060092516364241109913075468146361 : Int) * 257224193286442405000 * 257224193286442405000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082F04U * q11EdgeS005G035082F04U) = N3.frac (1269820606060092516364241109913075468146361) (66164285611861082016257581382184025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082F04U ^ 2) = (q11EdgeS005G035082F04U * q11EdgeS005G035082F04U) := pow_two q11EdgeS005G035082F04U
  have hBridge8 : (q11EdgeS005G035082F04U ^ 2) = N3.frac (1269820606060092516364241109913075468146361) (66164285611861082016257581382184025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082Y = N3.frac (12906014002750000) (51444838657288481) := by simp only [q11EdgeS005G035082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2646571424474443280650303255287361 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (12906014002750000 : Int) * (12906014002750000 : Int) * (2646571424474443280650303255287361 : Int) = (166565197439179077007562500000000 : Int) * 51444838657288481 * 51444838657288481 := by decide +kernel
  have hBridge14 : (q11EdgeS005G035082Y * q11EdgeS005G035082Y) = N3.frac (166565197439179077007562500000000) (2646571424474443280650303255287361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G035082Y ^ 2) = (q11EdgeS005G035082Y * q11EdgeS005G035082Y) := pow_two q11EdgeS005G035082Y
  have hBridge16 : (q11EdgeS005G035082Y ^ 2) = N3.frac (166565197439179077007562500000000) (2646571424474443280650303255287361) := hBridge15.trans hBridge14
  have hInt17 : (66164285611861082016257581382184025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2646571424474443280650303255287361 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (66164285611861082016257581382184025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((1269820606060092516364241109913075468146361 : Int) * 2646571424474443280650303255287361 + (166565197439179077007562500000000 : Int) * 66164285611861082016257581382184025000000) * (66164285611861082016257581382184025000000 : Int) = (1273984735996071993289430172413075468146361 : Int) * 66164285611861082016257581382184025000000 * 2646571424474443280650303255287361 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G035082F04U ^ 2) + (q11EdgeS005G035082Y ^ 2)) = N3.frac (1273984735996071993289430172413075468146361) (66164285611861082016257581382184025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G035082F04LogArgument = N3.frac (1273984735996071993289430172413075468146361) (66164285611861082016257581382184025000000) := by simp only [q11EdgeS005G035082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (66164285611861082016257581382184025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (66164285611861082016257581382184025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1273984735996071993289430172413075468146361 : Int) * 66164285611861082016257581382184025000000 = (1273984735996071993289430172413075468146361 : Int) * 66164285611861082016257581382184025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G035082F04U ^ 2) + (q11EdgeS005G035082Y ^ 2)) = q11EdgeS005G035082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G035082F04AtanArgument_exact : q11EdgeS005G035082F04U / q11EdgeS005G035082Y = q11EdgeS005G035082F04AtanArgument := by
  have hBridge1 : q11EdgeS005G035082F04U = N3.frac (1126863170957367173269) (257224193286442405000) := by simp only [q11EdgeS005G035082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082Y = N3.frac (12906014002750000) (51444838657288481) := by simp only [q11EdgeS005G035082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (665258453750000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (12906014002750000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1126863170957367173269 : Int) * 51444838657288481 * (665258453750000000 : Int) = (11617146092343991477 : Int) * 257224193286442405000 * (12906014002750000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082F04U / q11EdgeS005G035082Y) = N3.frac (11617146092343991477) (665258453750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G035082F04AtanArgument = N3.frac (11617146092343991477) (665258453750000000) := by simp only [q11EdgeS005G035082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (665258453750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (665258453750000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (11617146092343991477 : Int) * 665258453750000000 = (11617146092343991477 : Int) * 665258453750000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G035082F04U / q11EdgeS005G035082Y) = q11EdgeS005G035082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G035082F04LogK : Int := 4
def q11EdgeS005G035082F04LogDown : Rat := ((1323184609607 : Rat) / 1099511627776)
def q11EdgeS005G035082F04LogUp : Rat := ((165398076201 : Rat) / 137438953472)
def q11EdgeS005G035082F04LogY : Rat := ((223672981831 : Rat) / 2422696237383)
theorem q11EdgeS005G035082F04LogK_exact : logRed q11EdgeS005G035082F04LogArgument = q11EdgeS005G035082F04LogK := by
  have hBridge1 : q11EdgeS005G035082F04LogArgument = N3.frac (1273984735996071993289430172413075468146361) (66164285611861082016257581382184025000000) := by simp only [q11EdgeS005G035082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (66164285611861082016257581382184025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-17129167503543108201295351188037894792759 : Int) * 1273984735996071993289430172413075468146361 + (329819898122225647053988029970508613961599 : Int) * 66164285611861082016257581382184025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G035082F04LogArgument.num = (1273984735996071993289430172413075468146361 : Int) ∧ q11EdgeS005G035082F04LogArgument.den = (66164285611861082016257581382184025000000 : Nat) := N3.canonical hInt2 (-17129167503543108201295351188037894792759) (329819898122225647053988029970508613961599) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 1273984735996071993289430172413075468146361 := by decide +kernel
  have hInt6 : (1273984735996071993289430172413075468146361 : Nat) < 2 ^ (139 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 1273984735996071993289430172413075468146361 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 66164285611861082016257581382184025000000 := by decide +kernel
  have hInt9 : (66164285611861082016257581382184025000000 : Nat) < 2 ^ (135 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 66164285611861082016257581382184025000000 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (66164285611861082016257581382184025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1058628569789777312260121302114944400000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1273984735996071993289430172413075468146361 : Int) * 1 * (1058628569789777312260121302114944400000000 : Int) = (1273984735996071993289430172413075468146361 : Int) * 66164285611861082016257581382184025000000 * (16 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G035082F04LogArgument / pow2z (4 : Int)) = N3.frac (1273984735996071993289430172413075468146361) (1058628569789777312260121302114944400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
  have hBridge23 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge24 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge30 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge23 hBridge24).trans (N3.div hInt25 hInt28 hInt26 hInt27 hInt29)
  have hBridge31 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge32 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt33 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge38 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge32).trans (N3.div hInt33 hInt36 hInt34 hInt35 hInt37)
  have hInt39 : 0 < (1058628569789777312260121302114944400000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (1273984735996071993289430172413075468146361 : Int) * 3 ≤ (4 : Int) * 1058628569789777312260121302114944400000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G035082F04LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (1058628569789777312260121302114944400000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 1058628569789777312260121302114944400000000 ≤ (1273984735996071993289430172413075468146361 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G035082F04LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 135 = 4 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G035082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G035082F04LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1273984735996071993289430172413075468146361 : Int) - (Nat.log2 66164285611861082016257581382184025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G035082F04LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS005G035082F04LogDown_exact : rdn (q11EdgeS005G035082F04LogArgument / pow2z q11EdgeS005G035082F04LogK) = q11EdgeS005G035082F04LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G035082F04LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G035082F04LogK]
  have hBridge8 : pow2z q11EdgeS005G035082F04LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082F04LogArgument = N3.frac (1273984735996071993289430172413075468146361) (66164285611861082016257581382184025000000) := by simp only [q11EdgeS005G035082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (66164285611861082016257581382184025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1058628569789777312260121302114944400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1273984735996071993289430172413075468146361 : Int) * 1 * (1058628569789777312260121302114944400000000 : Int) = (1273984735996071993289430172413075468146361 : Int) * 66164285611861082016257581382184025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082F04LogArgument / pow2z q11EdgeS005G035082F04LogK) = N3.frac (1273984735996071993289430172413075468146361) (1058628569789777312260121302114944400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1058628569789777312260121302114944400000000 : Nat) := by decide +kernel
  have hInt17 : (1323184609607 : Int) * 1058628569789777312260121302114944400000000 ≤ (1273984735996071993289430172413075468146361 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1273984735996071993289430172413075468146361 : Int) * 1099511627776 < ((1323184609607 : Int)+1) * 1058628569789777312260121302114944400000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G035082F04LogArgument / pow2z q11EdgeS005G035082F04LogK)) = N3.frac (1323184609607) 1099511627776 := root129_rdn_cert (1323184609607 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G035082F04LogDown = N3.frac (1323184609607) (1099511627776) := by simp only [q11EdgeS005G035082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1323184609607 : Int) * 1099511627776 = (1323184609607 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G035082F04LogArgument / pow2z q11EdgeS005G035082F04LogK)) = q11EdgeS005G035082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G035082F04LogUp_exact : rup (q11EdgeS005G035082F04LogArgument / pow2z q11EdgeS005G035082F04LogK) = q11EdgeS005G035082F04LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G035082F04LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G035082F04LogK]
  have hBridge8 : pow2z q11EdgeS005G035082F04LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082F04LogArgument = N3.frac (1273984735996071993289430172413075468146361) (66164285611861082016257581382184025000000) := by simp only [q11EdgeS005G035082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (66164285611861082016257581382184025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1058628569789777312260121302114944400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1273984735996071993289430172413075468146361 : Int) * 1 * (1058628569789777312260121302114944400000000 : Int) = (1273984735996071993289430172413075468146361 : Int) * 66164285611861082016257581382184025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082F04LogArgument / pow2z q11EdgeS005G035082F04LogK) = N3.frac (1273984735996071993289430172413075468146361) (1058628569789777312260121302114944400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1058628569789777312260121302114944400000000 : Nat) := by decide +kernel
  have hInt17 : ((1323184609608 : Int)-1) * 1058628569789777312260121302114944400000000 < (1273984735996071993289430172413075468146361 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1273984735996071993289430172413075468146361 : Int) * 1099511627776 ≤ (1323184609608 : Int) * 1058628569789777312260121302114944400000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G035082F04LogArgument / pow2z q11EdgeS005G035082F04LogK)) = N3.frac (1323184609608) 1099511627776 := root129_rup_cert (1323184609608 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G035082F04LogUp = N3.frac (165398076201) (137438953472) := by simp only [q11EdgeS005G035082F04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1323184609608 : Int) * 137438953472 = (165398076201 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G035082F04LogArgument / pow2z q11EdgeS005G035082F04LogK)) = q11EdgeS005G035082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G035082F04LogY_exact : logCoordinate q11EdgeS005G035082F04LogDown = q11EdgeS005G035082F04LogY := by
  have hBridge1 : q11EdgeS005G035082F04LogDown = N3.frac (1323184609607) (1099511627776) := by simp only [q11EdgeS005G035082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1323184609607 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (223672981831 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G035082F04LogDown - (1 : Rat)) = N3.frac (223672981831) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1323184609607 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2422696237383 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G035082F04LogDown + (1 : Rat)) = N3.frac (2422696237383) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2422696237383 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2422696237383 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (223672981831 : Int) * 1099511627776 * (2422696237383 : Int) = (223672981831 : Int) * 1099511627776 * (2422696237383 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G035082F04LogDown - (1 : Rat)) / (q11EdgeS005G035082F04LogDown + (1 : Rat))) = N3.frac (223672981831) (2422696237383) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G035082F04LogDown = ((q11EdgeS005G035082F04LogDown - (1 : Rat)) / (q11EdgeS005G035082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G035082F04LogDown = N3.frac (223672981831) (2422696237383) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G035082F04LogY = N3.frac (223672981831) (2422696237383) := by simp only [q11EdgeS005G035082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2422696237383 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2422696237383 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (223672981831 : Int) * 2422696237383 = (223672981831 : Int) * 2422696237383 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G035082F04LogDown = q11EdgeS005G035082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G035082F04LogH0 : Rat := ((298845268772089286355911153594663091691573719927440901564480909338477037191319612381856981764228688311114261961189337073624812 : Rat) / 297994239095902974786968967098574464040615299017956851605911835742476606994003245916343239844957190230269622932140342950626985)
def q11EdgeS005G035082F04LogH1 : Rat := ((17010522341512467392221054557016319821116326898586990283625173111969134968068257806860133418210105907 : Rat) / 50770324430224427092028764649138423333036301641065635060398958334551831809245694933743458337202399865)
def q11EdgeS005G035082F04LogH2 : Rat := ((1740586770538056684679609587613608157409221552211051817031655306828601864032 : Rat) / 8649918369464486171326022607641388155922315831936656879593875760955625811785)
def q11EdgeS005G035082F04LogH3 : Rat := ((42387290929726523117649886374347129554767636928735 : Rat) / 294743390506509761462575166653131080959525560164613)
def q11EdgeS005G035082F04LogH4 : Rat := ((802645605804169605661588 : Rat) / 7173780849436355594841731)
def q11EdgeS005G035082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G035082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G035082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G035082F04LogP1 : Rat := ((50029602801170856112561 : Rat) / 5869457058629745486688689)
def q11EdgeS005G035082F04LogP2 : Rat := ((2502961156442922772496128745577921457101978721 : Rat) / 34450526163098543547573720777638697774490000538721)
def q11EdgeS005G035082F04LogP3 : Rat := ((125222152483598694548580031195011224461878365042255030330211002814481 : Rat) / 202205883961507468940088840178629852995586603863454316665830861944417226769)
def q11EdgeS005G035082F04LogP4 : Rat := ((6264814550662093325527451403508745779457001298547619875355814514311744521057032653536795841 : Rat) / 1186838752914337256696776316473365740252796661739196663749586038989523340995353907542054870220315841)
def q11EdgeS005G035082F04LogP5 : Rat := ((313426183592620202503373300793674734127612268124121479643308704004089742112454409291466939169212085945965172658801 : Rat) / 6966099095748381228786287542564078380170227769250939388190146809564388215444231722719712100271726524863445730881202822222449)
def q11EdgeS005G035082F04LogP6 : Rat := ((15680587472625642705395417470023683964256327221795440063447921030595863099506410560455885777732793227620816976681264558605178903303299361 : Rat) / 40887219508654623460748088881107360024454711428760826989981541710603887175904929611464402510494703808459378990403901248533162385594934436048770179361)
theorem q11EdgeS005G035082F04LogH6_exact : hsum (q11EdgeS005G035082F04LogY ^ 2) 6 0 = q11EdgeS005G035082F04LogH6 := by
  have hBridge1 : q11EdgeS005G035082F04LogY = N3.frac (223672981831) (2422696237383) := by simp only [q11EdgeS005G035082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2422696237383 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2422696237383 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5869457058629745486688689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (223672981831 : Int) * (223672981831 : Int) * (5869457058629745486688689 : Int) = (50029602801170856112561 : Int) * 2422696237383 * 2422696237383 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082F04LogY * q11EdgeS005G035082F04LogY) = N3.frac (50029602801170856112561) (5869457058629745486688689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082F04LogY ^ 2) = (q11EdgeS005G035082F04LogY * q11EdgeS005G035082F04LogY) := pow_two q11EdgeS005G035082F04LogY
  have hBridge8 : (q11EdgeS005G035082F04LogY ^ 2) = N3.frac (50029602801170856112561) (5869457058629745486688689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082F04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G035082F04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G035082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G035082F04LogH5_exact : hsum (q11EdgeS005G035082F04LogY ^ 2) 5 1 = q11EdgeS005G035082F04LogH5 := by
  have hBridge1 : q11EdgeS005G035082F04LogY = N3.frac (223672981831) (2422696237383) := by simp only [q11EdgeS005G035082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2422696237383 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2422696237383 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5869457058629745486688689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (223672981831 : Int) * (223672981831 : Int) * (5869457058629745486688689 : Int) = (50029602801170856112561 : Int) * 2422696237383 * 2422696237383 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082F04LogY * q11EdgeS005G035082F04LogY) = N3.frac (50029602801170856112561) (5869457058629745486688689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082F04LogY ^ 2) = (q11EdgeS005G035082F04LogY * q11EdgeS005G035082F04LogY) := pow_two q11EdgeS005G035082F04LogY
  have hBridge8 : (q11EdgeS005G035082F04LogY ^ 2) = N3.frac (50029602801170856112561) (5869457058629745486688689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082F04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G035082F04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G035082F04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G035082F04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5869457058629745486688689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (50029602801170856112561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5869457058629745486688689 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G035082F04LogY ^ 2) * q11EdgeS005G035082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G035082F04LogY ^ 2) * q11EdgeS005G035082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G035082F04LogY ^ 2) * q11EdgeS005G035082F04LogH6)) = q11EdgeS005G035082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G035082F04LogY ^ 2) 5 0 q11EdgeS005G035082F04LogH6 q11EdgeS005G035082F04LogH5 q11EdgeS005G035082F04LogH6_exact hBridge32
theorem q11EdgeS005G035082F04LogH4_exact : hsum (q11EdgeS005G035082F04LogY ^ 2) 4 2 = q11EdgeS005G035082F04LogH4 := by
  have hBridge1 : q11EdgeS005G035082F04LogY = N3.frac (223672981831) (2422696237383) := by simp only [q11EdgeS005G035082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2422696237383 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2422696237383 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5869457058629745486688689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (223672981831 : Int) * (223672981831 : Int) * (5869457058629745486688689 : Int) = (50029602801170856112561 : Int) * 2422696237383 * 2422696237383 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082F04LogY * q11EdgeS005G035082F04LogY) = N3.frac (50029602801170856112561) (5869457058629745486688689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082F04LogY ^ 2) = (q11EdgeS005G035082F04LogY * q11EdgeS005G035082F04LogY) := pow_two q11EdgeS005G035082F04LogY
  have hBridge8 : (q11EdgeS005G035082F04LogY ^ 2) = N3.frac (50029602801170856112561) (5869457058629745486688689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082F04LogH4 = N3.frac (802645605804169605661588) (7173780849436355594841731) := by simp only [q11EdgeS005G035082F04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G035082F04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G035082F04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5869457058629745486688689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (64564027644927200353575579 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (50029602801170856112561 : Int) * (1 : Int) * (64564027644927200353575579 : Int) = (50029602801170856112561 : Int) * 5869457058629745486688689 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G035082F04LogY ^ 2) * q11EdgeS005G035082F04LogH5) = N3.frac (50029602801170856112561) (64564027644927200353575579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (64564027644927200353575579 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (7173780849436355594841731 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 64564027644927200353575579 + (50029602801170856112561 : Int) * 9) * (7173780849436355594841731 : Int) = (802645605804169605661588 : Int) * 9 * 64564027644927200353575579 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G035082F04LogY ^ 2) * q11EdgeS005G035082F04LogH5)) = N3.frac (802645605804169605661588) (7173780849436355594841731) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7173780849436355594841731 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (7173780849436355594841731 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (802645605804169605661588 : Int) * 7173780849436355594841731 = (802645605804169605661588 : Int) * 7173780849436355594841731 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G035082F04LogY ^ 2) * q11EdgeS005G035082F04LogH5)) = q11EdgeS005G035082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G035082F04LogY ^ 2) 4 1 q11EdgeS005G035082F04LogH5 q11EdgeS005G035082F04LogH4 q11EdgeS005G035082F04LogH5_exact hBridge32
theorem q11EdgeS005G035082F04LogH3_exact : hsum (q11EdgeS005G035082F04LogY ^ 2) 3 3 = q11EdgeS005G035082F04LogH3 := by
  have hBridge1 : q11EdgeS005G035082F04LogY = N3.frac (223672981831) (2422696237383) := by simp only [q11EdgeS005G035082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2422696237383 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2422696237383 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5869457058629745486688689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (223672981831 : Int) * (223672981831 : Int) * (5869457058629745486688689 : Int) = (50029602801170856112561 : Int) * 2422696237383 * 2422696237383 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082F04LogY * q11EdgeS005G035082F04LogY) = N3.frac (50029602801170856112561) (5869457058629745486688689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082F04LogY ^ 2) = (q11EdgeS005G035082F04LogY * q11EdgeS005G035082F04LogY) := pow_two q11EdgeS005G035082F04LogY
  have hBridge8 : (q11EdgeS005G035082F04LogY ^ 2) = N3.frac (50029602801170856112561) (5869457058629745486688689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082F04LogH3 = N3.frac (42387290929726523117649886374347129554767636928735) (294743390506509761462575166653131080959525560164613) := by simp only [q11EdgeS005G035082F04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G035082F04LogH4 = N3.frac (802645605804169605661588) (7173780849436355594841731) := by simp only [q11EdgeS005G035082F04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5869457058629745486688689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (7173780849436355594841731 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (42106198643787108780367880950447297279932222880659 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (50029602801170856112561 : Int) * (802645605804169605661588 : Int) * (42106198643787108780367880950447297279932222880659 : Int) = (40156040848487762468857917699976039262202006868 : Int) * 5869457058629745486688689 * 7173780849436355594841731 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G035082F04LogY ^ 2) * q11EdgeS005G035082F04LogH4) = N3.frac (40156040848487762468857917699976039262202006868) (42106198643787108780367880950447297279932222880659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (42106198643787108780367880950447297279932222880659 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (294743390506509761462575166653131080959525560164613 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 42106198643787108780367880950447297279932222880659 + (40156040848487762468857917699976039262202006868 : Int) * 7) * (294743390506509761462575166653131080959525560164613 : Int) = (42387290929726523117649886374347129554767636928735 : Int) * 7 * 42106198643787108780367880950447297279932222880659 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G035082F04LogY ^ 2) * q11EdgeS005G035082F04LogH4)) = N3.frac (42387290929726523117649886374347129554767636928735) (294743390506509761462575166653131080959525560164613) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (294743390506509761462575166653131080959525560164613 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (294743390506509761462575166653131080959525560164613 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (42387290929726523117649886374347129554767636928735 : Int) * 294743390506509761462575166653131080959525560164613 = (42387290929726523117649886374347129554767636928735 : Int) * 294743390506509761462575166653131080959525560164613 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G035082F04LogY ^ 2) * q11EdgeS005G035082F04LogH4)) = q11EdgeS005G035082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G035082F04LogY ^ 2) 3 2 q11EdgeS005G035082F04LogH4 q11EdgeS005G035082F04LogH3 q11EdgeS005G035082F04LogH4_exact hBridge32
theorem q11EdgeS005G035082F04LogH2_exact : hsum (q11EdgeS005G035082F04LogY ^ 2) 2 4 = q11EdgeS005G035082F04LogH2 := by
  have hBridge1 : q11EdgeS005G035082F04LogY = N3.frac (223672981831) (2422696237383) := by simp only [q11EdgeS005G035082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2422696237383 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2422696237383 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5869457058629745486688689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (223672981831 : Int) * (223672981831 : Int) * (5869457058629745486688689 : Int) = (50029602801170856112561 : Int) * 2422696237383 * 2422696237383 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082F04LogY * q11EdgeS005G035082F04LogY) = N3.frac (50029602801170856112561) (5869457058629745486688689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082F04LogY ^ 2) = (q11EdgeS005G035082F04LogY * q11EdgeS005G035082F04LogY) := pow_two q11EdgeS005G035082F04LogY
  have hBridge8 : (q11EdgeS005G035082F04LogY ^ 2) = N3.frac (50029602801170856112561) (5869457058629745486688689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082F04LogH2 = N3.frac (1740586770538056684679609587613608157409221552211051817031655306828601864032) (8649918369464486171326022607641388155922315831936656879593875760955625811785) := by simp only [q11EdgeS005G035082F04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G035082F04LogH3 = N3.frac (42387290929726523117649886374347129554767636928735) (294743390506509761462575166653131080959525560164613) := by simp only [q11EdgeS005G035082F04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5869457058629745486688689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (294743390506509761462575166653131080959525560164613 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1729983673892897234265204521528277631184463166387331375918775152191125162357 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (50029602801170856112561 : Int) * (42387290929726523117649886374347129554767636928735 : Int) * (1729983673892897234265204521528277631184463166387331375918775152191125162357 : Int) = (2120619329031890082881013217066105244951677164744088222576030927495340335 : Int) * 5869457058629745486688689 * 294743390506509761462575166653131080959525560164613 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G035082F04LogY ^ 2) * q11EdgeS005G035082F04LogH3) = N3.frac (2120619329031890082881013217066105244951677164744088222576030927495340335) (1729983673892897234265204521528277631184463166387331375918775152191125162357) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1729983673892897234265204521528277631184463166387331375918775152191125162357 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (8649918369464486171326022607641388155922315831936656879593875760955625811785 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1729983673892897234265204521528277631184463166387331375918775152191125162357 + (2120619329031890082881013217066105244951677164744088222576030927495340335 : Int) * 5) * (8649918369464486171326022607641388155922315831936656879593875760955625811785 : Int) = (1740586770538056684679609587613608157409221552211051817031655306828601864032 : Int) * 5 * 1729983673892897234265204521528277631184463166387331375918775152191125162357 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G035082F04LogY ^ 2) * q11EdgeS005G035082F04LogH3)) = N3.frac (1740586770538056684679609587613608157409221552211051817031655306828601864032) (8649918369464486171326022607641388155922315831936656879593875760955625811785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8649918369464486171326022607641388155922315831936656879593875760955625811785 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8649918369464486171326022607641388155922315831936656879593875760955625811785 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1740586770538056684679609587613608157409221552211051817031655306828601864032 : Int) * 8649918369464486171326022607641388155922315831936656879593875760955625811785 = (1740586770538056684679609587613608157409221552211051817031655306828601864032 : Int) * 8649918369464486171326022607641388155922315831936656879593875760955625811785 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G035082F04LogY ^ 2) * q11EdgeS005G035082F04LogH3)) = q11EdgeS005G035082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G035082F04LogY ^ 2) 2 3 q11EdgeS005G035082F04LogH3 q11EdgeS005G035082F04LogH2 q11EdgeS005G035082F04LogH3_exact hBridge32
theorem q11EdgeS005G035082F04LogH1_exact : hsum (q11EdgeS005G035082F04LogY ^ 2) 1 5 = q11EdgeS005G035082F04LogH1 := by
  have hBridge1 : q11EdgeS005G035082F04LogY = N3.frac (223672981831) (2422696237383) := by simp only [q11EdgeS005G035082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2422696237383 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2422696237383 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5869457058629745486688689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (223672981831 : Int) * (223672981831 : Int) * (5869457058629745486688689 : Int) = (50029602801170856112561 : Int) * 2422696237383 * 2422696237383 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082F04LogY * q11EdgeS005G035082F04LogY) = N3.frac (50029602801170856112561) (5869457058629745486688689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082F04LogY ^ 2) = (q11EdgeS005G035082F04LogY * q11EdgeS005G035082F04LogY) := pow_two q11EdgeS005G035082F04LogY
  have hBridge8 : (q11EdgeS005G035082F04LogY ^ 2) = N3.frac (50029602801170856112561) (5869457058629745486688689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082F04LogH1 = N3.frac (17010522341512467392221054557016319821116326898586990283625173111969134968068257806860133418210105907) (50770324430224427092028764649138423333036301641065635060398958334551831809245694933743458337202399865) := by simp only [q11EdgeS005G035082F04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G035082F04LogH2 = N3.frac (1740586770538056684679609587613608157409221552211051817031655306828601864032) (8649918369464486171326022607641388155922315831936656879593875760955625811785) := by simp only [q11EdgeS005G035082F04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5869457058629745486688689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8649918369464486171326022607641388155922315831936656879593875760955625811785 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (50770324430224427092028764649138423333036301641065635060398958334551831809245694933743458337202399865 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (50029602801170856112561 : Int) * (1740586770538056684679609587613608157409221552211051817031655306828601864032 : Int) * (50770324430224427092028764649138423333036301641065635060398958334551831809245694933743458337202399865 : Int) = (87080864770991694878133007303512043437559684898445263492187000451857698319692828945647305809305952 : Int) * 5869457058629745486688689 * 8649918369464486171326022607641388155922315831936656879593875760955625811785 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G035082F04LogY ^ 2) * q11EdgeS005G035082F04LogH2) = N3.frac (87080864770991694878133007303512043437559684898445263492187000451857698319692828945647305809305952) (50770324430224427092028764649138423333036301641065635060398958334551831809245694933743458337202399865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (50770324430224427092028764649138423333036301641065635060398958334551831809245694933743458337202399865 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (50770324430224427092028764649138423333036301641065635060398958334551831809245694933743458337202399865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 50770324430224427092028764649138423333036301641065635060398958334551831809245694933743458337202399865 + (87080864770991694878133007303512043437559684898445263492187000451857698319692828945647305809305952 : Int) * 3) * (50770324430224427092028764649138423333036301641065635060398958334551831809245694933743458337202399865 : Int) = (17010522341512467392221054557016319821116326898586990283625173111969134968068257806860133418210105907 : Int) * 3 * 50770324430224427092028764649138423333036301641065635060398958334551831809245694933743458337202399865 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G035082F04LogY ^ 2) * q11EdgeS005G035082F04LogH2)) = N3.frac (17010522341512467392221054557016319821116326898586990283625173111969134968068257806860133418210105907) (50770324430224427092028764649138423333036301641065635060398958334551831809245694933743458337202399865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (50770324430224427092028764649138423333036301641065635060398958334551831809245694933743458337202399865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (50770324430224427092028764649138423333036301641065635060398958334551831809245694933743458337202399865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (17010522341512467392221054557016319821116326898586990283625173111969134968068257806860133418210105907 : Int) * 50770324430224427092028764649138423333036301641065635060398958334551831809245694933743458337202399865 = (17010522341512467392221054557016319821116326898586990283625173111969134968068257806860133418210105907 : Int) * 50770324430224427092028764649138423333036301641065635060398958334551831809245694933743458337202399865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G035082F04LogY ^ 2) * q11EdgeS005G035082F04LogH2)) = q11EdgeS005G035082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G035082F04LogY ^ 2) 1 4 q11EdgeS005G035082F04LogH2 q11EdgeS005G035082F04LogH1 q11EdgeS005G035082F04LogH2_exact hBridge32
theorem q11EdgeS005G035082F04LogH0_exact : hsum (q11EdgeS005G035082F04LogY ^ 2) 0 6 = q11EdgeS005G035082F04LogH0 := by
  have hBridge1 : q11EdgeS005G035082F04LogY = N3.frac (223672981831) (2422696237383) := by simp only [q11EdgeS005G035082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2422696237383 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2422696237383 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5869457058629745486688689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (223672981831 : Int) * (223672981831 : Int) * (5869457058629745486688689 : Int) = (50029602801170856112561 : Int) * 2422696237383 * 2422696237383 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082F04LogY * q11EdgeS005G035082F04LogY) = N3.frac (50029602801170856112561) (5869457058629745486688689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082F04LogY ^ 2) = (q11EdgeS005G035082F04LogY * q11EdgeS005G035082F04LogY) := pow_two q11EdgeS005G035082F04LogY
  have hBridge8 : (q11EdgeS005G035082F04LogY ^ 2) = N3.frac (50029602801170856112561) (5869457058629745486688689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082F04LogH0 = N3.frac (298845268772089286355911153594663091691573719927440901564480909338477037191319612381856981764228688311114261961189337073624812) (297994239095902974786968967098574464040615299017956851605911835742476606994003245916343239844957190230269622932140342950626985) := by simp only [q11EdgeS005G035082F04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G035082F04LogH1 = N3.frac (17010522341512467392221054557016319821116326898586990283625173111969134968068257806860133418210105907) (50770324430224427092028764649138423333036301641065635060398958334551831809245694933743458337202399865) := by simp only [q11EdgeS005G035082F04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5869457058629745486688689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (50770324430224427092028764649138423333036301641065635060398958334551831809245694933743458337202399865 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (297994239095902974786968967098574464040615299017956851605911835742476606994003245916343239844957190230269622932140342950626985 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (50029602801170856112561 : Int) * (17010522341512467392221054557016319821116326898586990283625173111969134968068257806860133418210105907 : Int) * (297994239095902974786968967098574464040615299017956851605911835742476606994003245916343239844957190230269622932140342950626985 : Int) = (851029676186311568942186496088627650958420909484049958569073596000430197316366465513741919271498080844639029048994122997827 : Int) * 5869457058629745486688689 * 50770324430224427092028764649138423333036301641065635060398958334551831809245694933743458337202399865 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G035082F04LogY ^ 2) * q11EdgeS005G035082F04LogH1) = N3.frac (851029676186311568942186496088627650958420909484049958569073596000430197316366465513741919271498080844639029048994122997827) (297994239095902974786968967098574464040615299017956851605911835742476606994003245916343239844957190230269622932140342950626985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (297994239095902974786968967098574464040615299017956851605911835742476606994003245916343239844957190230269622932140342950626985 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (297994239095902974786968967098574464040615299017956851605911835742476606994003245916343239844957190230269622932140342950626985 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 297994239095902974786968967098574464040615299017956851605911835742476606994003245916343239844957190230269622932140342950626985 + (851029676186311568942186496088627650958420909484049958569073596000430197316366465513741919271498080844639029048994122997827 : Int) * 1) * (297994239095902974786968967098574464040615299017956851605911835742476606994003245916343239844957190230269622932140342950626985 : Int) = (298845268772089286355911153594663091691573719927440901564480909338477037191319612381856981764228688311114261961189337073624812 : Int) * 1 * 297994239095902974786968967098574464040615299017956851605911835742476606994003245916343239844957190230269622932140342950626985 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G035082F04LogY ^ 2) * q11EdgeS005G035082F04LogH1)) = N3.frac (298845268772089286355911153594663091691573719927440901564480909338477037191319612381856981764228688311114261961189337073624812) (297994239095902974786968967098574464040615299017956851605911835742476606994003245916343239844957190230269622932140342950626985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (297994239095902974786968967098574464040615299017956851605911835742476606994003245916343239844957190230269622932140342950626985 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (297994239095902974786968967098574464040615299017956851605911835742476606994003245916343239844957190230269622932140342950626985 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (298845268772089286355911153594663091691573719927440901564480909338477037191319612381856981764228688311114261961189337073624812 : Int) * 297994239095902974786968967098574464040615299017956851605911835742476606994003245916343239844957190230269622932140342950626985 = (298845268772089286355911153594663091691573719927440901564480909338477037191319612381856981764228688311114261961189337073624812 : Int) * 297994239095902974786968967098574464040615299017956851605911835742476606994003245916343239844957190230269622932140342950626985 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G035082F04LogY ^ 2) * q11EdgeS005G035082F04LogH1)) = q11EdgeS005G035082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G035082F04LogY ^ 2) 0 5 q11EdgeS005G035082F04LogH1 q11EdgeS005G035082F04LogH0 q11EdgeS005G035082F04LogH1_exact hBridge32
theorem q11EdgeS005G035082F04LogP0_exact : (q11EdgeS005G035082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G035082F04LogP0 := by
  have hBridge1 : q11EdgeS005G035082F04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G035082F04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G035082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G035082F04LogP1_exact : (q11EdgeS005G035082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G035082F04LogP1 := by
  have hBridge1 : q11EdgeS005G035082F04LogP1 = N3.frac (50029602801170856112561) (5869457058629745486688689) := by simp only [q11EdgeS005G035082F04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082F04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G035082F04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082F04LogY = N3.frac (223672981831) (2422696237383) := by simp only [q11EdgeS005G035082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2422696237383 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2422696237383 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5869457058629745486688689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (223672981831 : Int) * (223672981831 : Int) * (5869457058629745486688689 : Int) = (50029602801170856112561 : Int) * 2422696237383 * 2422696237383 := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082F04LogY * q11EdgeS005G035082F04LogY) = N3.frac (50029602801170856112561) (5869457058629745486688689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082F04LogY ^ 2) = (q11EdgeS005G035082F04LogY * q11EdgeS005G035082F04LogY) := pow_two q11EdgeS005G035082F04LogY
  have hBridge10 : (q11EdgeS005G035082F04LogY ^ 2) = N3.frac (50029602801170856112561) (5869457058629745486688689) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5869457058629745486688689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5869457058629745486688689 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (50029602801170856112561 : Int) * (5869457058629745486688689 : Int) = (50029602801170856112561 : Int) * 1 * 5869457058629745486688689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082F04LogP0 * (q11EdgeS005G035082F04LogY ^ 2)) = N3.frac (50029602801170856112561) (5869457058629745486688689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5869457058629745486688689 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5869457058629745486688689 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (50029602801170856112561 : Int) * 5869457058629745486688689 = (50029602801170856112561 : Int) * 5869457058629745486688689 := by decide +kernel
  have hBridge19 : (q11EdgeS005G035082F04LogP0 * (q11EdgeS005G035082F04LogY ^ 2)) = q11EdgeS005G035082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082F04LogY ^ 2) 0 q11EdgeS005G035082F04LogP0 q11EdgeS005G035082F04LogP1 q11EdgeS005G035082F04LogP0_exact hBridge19
theorem q11EdgeS005G035082F04LogP2_exact : (q11EdgeS005G035082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G035082F04LogP2 := by
  have hBridge1 : q11EdgeS005G035082F04LogP2 = N3.frac (2502961156442922772496128745577921457101978721) (34450526163098543547573720777638697774490000538721) := by simp only [q11EdgeS005G035082F04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082F04LogP1 = N3.frac (50029602801170856112561) (5869457058629745486688689) := by simp only [q11EdgeS005G035082F04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082F04LogY = N3.frac (223672981831) (2422696237383) := by simp only [q11EdgeS005G035082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2422696237383 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2422696237383 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5869457058629745486688689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (223672981831 : Int) * (223672981831 : Int) * (5869457058629745486688689 : Int) = (50029602801170856112561 : Int) * 2422696237383 * 2422696237383 := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082F04LogY * q11EdgeS005G035082F04LogY) = N3.frac (50029602801170856112561) (5869457058629745486688689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082F04LogY ^ 2) = (q11EdgeS005G035082F04LogY * q11EdgeS005G035082F04LogY) := pow_two q11EdgeS005G035082F04LogY
  have hBridge10 : (q11EdgeS005G035082F04LogY ^ 2) = N3.frac (50029602801170856112561) (5869457058629745486688689) := hBridge9.trans hBridge8
  have hInt11 : (5869457058629745486688689 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5869457058629745486688689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (34450526163098543547573720777638697774490000538721 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (50029602801170856112561 : Int) * (50029602801170856112561 : Int) * (34450526163098543547573720777638697774490000538721 : Int) = (2502961156442922772496128745577921457101978721 : Int) * 5869457058629745486688689 * 5869457058629745486688689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082F04LogP1 * (q11EdgeS005G035082F04LogY ^ 2)) = N3.frac (2502961156442922772496128745577921457101978721) (34450526163098543547573720777638697774490000538721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (34450526163098543547573720777638697774490000538721 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (34450526163098543547573720777638697774490000538721 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2502961156442922772496128745577921457101978721 : Int) * 34450526163098543547573720777638697774490000538721 = (2502961156442922772496128745577921457101978721 : Int) * 34450526163098543547573720777638697774490000538721 := by decide +kernel
  have hBridge19 : (q11EdgeS005G035082F04LogP1 * (q11EdgeS005G035082F04LogY ^ 2)) = q11EdgeS005G035082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082F04LogY ^ 2) 1 q11EdgeS005G035082F04LogP1 q11EdgeS005G035082F04LogP2 q11EdgeS005G035082F04LogP1_exact hBridge19
theorem q11EdgeS005G035082F04LogP3_exact : (q11EdgeS005G035082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G035082F04LogP3 := by
  have hBridge1 : q11EdgeS005G035082F04LogP3 = N3.frac (125222152483598694548580031195011224461878365042255030330211002814481) (202205883961507468940088840178629852995586603863454316665830861944417226769) := by simp only [q11EdgeS005G035082F04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082F04LogP2 = N3.frac (2502961156442922772496128745577921457101978721) (34450526163098543547573720777638697774490000538721) := by simp only [q11EdgeS005G035082F04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082F04LogY = N3.frac (223672981831) (2422696237383) := by simp only [q11EdgeS005G035082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2422696237383 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2422696237383 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5869457058629745486688689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (223672981831 : Int) * (223672981831 : Int) * (5869457058629745486688689 : Int) = (50029602801170856112561 : Int) * 2422696237383 * 2422696237383 := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082F04LogY * q11EdgeS005G035082F04LogY) = N3.frac (50029602801170856112561) (5869457058629745486688689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082F04LogY ^ 2) = (q11EdgeS005G035082F04LogY * q11EdgeS005G035082F04LogY) := pow_two q11EdgeS005G035082F04LogY
  have hBridge10 : (q11EdgeS005G035082F04LogY ^ 2) = N3.frac (50029602801170856112561) (5869457058629745486688689) := hBridge9.trans hBridge8
  have hInt11 : (34450526163098543547573720777638697774490000538721 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5869457058629745486688689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (202205883961507468940088840178629852995586603863454316665830861944417226769 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2502961156442922772496128745577921457101978721 : Int) * (50029602801170856112561 : Int) * (202205883961507468940088840178629852995586603863454316665830861944417226769 : Int) = (125222152483598694548580031195011224461878365042255030330211002814481 : Int) * 34450526163098543547573720777638697774490000538721 * 5869457058629745486688689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082F04LogP2 * (q11EdgeS005G035082F04LogY ^ 2)) = N3.frac (125222152483598694548580031195011224461878365042255030330211002814481) (202205883961507468940088840178629852995586603863454316665830861944417226769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (202205883961507468940088840178629852995586603863454316665830861944417226769 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (202205883961507468940088840178629852995586603863454316665830861944417226769 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (125222152483598694548580031195011224461878365042255030330211002814481 : Int) * 202205883961507468940088840178629852995586603863454316665830861944417226769 = (125222152483598694548580031195011224461878365042255030330211002814481 : Int) * 202205883961507468940088840178629852995586603863454316665830861944417226769 := by decide +kernel
  have hBridge19 : (q11EdgeS005G035082F04LogP2 * (q11EdgeS005G035082F04LogY ^ 2)) = q11EdgeS005G035082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082F04LogY ^ 2) 2 q11EdgeS005G035082F04LogP2 q11EdgeS005G035082F04LogP3 q11EdgeS005G035082F04LogP2_exact hBridge19
theorem q11EdgeS005G035082F04LogP4_exact : (q11EdgeS005G035082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G035082F04LogP4 := by
  have hBridge1 : q11EdgeS005G035082F04LogP4 = N3.frac (6264814550662093325527451403508745779457001298547619875355814514311744521057032653536795841) (1186838752914337256696776316473365740252796661739196663749586038989523340995353907542054870220315841) := by simp only [q11EdgeS005G035082F04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082F04LogP3 = N3.frac (125222152483598694548580031195011224461878365042255030330211002814481) (202205883961507468940088840178629852995586603863454316665830861944417226769) := by simp only [q11EdgeS005G035082F04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082F04LogY = N3.frac (223672981831) (2422696237383) := by simp only [q11EdgeS005G035082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2422696237383 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2422696237383 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5869457058629745486688689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (223672981831 : Int) * (223672981831 : Int) * (5869457058629745486688689 : Int) = (50029602801170856112561 : Int) * 2422696237383 * 2422696237383 := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082F04LogY * q11EdgeS005G035082F04LogY) = N3.frac (50029602801170856112561) (5869457058629745486688689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082F04LogY ^ 2) = (q11EdgeS005G035082F04LogY * q11EdgeS005G035082F04LogY) := pow_two q11EdgeS005G035082F04LogY
  have hBridge10 : (q11EdgeS005G035082F04LogY ^ 2) = N3.frac (50029602801170856112561) (5869457058629745486688689) := hBridge9.trans hBridge8
  have hInt11 : (202205883961507468940088840178629852995586603863454316665830861944417226769 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5869457058629745486688689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1186838752914337256696776316473365740252796661739196663749586038989523340995353907542054870220315841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (125222152483598694548580031195011224461878365042255030330211002814481 : Int) * (50029602801170856112561 : Int) * (1186838752914337256696776316473365740252796661739196663749586038989523340995353907542054870220315841 : Int) = (6264814550662093325527451403508745779457001298547619875355814514311744521057032653536795841 : Int) * 202205883961507468940088840178629852995586603863454316665830861944417226769 * 5869457058629745486688689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082F04LogP3 * (q11EdgeS005G035082F04LogY ^ 2)) = N3.frac (6264814550662093325527451403508745779457001298547619875355814514311744521057032653536795841) (1186838752914337256696776316473365740252796661739196663749586038989523340995353907542054870220315841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1186838752914337256696776316473365740252796661739196663749586038989523340995353907542054870220315841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1186838752914337256696776316473365740252796661739196663749586038989523340995353907542054870220315841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6264814550662093325527451403508745779457001298547619875355814514311744521057032653536795841 : Int) * 1186838752914337256696776316473365740252796661739196663749586038989523340995353907542054870220315841 = (6264814550662093325527451403508745779457001298547619875355814514311744521057032653536795841 : Int) * 1186838752914337256696776316473365740252796661739196663749586038989523340995353907542054870220315841 := by decide +kernel
  have hBridge19 : (q11EdgeS005G035082F04LogP3 * (q11EdgeS005G035082F04LogY ^ 2)) = q11EdgeS005G035082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082F04LogY ^ 2) 3 q11EdgeS005G035082F04LogP3 q11EdgeS005G035082F04LogP4 q11EdgeS005G035082F04LogP3_exact hBridge19
theorem q11EdgeS005G035082F04LogP5_exact : (q11EdgeS005G035082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G035082F04LogP5 := by
  have hBridge1 : q11EdgeS005G035082F04LogP5 = N3.frac (313426183592620202503373300793674734127612268124121479643308704004089742112454409291466939169212085945965172658801) (6966099095748381228786287542564078380170227769250939388190146809564388215444231722719712100271726524863445730881202822222449) := by simp only [q11EdgeS005G035082F04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082F04LogP4 = N3.frac (6264814550662093325527451403508745779457001298547619875355814514311744521057032653536795841) (1186838752914337256696776316473365740252796661739196663749586038989523340995353907542054870220315841) := by simp only [q11EdgeS005G035082F04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082F04LogY = N3.frac (223672981831) (2422696237383) := by simp only [q11EdgeS005G035082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2422696237383 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2422696237383 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5869457058629745486688689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (223672981831 : Int) * (223672981831 : Int) * (5869457058629745486688689 : Int) = (50029602801170856112561 : Int) * 2422696237383 * 2422696237383 := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082F04LogY * q11EdgeS005G035082F04LogY) = N3.frac (50029602801170856112561) (5869457058629745486688689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082F04LogY ^ 2) = (q11EdgeS005G035082F04LogY * q11EdgeS005G035082F04LogY) := pow_two q11EdgeS005G035082F04LogY
  have hBridge10 : (q11EdgeS005G035082F04LogY ^ 2) = N3.frac (50029602801170856112561) (5869457058629745486688689) := hBridge9.trans hBridge8
  have hInt11 : (1186838752914337256696776316473365740252796661739196663749586038989523340995353907542054870220315841 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5869457058629745486688689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6966099095748381228786287542564078380170227769250939388190146809564388215444231722719712100271726524863445730881202822222449 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6264814550662093325527451403508745779457001298547619875355814514311744521057032653536795841 : Int) * (50029602801170856112561 : Int) * (6966099095748381228786287542564078380170227769250939388190146809564388215444231722719712100271726524863445730881202822222449 : Int) = (313426183592620202503373300793674734127612268124121479643308704004089742112454409291466939169212085945965172658801 : Int) * 1186838752914337256696776316473365740252796661739196663749586038989523340995353907542054870220315841 * 5869457058629745486688689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082F04LogP4 * (q11EdgeS005G035082F04LogY ^ 2)) = N3.frac (313426183592620202503373300793674734127612268124121479643308704004089742112454409291466939169212085945965172658801) (6966099095748381228786287542564078380170227769250939388190146809564388215444231722719712100271726524863445730881202822222449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6966099095748381228786287542564078380170227769250939388190146809564388215444231722719712100271726524863445730881202822222449 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6966099095748381228786287542564078380170227769250939388190146809564388215444231722719712100271726524863445730881202822222449 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (313426183592620202503373300793674734127612268124121479643308704004089742112454409291466939169212085945965172658801 : Int) * 6966099095748381228786287542564078380170227769250939388190146809564388215444231722719712100271726524863445730881202822222449 = (313426183592620202503373300793674734127612268124121479643308704004089742112454409291466939169212085945965172658801 : Int) * 6966099095748381228786287542564078380170227769250939388190146809564388215444231722719712100271726524863445730881202822222449 := by decide +kernel
  have hBridge19 : (q11EdgeS005G035082F04LogP4 * (q11EdgeS005G035082F04LogY ^ 2)) = q11EdgeS005G035082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082F04LogY ^ 2) 4 q11EdgeS005G035082F04LogP4 q11EdgeS005G035082F04LogP5 q11EdgeS005G035082F04LogP4_exact hBridge19
theorem q11EdgeS005G035082F04LogP6_exact : (q11EdgeS005G035082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G035082F04LogP6 := by
  have hBridge1 : q11EdgeS005G035082F04LogP6 = N3.frac (15680587472625642705395417470023683964256327221795440063447921030595863099506410560455885777732793227620816976681264558605178903303299361) (40887219508654623460748088881107360024454711428760826989981541710603887175904929611464402510494703808459378990403901248533162385594934436048770179361) := by simp only [q11EdgeS005G035082F04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082F04LogP5 = N3.frac (313426183592620202503373300793674734127612268124121479643308704004089742112454409291466939169212085945965172658801) (6966099095748381228786287542564078380170227769250939388190146809564388215444231722719712100271726524863445730881202822222449) := by simp only [q11EdgeS005G035082F04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082F04LogY = N3.frac (223672981831) (2422696237383) := by simp only [q11EdgeS005G035082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2422696237383 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2422696237383 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5869457058629745486688689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (223672981831 : Int) * (223672981831 : Int) * (5869457058629745486688689 : Int) = (50029602801170856112561 : Int) * 2422696237383 * 2422696237383 := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082F04LogY * q11EdgeS005G035082F04LogY) = N3.frac (50029602801170856112561) (5869457058629745486688689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082F04LogY ^ 2) = (q11EdgeS005G035082F04LogY * q11EdgeS005G035082F04LogY) := pow_two q11EdgeS005G035082F04LogY
  have hBridge10 : (q11EdgeS005G035082F04LogY ^ 2) = N3.frac (50029602801170856112561) (5869457058629745486688689) := hBridge9.trans hBridge8
  have hInt11 : (6966099095748381228786287542564078380170227769250939388190146809564388215444231722719712100271726524863445730881202822222449 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5869457058629745486688689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (40887219508654623460748088881107360024454711428760826989981541710603887175904929611464402510494703808459378990403901248533162385594934436048770179361 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (313426183592620202503373300793674734127612268124121479643308704004089742112454409291466939169212085945965172658801 : Int) * (50029602801170856112561 : Int) * (40887219508654623460748088881107360024454711428760826989981541710603887175904929611464402510494703808459378990403901248533162385594934436048770179361 : Int) = (15680587472625642705395417470023683964256327221795440063447921030595863099506410560455885777732793227620816976681264558605178903303299361 : Int) * 6966099095748381228786287542564078380170227769250939388190146809564388215444231722719712100271726524863445730881202822222449 * 5869457058629745486688689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082F04LogP5 * (q11EdgeS005G035082F04LogY ^ 2)) = N3.frac (15680587472625642705395417470023683964256327221795440063447921030595863099506410560455885777732793227620816976681264558605178903303299361) (40887219508654623460748088881107360024454711428760826989981541710603887175904929611464402510494703808459378990403901248533162385594934436048770179361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40887219508654623460748088881107360024454711428760826989981541710603887175904929611464402510494703808459378990403901248533162385594934436048770179361 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (40887219508654623460748088881107360024454711428760826989981541710603887175904929611464402510494703808459378990403901248533162385594934436048770179361 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (15680587472625642705395417470023683964256327221795440063447921030595863099506410560455885777732793227620816976681264558605178903303299361 : Int) * 40887219508654623460748088881107360024454711428760826989981541710603887175904929611464402510494703808459378990403901248533162385594934436048770179361 = (15680587472625642705395417470023683964256327221795440063447921030595863099506410560455885777732793227620816976681264558605178903303299361 : Int) * 40887219508654623460748088881107360024454711428760826989981541710603887175904929611464402510494703808459378990403901248533162385594934436048770179361 := by decide +kernel
  have hBridge19 : (q11EdgeS005G035082F04LogP5 * (q11EdgeS005G035082F04LogY ^ 2)) = q11EdgeS005G035082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082F04LogY ^ 2) 5 q11EdgeS005G035082F04LogP5 q11EdgeS005G035082F04LogP6 q11EdgeS005G035082F04LogP5_exact hBridge19
def q11EdgeS005G035082F04LogPositive : QI := ⟨((813023985745 : Rat) / 274877906944), ((1626047971491 : Rat) / 549755813888)⟩
theorem q11EdgeS005G035082F04LogPositive_exact : logPos q11EdgeS005G035082F04LogArgument q11EdgeS005G035082F04LogK = q11EdgeS005G035082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G035082F04LogArgument q11EdgeS005G035082F04LogK q11EdgeS005G035082F04LogDown q11EdgeS005G035082F04LogUp q11EdgeS005G035082F04LogY q11EdgeS005G035082F04LogH0 q11EdgeS005G035082F04LogP6 q11EdgeS005G035082F04LogPositive
    q11EdgeS005G035082F04LogDown_exact q11EdgeS005G035082F04LogUp_exact q11EdgeS005G035082F04LogY_exact q11EdgeS005G035082F04LogH0_exact q11EdgeS005G035082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082F04LogDown = N3.frac (1323184609607) (1099511627776) := by simp only [q11EdgeS005G035082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G035082F04LogUp = N3.frac (165398076201) (137438953472) := by simp only [q11EdgeS005G035082F04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G035082F04LogY = N3.frac (223672981831) (2422696237383) := by simp only [q11EdgeS005G035082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G035082F04LogH0 = N3.frac (298845268772089286355911153594663091691573719927440901564480909338477037191319612381856981764228688311114261961189337073624812) (297994239095902974786968967098574464040615299017956851605911835742476606994003245916343239844957190230269622932140342950626985) := by simp only [q11EdgeS005G035082F04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G035082F04LogP6 = N3.frac (15680587472625642705395417470023683964256327221795440063447921030595863099506410560455885777732793227620816976681264558605178903303299361) (40887219508654623460748088881107360024454711428760826989981541710603887175904929611464402510494703808459378990403901248533162385594934436048770179361) := by simp only [q11EdgeS005G035082F04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1323184609607 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G035082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2422696237383 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2422696237383 ≤ (223672981831 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G035082F04LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2422696237383 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (297994239095902974786968967098574464040615299017956851605911835742476606994003245916343239844957190230269622932140342950626985 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (721949521819454212707226432568902276494244519822989519337887485572124409914268085926013627158725709057585982831298580805383224700245580255 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (223672981831 : Int) * (298845268772089286355911153594663091691573719927440901564480909338477037191319612381856981764228688311114261961189337073624812 : Int) * (721949521819454212707226432568902276494244519822989519337887485572124409914268085926013627158725709057585982831298580805383224700245580255 : Int) = (66843612372339838626995471657429328046495655713127571413958397909411532568904742931201059316190821726340822391010077018419817283786790772 : Int) * 2422696237383 * 297994239095902974786968967098574464040615299017956851605911835742476606994003245916343239844957190230269622932140342950626985 := by decide +kernel
  have hBridge21 : (q11EdgeS005G035082F04LogY * q11EdgeS005G035082F04LogH0) = N3.frac (66843612372339838626995471657429328046495655713127571413958397909411532568904742931201059316190821726340822391010077018419817283786790772) (721949521819454212707226432568902276494244519822989519337887485572124409914268085926013627158725709057585982831298580805383224700245580255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (721949521819454212707226432568902276494244519822989519337887485572124409914268085926013627158725709057585982831298580805383224700245580255 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (721949521819454212707226432568902276494244519822989519337887485572124409914268085926013627158725709057585982831298580805383224700245580255 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (66843612372339838626995471657429328046495655713127571413958397909411532568904742931201059316190821726340822391010077018419817283786790772 : Int) * (721949521819454212707226432568902276494244519822989519337887485572124409914268085926013627158725709057585982831298580805383224700245580255 : Int) = (133687224744679677253990943314858656092991311426255142827916795818823065137809485862402118632381643452681644782020154036839634567573581544 : Int) * 1 * 721949521819454212707226432568902276494244519822989519337887485572124409914268085926013627158725709057585982831298580805383224700245580255 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G035082F04LogY * q11EdgeS005G035082F04LogH0)) = N3.frac (133687224744679677253990943314858656092991311426255142827916795818823065137809485862402118632381643452681644782020154036839634567573581544) (721949521819454212707226432568902276494244519822989519337887485572124409914268085926013627158725709057585982831298580805383224700245580255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2422696237383 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (40887219508654623460748088881107360024454711428760826989981541710603887175904929611464402510494703808459378990403901248533162385594934436048770179361 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (99057312860670350262821032922666859565714776244745903598851714538901510933798718827816268062819738086703577806048332818265588459478991858159932551022388743252263 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (223672981831 : Int) * (15680587472625642705395417470023683964256327221795440063447921030595863099506410560455885777732793227620816976681264558605178903303299361 : Int) * (99057312860670350262821032922666859565714776244745903598851714538901510933798718827816268062819738086703577806048332818265588459478991858159932551022388743252263 : Int) = (3507323756864001590708606897443267450476791532107442172510236327891191282159660714356875866639838363974510842982604838295000415541063383855306909991 : Int) * 2422696237383 * 40887219508654623460748088881107360024454711428760826989981541710603887175904929611464402510494703808459378990403901248533162385594934436048770179361 := by decide +kernel
  have hBridge31 : (q11EdgeS005G035082F04LogY * q11EdgeS005G035082F04LogP6) = N3.frac (3507323756864001590708606897443267450476791532107442172510236327891191282159660714356875866639838363974510842982604838295000415541063383855306909991) (99057312860670350262821032922666859565714776244745903598851714538901510933798718827816268062819738086703577806048332818265588459478991858159932551022388743252263) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2422696237383 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2422696237383 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (5869457058629745486688689 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (223672981831 : Int) * (223672981831 : Int) * (5869457058629745486688689 : Int) = (50029602801170856112561 : Int) * 2422696237383 * 2422696237383 := by decide +kernel
  have hBridge36 : (q11EdgeS005G035082F04LogY * q11EdgeS005G035082F04LogY) = N3.frac (50029602801170856112561) (5869457058629745486688689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G035082F04LogY ^ 2) = (q11EdgeS005G035082F04LogY * q11EdgeS005G035082F04LogY) := pow_two q11EdgeS005G035082F04LogY
  have hBridge38 : (q11EdgeS005G035082F04LogY ^ 2) = N3.frac (50029602801170856112561) (5869457058629745486688689) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (5869457058629745486688689 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (5869457058629745486688689 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 5869457058629745486688689 - (50029602801170856112561 : Int) * 1) * (5869457058629745486688689 : Int) = (5819427455828574630576128 : Int) * 1 * 5869457058629745486688689 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G035082F04LogY ^ 2)) = N3.frac (5819427455828574630576128) (5869457058629745486688689) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (99057312860670350262821032922666859565714776244745903598851714538901510933798718827816268062819738086703577806048332818265588459478991858159932551022388743252263 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (5869457058629745486688689 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (98212976158405148342649582400421439975425333256700437582220359781601714365731841356183647617644103474529755226957849006499933991418629975047496443288896485195776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5819427455828574630576128 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3507323756864001590708606897443267450476791532107442172510236327891191282159660714356875866639838363974510842982604838295000415541063383855306909991 : Int) * 5869457058629745486688689 * (98212976158405148342649582400421439975425333256700437582220359781601714365731841356183647617644103474529755226957849006499933991418629975047496443288896485195776 : Int) = (3507323756864001590708606897443267450476791532107442172510236327891191282159660714356875866639838363974510842982604838295000415541063383855306909991 : Int) * 99057312860670350262821032922666859565714776244745903598851714538901510933798718827816268062819738086703577806048332818265588459478991858159932551022388743252263 * (5819427455828574630576128 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G035082F04LogY * q11EdgeS005G035082F04LogP6) / ((1 : Rat) - (q11EdgeS005G035082F04LogY ^ 2))) = N3.frac (3507323756864001590708606897443267450476791532107442172510236327891191282159660714356875866639838363974510842982604838295000415541063383855306909991) (98212976158405148342649582400421439975425333256700437582220359781601714365731841356183647617644103474529755226957849006499933991418629975047496443288896485195776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (98212976158405148342649582400421439975425333256700437582220359781601714365731841356183647617644103474529755226957849006499933991418629975047496443288896485195776 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (49106488079202574171324791200210719987712666628350218791110179890800857182865920678091823808822051737264877613478924503249966995709314987523748221644448242597888 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (3507323756864001590708606897443267450476791532107442172510236327891191282159660714356875866639838363974510842982604838295000415541063383855306909991 : Int) * (49106488079202574171324791200210719987712666628350218791110179890800857182865920678091823808822051737264877613478924503249966995709314987523748221644448242597888 : Int) = (3507323756864001590708606897443267450476791532107442172510236327891191282159660714356875866639838363974510842982604838295000415541063383855306909991 : Int) * 1 * 98212976158405148342649582400421439975425333256700437582220359781601714365731841356183647617644103474529755226957849006499933991418629975047496443288896485195776 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G035082F04LogY * q11EdgeS005G035082F04LogP6) / ((1 : Rat) - (q11EdgeS005G035082F04LogY ^ 2)))) = N3.frac (3507323756864001590708606897443267450476791532107442172510236327891191282159660714356875866639838363974510842982604838295000415541063383855306909991) (49106488079202574171324791200210719987712666628350218791110179890800857182865920678091823808822051737264877613478924503249966995709314987523748221644448242597888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge60 : (q11EdgeS005G035082F04LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS005G035082F04LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS005G035082F04LogK : Rat) = N3.frac (4) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (4 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G035082F04LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((165398076201 : Int) * 1099511627776 - (1323184609607 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G035082F04LogUp - q11EdgeS005G035082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1323184609607 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1323184609607 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1323184609607 : Int) = (1 : Int) * 1099511627776 * (1323184609607 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G035082F04LogUp - q11EdgeS005G035082F04LogDown) / q11EdgeS005G035082F04LogDown) = N3.frac (1) (1323184609607) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (721949521819454212707226432568902276494244519822989519337887485572124409914268085926013627158725709057585982831298580805383224700245580255 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (49106488079202574171324791200210719987712666628350218791110179890800857182865920678091823808822051737264877613478924503249966995709314987523748221644448242597888 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (2700856844356141579422863516011589599324196664559262033511059893994047145057625637295050309485212845549568268741340847678748184764012324313806152190444653342883840 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((133687224744679677253990943314858656092991311426255142827916795818823065137809485862402118632381643452681644782020154036839634567573581544 : Int) * 49106488079202574171324791200210719987712666628350218791110179890800857182865920678091823808822051737264877613478924503249966995709314987523748221644448242597888 - (3507323756864001590708606897443267450476791532107442172510236327891191282159660714356875866639838363974510842982604838295000415541063383855306909991 : Int) * 721949521819454212707226432568902276494244519822989519337887485572124409914268085926013627158725709057585982831298580805383224700245580255) * (2700856844356141579422863516011589599324196664559262033511059893994047145057625637295050309485212845549568268741340847678748184764012324313806152190444653342883840 : Int) = (500131996825123318381362621900587064420971730654187573433693469830926785622948639411315130835771287539534138860389949274869243260299546655959779547293311689238687 : Int) * 721949521819454212707226432568902276494244519822989519337887485572124409914268085926013627158725709057585982831298580805383224700245580255 * 49106488079202574171324791200210719987712666628350218791110179890800857182865920678091823808822051737264877613478924503249966995709314987523748221644448242597888 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G035082F04LogY * q11EdgeS005G035082F04LogH0)) - ((2 : Rat) * ((q11EdgeS005G035082F04LogY * q11EdgeS005G035082F04LogP6) / ((1 : Rat) - (q11EdgeS005G035082F04LogY ^ 2))))) = N3.frac (500131996825123318381362621900587064420971730654187573433693469830926785622948639411315130835771287539534138860389949274869243260299546655959779547293311689238687) (2700856844356141579422863516011589599324196664559262033511059893994047145057625637295050309485212845549568268741340847678748184764012324313806152190444653342883840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G035082F04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (2700856844356141579422863516011589599324196664559262033511059893994047145057625637295050309485212845549568268741340847678748184764012324313806152190444653342883840 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (257573780475248487417494155503424606258792559104849055625062932395367350106966556291108160923501286082226588129171452300906008221055252486591925829929795584000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((500131996825123318381362621900587064420971730654187573433693469830926785622948639411315130835771287539534138860389949274869243260299546655959779547293311689238687 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 2700856844356141579422863516011589599324196664559262033511059893994047145057625637295050309485212845549568268741340847678748184764012324313806152190444653342883840) * (257573780475248487417494155503424606258792559104849055625062932395367350106966556291108160923501286082226588129171452300906008221055252486591925829929795584000000000000000000000 : Int) = (761842462908848343832804273970664724712909633033680599288664004927953898248137381147374497397336623361443117980192596800684460108683286010842163241797027750489769836603391717487 : Int) * 2700856844356141579422863516011589599324196664559262033511059893994047145057625637295050309485212845549568268741340847678748184764012324313806152190444653342883840 * 250000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G035082F04LogY * q11EdgeS005G035082F04LogH0)) - ((2 : Rat) * ((q11EdgeS005G035082F04LogY * q11EdgeS005G035082F04LogP6) / ((1 : Rat) - (q11EdgeS005G035082F04LogY ^ 2))))) + ((q11EdgeS005G035082F04LogK : Rat) * L2.lo)) = N3.frac (761842462908848343832804273970664724712909633033680599288664004927953898248137381147374497397336623361443117980192596800684460108683286010842163241797027750489769836603391717487) (257573780475248487417494155503424606258792559104849055625062932395367350106966556291108160923501286082226588129171452300906008221055252486591925829929795584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (721949521819454212707226432568902276494244519822989519337887485572124409914268085926013627158725709057585982831298580805383224700245580255 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (49106488079202574171324791200210719987712666628350218791110179890800857182865920678091823808822051737264877613478924503249966995709314987523748221644448242597888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (2700856844356141579422863516011589599324196664559262033511059893994047145057625637295050309485212845549568268741340847678748184764012324313806152190444653342883840 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((133687224744679677253990943314858656092991311426255142827916795818823065137809485862402118632381643452681644782020154036839634567573581544 : Int) * 49106488079202574171324791200210719987712666628350218791110179890800857182865920678091823808822051737264877613478924503249966995709314987523748221644448242597888 + (3507323756864001590708606897443267450476791532107442172510236327891191282159660714356875866639838363974510842982604838295000415541063383855306909991 : Int) * 721949521819454212707226432568902276494244519822989519337887485572124409914268085926013627158725709057585982831298580805383224700245580255) * (2700856844356141579422863516011589599324196664559262033511059893994047145057625637295050309485212845549568268741340847678748184764012324313806152190444653342883840 : Int) = (500131996825509123994617662075565011179690490073740020502225288469902911619016670452352693514350543884864521080427145467597329792511996701669296519517395449337697 : Int) * 721949521819454212707226432568902276494244519822989519337887485572124409914268085926013627158725709057585982831298580805383224700245580255 * 49106488079202574171324791200210719987712666628350218791110179890800857182865920678091823808822051737264877613478924503249966995709314987523748221644448242597888 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G035082F04LogY * q11EdgeS005G035082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G035082F04LogY * q11EdgeS005G035082F04LogP6) / ((1 : Rat) - (q11EdgeS005G035082F04LogY ^ 2))))) = N3.frac (500131996825509123994617662075565011179690490073740020502225288469902911619016670452352693514350543884864521080427145467597329792511996701669296519517395449337697) (2700856844356141579422863516011589599324196664559262033511059893994047145057625637295050309485212845549568268741340847678748184764012324313806152190444653342883840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (2700856844356141579422863516011589599324196664559262033511059893994047145057625637295050309485212845549568268741340847678748184764012324313806152190444653342883840 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1323184609607 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (55119527435839624069854357469624277537228503358352286398184895795796880511380115046837761418065568276521801402884507095484656831918618863547064330417237823324160 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((500131996825509123994617662075565011179690490073740020502225288469902911619016670452352693514350543884864521080427145467597329792511996701669296519517395449337697 : Int) * 1323184609607 + (1 : Int) * 2700856844356141579422863516011589599324196664559262033511059893994047145057625637295050309485212845549568268741340847678748184764012324313806152190444653342883840) * (55119527435839624069854357469624277537228503358352286398184895795796880511380115046837761418065568276521801402884507095484656831918618863547064330417237823324160 : Int) = (10206775445460210268375114481865050418870234055089451901399195300272911295379902405857675864035593791909774110659389297345340823905672528640964412284717238070833 : Int) * 2700856844356141579422863516011589599324196664559262033511059893994047145057625637295050309485212845549568268741340847678748184764012324313806152190444653342883840 * 1323184609607 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G035082F04LogY * q11EdgeS005G035082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G035082F04LogY * q11EdgeS005G035082F04LogP6) / ((1 : Rat) - (q11EdgeS005G035082F04LogY ^ 2))))) + ((q11EdgeS005G035082F04LogUp - q11EdgeS005G035082F04LogDown) / q11EdgeS005G035082F04LogDown)) = N3.frac (10206775445460210268375114481865050418870234055089451901399195300272911295379902405857675864035593791909774110659389297345340823905672528640964412284717238070833) (55119527435839624069854357469624277537228503358352286398184895795796880511380115046837761418065568276521801402884507095484656831918618863547064330417237823324160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G035082F04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (55119527435839624069854357469624277537228503358352286398184895795796880511380115046837761418065568276521801402884507095484656831918618863547064330417237823324160 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (5256607764800989539132533785784175637934542022547939910715570048885047961366664414104248182112271144535236492432070455120530780021535765032488282243465216000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((10206775445460210268375114481865050418870234055089451901399195300272911295379902405857675864035593791909774110659389297345340823905672528640964412284717238070833 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 55119527435839624069854357469624277537228503358352286398184895795796880511380115046837761418065568276521801402884507095484656831918618863547064330417237823324160) * (5256607764800989539132533785784175637934542022547939910715570048885047961366664414104248182112271144535236492432070455120530780021535765032488282243465216000000000000000000000 : Int) = (15547805365491424472201770001856866790279078008278999735246902315673097851965573065215871353366033948376151070481602613305064249263044520318188552521724085863197022205711207777 : Int) * 55119527435839624069854357469624277537228503358352286398184895795796880511380115046837761418065568276521801402884507095484656831918618863547064330417237823324160 * 125000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G035082F04LogY * q11EdgeS005G035082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G035082F04LogY * q11EdgeS005G035082F04LogP6) / ((1 : Rat) - (q11EdgeS005G035082F04LogY ^ 2))))) + ((q11EdgeS005G035082F04LogUp - q11EdgeS005G035082F04LogDown) / q11EdgeS005G035082F04LogDown)) + ((q11EdgeS005G035082F04LogK : Rat) * L2.hi)) = N3.frac (15547805365491424472201770001856866790279078008278999735246902315673097851965573065215871353366033948376151070481602613305064249263044520318188552521724085863197022205711207777) (5256607764800989539132533785784175637934542022547939910715570048885047961366664414104248182112271144535236492432070455120530780021535765032488282243465216000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (257573780475248487417494155503424606258792559104849055625062932395367350106966556291108160923501286082226588129171452300906008221055252486591925829929795584000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (3252095942980 : Int) * 257573780475248487417494155503424606258792559104849055625062932395367350106966556291108160923501286082226588129171452300906008221055252486591925829929795584000000000000000000000 ≤ (761842462908848343832804273970664724712909633033680599288664004927953898248137381147374497397336623361443117980192596800684460108683286010842163241797027750489769836603391717487 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (761842462908848343832804273970664724712909633033680599288664004927953898248137381147374497397336623361443117980192596800684460108683286010842163241797027750489769836603391717487 : Int) * 1099511627776 < ((3252095942980 : Int)+1) * 257573780475248487417494155503424606258792559104849055625062932395367350106966556291108160923501286082226588129171452300906008221055252486591925829929795584000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G035082F04LogY * q11EdgeS005G035082F04LogH0)) - ((2 : Rat) * ((q11EdgeS005G035082F04LogY * q11EdgeS005G035082F04LogP6) / ((1 : Rat) - (q11EdgeS005G035082F04LogY ^ 2))))) + ((q11EdgeS005G035082F04LogK : Rat) * L2.lo))) = N3.frac (3252095942980) 1099511627776 := root129_rdn_cert (3252095942980 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (5256607764800989539132533785784175637934542022547939910715570048885047961366664414104248182112271144535236492432070455120530780021535765032488282243465216000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((3252095942982 : Int)-1) * 5256607764800989539132533785784175637934542022547939910715570048885047961366664414104248182112271144535236492432070455120530780021535765032488282243465216000000000000000000000 < (15547805365491424472201770001856866790279078008278999735246902315673097851965573065215871353366033948376151070481602613305064249263044520318188552521724085863197022205711207777 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (15547805365491424472201770001856866790279078008278999735246902315673097851965573065215871353366033948376151070481602613305064249263044520318188552521724085863197022205711207777 : Int) * 1099511627776 ≤ (3252095942982 : Int) * 5256607764800989539132533785784175637934542022547939910715570048885047961366664414104248182112271144535236492432070455120530780021535765032488282243465216000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G035082F04LogY * q11EdgeS005G035082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G035082F04LogY * q11EdgeS005G035082F04LogP6) / ((1 : Rat) - (q11EdgeS005G035082F04LogY ^ 2))))) + ((q11EdgeS005G035082F04LogUp - q11EdgeS005G035082F04LogDown) / q11EdgeS005G035082F04LogDown)) + ((q11EdgeS005G035082F04LogK : Rat) * L2.hi))) = N3.frac (3252095942982) 1099511627776 := root129_rup_cert (3252095942982 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G035082F04LogPositive.lo = N3.frac (813023985745) (274877906944) := by simp only [q11EdgeS005G035082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G035082F04LogPositive.hi = N3.frac (1626047971491) (549755813888) := by simp only [q11EdgeS005G035082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (3252095942980 : Int) * 274877906944 = (813023985745 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G035082F04LogY * q11EdgeS005G035082F04LogH0)) - ((2 : Rat) * ((q11EdgeS005G035082F04LogY * q11EdgeS005G035082F04LogP6) / ((1 : Rat) - (q11EdgeS005G035082F04LogY ^ 2))))) + ((q11EdgeS005G035082F04LogK : Rat) * L2.lo))) = q11EdgeS005G035082F04LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (3252095942982 : Int) * 549755813888 = (1626047971491 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G035082F04LogY * q11EdgeS005G035082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G035082F04LogY * q11EdgeS005G035082F04LogP6) / ((1 : Rat) - (q11EdgeS005G035082F04LogY ^ 2))))) + ((q11EdgeS005G035082F04LogUp - q11EdgeS005G035082F04LogDown) / q11EdgeS005G035082F04LogDown)) + ((q11EdgeS005G035082F04LogK : Rat) * L2.hi))) = q11EdgeS005G035082F04LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G035082F04LogValue : QI := ⟨((813023985745 : Rat) / 274877906944), ((1626047971491 : Rat) / 549755813888)⟩
theorem q11EdgeS005G035082F04LogValue_exact : logI q11EdgeS005G035082F04LogArgument = q11EdgeS005G035082F04LogValue := by
  refine q11LogI082_exact q11EdgeS005G035082F04LogArgument q11EdgeS005G035082F04LogK q11EdgeS005G035082F04LogPositive q11EdgeS005G035082F04LogValue q11EdgeS005G035082F04LogK_exact q11EdgeS005G035082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082F04LogArgument = N3.frac (1273984735996071993289430172413075468146361) (66164285611861082016257581382184025000000) := by simp only [q11EdgeS005G035082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (66164285611861082016257581382184025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 66164285611861082016257581382184025000000 < (1273984735996071993289430172413075468146361 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G035082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G035082F04LogPositive.lo = N3.frac (813023985745) (274877906944) := by simp only [q11EdgeS005G035082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G035082F04LogPositive.hi = N3.frac (1626047971491) (549755813888) := by simp only [q11EdgeS005G035082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G035082F04LogValue.lo = N3.frac (813023985745) (274877906944) := by simp only [q11EdgeS005G035082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G035082F04LogValue.hi = N3.frac (1626047971491) (549755813888) := by simp only [q11EdgeS005G035082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (813023985745 : Int) * 274877906944 = (813023985745 : Int) * 274877906944 := by decide +kernel
  have hBridge16 : q11EdgeS005G035082F04LogPositive.lo = q11EdgeS005G035082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1626047971491 : Int) * 549755813888 = (1626047971491 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G035082F04LogPositive.hi = q11EdgeS005G035082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G035082F04AtanMagnitude : Rat := ((11617146092343991477 : Rat) / 665258453750000000)
def q11EdgeS005G035082F04AtanReduced : Rat := ((665258453750000000 : Rat) / 11617146092343991477)
def q11EdgeS005G035082F04AtanRatio : Rat := ((665258453750000000 : Rat) / 11617146092343991477)
def q11EdgeS005G035082F04AtanDown : Rat := ((15740944453 : Rat) / 274877906944)
def q11EdgeS005G035082F04AtanUp : Rat := ((62963777813 : Rat) / 1099511627776)
def q11EdgeS005G035082F04AtanIndex : Nat := 0
theorem q11EdgeS005G035082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G035082F04AtanArgument = q11EdgeS005G035082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS005G035082F04AtanArgument = N3.frac (11617146092343991477) (665258453750000000) := by simp only [q11EdgeS005G035082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (665258453750000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 665258453750000000 ≤ (11617146092343991477 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G035082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G035082F04AtanMagnitude = N3.frac (11617146092343991477) (665258453750000000) := by simp only [q11EdgeS005G035082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (665258453750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (665258453750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (11617146092343991477 : Int) * 665258453750000000 = (11617146092343991477 : Int) * 665258453750000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G035082F04AtanArgument = q11EdgeS005G035082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G035082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS005G035082F04AtanMagnitude = q11EdgeS005G035082F04AtanReduced := by
  have hBridge1 : q11EdgeS005G035082F04AtanMagnitude = N3.frac (11617146092343991477) (665258453750000000) := by simp only [q11EdgeS005G035082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (665258453750000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 665258453750000000 < (11617146092343991477 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G035082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (665258453750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (11617146092343991477 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (11617146092343991477 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 665258453750000000 * (11617146092343991477 : Int) = (665258453750000000 : Int) * 1 * (11617146092343991477 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G035082F04AtanMagnitude) = N3.frac (665258453750000000) (11617146092343991477) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G035082F04AtanReduced = N3.frac (665258453750000000) (11617146092343991477) := by simp only [q11EdgeS005G035082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (11617146092343991477 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11617146092343991477 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (665258453750000000 : Int) * 11617146092343991477 = (665258453750000000 : Int) * 11617146092343991477 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G035082F04AtanMagnitude) = q11EdgeS005G035082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G035082F04AtanIndex_exact : atIdx q11EdgeS005G035082F04AtanReduced = q11EdgeS005G035082F04AtanIndex := by
  have hBridge1 : q11EdgeS005G035082F04AtanReduced = N3.frac (665258453750000000) (11617146092343991477) := by simp only [q11EdgeS005G035082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (11617146092343991477 : Int) := by decide +kernel
  have hInt11 : 0 < (8 : Int) := by decide +kernel
  have hInt12 : (665258453750000000 : Int) * 8 < (1 : Int) * 11617146092343991477 := by decide +kernel
  have hBridge13 : q11EdgeS005G035082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS005G035082F04AtanIndex]
theorem q11EdgeS005G035082F04AtanRatio_exact : (q11EdgeS005G035082F04AtanReduced - (q11EdgeS005G035082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS005G035082F04AtanReduced * ((q11EdgeS005G035082F04AtanIndex : Rat) / 4)) = q11EdgeS005G035082F04AtanRatio := by
  have hBridge1 : q11EdgeS005G035082F04AtanReduced = N3.frac (665258453750000000) (11617146092343991477) := by simp only [q11EdgeS005G035082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS005G035082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G035082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS005G035082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G035082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (11617146092343991477 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11617146092343991477 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((665258453750000000 : Int) * 1 - (0 : Int) * 11617146092343991477) * (11617146092343991477 : Int) = (665258453750000000 : Int) * 11617146092343991477 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeS005G035082F04AtanReduced - ((q11EdgeS005G035082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (665258453750000000) (11617146092343991477) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (11617146092343991477 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (665258453750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 11617146092343991477 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeS005G035082F04AtanReduced * ((q11EdgeS005G035082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G035082F04AtanReduced * ((q11EdgeS005G035082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (11617146092343991477 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11617146092343991477 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (665258453750000000 : Int) * 1 * (11617146092343991477 : Int) = (665258453750000000 : Int) * 11617146092343991477 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G035082F04AtanReduced - ((q11EdgeS005G035082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G035082F04AtanReduced * ((q11EdgeS005G035082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (665258453750000000) (11617146092343991477) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G035082F04AtanRatio = N3.frac (665258453750000000) (11617146092343991477) := by simp only [q11EdgeS005G035082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (11617146092343991477 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (11617146092343991477 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (665258453750000000 : Int) * 11617146092343991477 = (665258453750000000 : Int) * 11617146092343991477 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G035082F04AtanReduced - ((q11EdgeS005G035082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G035082F04AtanReduced * ((q11EdgeS005G035082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G035082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G035082F04AtanDown_exact : rdn q11EdgeS005G035082F04AtanRatio = q11EdgeS005G035082F04AtanDown := by
  have hBridge1 : q11EdgeS005G035082F04AtanRatio = N3.frac (665258453750000000) (11617146092343991477) := by simp only [q11EdgeS005G035082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (11617146092343991477 : Nat) := by decide +kernel
  have hInt3 : (62963777812 : Int) * 11617146092343991477 ≤ (665258453750000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (665258453750000000 : Int) * 1099511627776 < ((62963777812 : Int)+1) * 11617146092343991477 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G035082F04AtanRatio) = N3.frac (62963777812) 1099511627776 := root129_rdn_cert (62963777812 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G035082F04AtanDown = N3.frac (15740944453) (274877906944) := by simp only [q11EdgeS005G035082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (62963777812 : Int) * 274877906944 = (15740944453 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G035082F04AtanRatio) = q11EdgeS005G035082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G035082F04AtanUp_exact : rup q11EdgeS005G035082F04AtanRatio = q11EdgeS005G035082F04AtanUp := by
  have hBridge1 : q11EdgeS005G035082F04AtanRatio = N3.frac (665258453750000000) (11617146092343991477) := by simp only [q11EdgeS005G035082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (11617146092343991477 : Nat) := by decide +kernel
  have hInt3 : ((62963777813 : Int)-1) * 11617146092343991477 < (665258453750000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (665258453750000000 : Int) * 1099511627776 ≤ (62963777813 : Int) * 11617146092343991477 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G035082F04AtanRatio) = N3.frac (62963777813) 1099511627776 := root129_rup_cert (62963777813 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G035082F04AtanUp = N3.frac (62963777813) (1099511627776) := by simp only [q11EdgeS005G035082F04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (62963777813 : Int) * 1099511627776 = (62963777813 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G035082F04AtanRatio) = q11EdgeS005G035082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G035082F04AtanH0 : Rat := ((8523687841372093606606122485869096225258534722207001260460937148572750529073008331155779996930170087351572210877904413 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS005G035082F04AtanH1 : Rat := ((37570529350725284640159050844860531063196799410727962293354815768280960219428142788065644874203 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS005G035082F04AtanH2 : Rat := ((298233463320890280237689078344487056168700654509498038071203680694911853 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS005G035082F04AtanH3 : Rat := ((563752396613984314901390432008746630496943537359 : Rat) / (693 * 2 ^ 152))
def q11EdgeS005G035082F04AtanH4 : Rat := ((828906504994605674387615 : Rat) / (99 * 2 ^ 76))
def q11EdgeS005G035082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G035082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G035082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G035082F04AtanP1 : Rat := ((247777332272431469209 : Rat) / (1 * 2 ^ 76))
def q11EdgeS005G035082F04AtanP2 : Rat := ((61393606388042909261111246191374315085681 : Rat) / (1 * 2 ^ 152))
def q11EdgeS005G035082F04AtanP3 : Rat := ((15211944009412979146569813476633098613166399824750167548296329 : Rat) / (1 * 2 ^ 228))
def q11EdgeS005G035082F04AtanP4 : Rat := ((3769174905329943115118129369511486755391513866444966737519653811565510374371233761 : Rat) / (1 * 2 ^ 304))
def q11EdgeS005G035082F04AtanP5 : Rat := ((933916102910847741940468847760424535331993108641992707697662613038947656177874306490792485095212765049 : Rat) / (1 * 2 ^ 380))
def q11EdgeS005G035082F04AtanP6 : Rat := ((231403240545515423390179765807734183361568792107765109446383933046477171780797563405424127278360146641409117102750394876241 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS005G035082F04AtanH6_exact : hsum (-q11EdgeS005G035082F04AtanDown ^ 2) 6 0 = q11EdgeS005G035082F04AtanH6 := by
  have hBridge1 : q11EdgeS005G035082F04AtanDown = N3.frac (15740944453) (274877906944) := by simp only [q11EdgeS005G035082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15740944453 : Int) * (15740944453 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (247777332272431469209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G035082F04AtanDown * q11EdgeS005G035082F04AtanDown) = N3.frac (247777332272431469209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082F04AtanDown ^ 2) = (q11EdgeS005G035082F04AtanDown * q11EdgeS005G035082F04AtanDown) := pow_two q11EdgeS005G035082F04AtanDown
  have hBridge8 : (q11EdgeS005G035082F04AtanDown ^ 2) = N3.frac (247777332272431469209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082F04AtanDown ^ 2)) = N3.frac (-247777332272431469209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (247777332272431469209) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082F04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G035082F04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G035082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G035082F04AtanH5_exact : hsum (-q11EdgeS005G035082F04AtanDown ^ 2) 5 1 = q11EdgeS005G035082F04AtanH5 := by
  have hBridge1 : q11EdgeS005G035082F04AtanDown = N3.frac (15740944453) (274877906944) := by simp only [q11EdgeS005G035082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15740944453 : Int) * (15740944453 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (247777332272431469209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G035082F04AtanDown * q11EdgeS005G035082F04AtanDown) = N3.frac (247777332272431469209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082F04AtanDown ^ 2) = (q11EdgeS005G035082F04AtanDown * q11EdgeS005G035082F04AtanDown) := pow_two q11EdgeS005G035082F04AtanDown
  have hBridge8 : (q11EdgeS005G035082F04AtanDown ^ 2) = N3.frac (247777332272431469209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082F04AtanDown ^ 2)) = N3.frac (-247777332272431469209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (247777332272431469209) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082F04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G035082F04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G035082F04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G035082F04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-247777332272431469209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G035082F04AtanDown ^ 2)) * q11EdgeS005G035082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G035082F04AtanDown ^ 2)) * q11EdgeS005G035082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G035082F04AtanDown ^ 2)) * q11EdgeS005G035082F04AtanH6)) = q11EdgeS005G035082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G035082F04AtanDown ^ 2) 5 0 q11EdgeS005G035082F04AtanH6 q11EdgeS005G035082F04AtanH5 q11EdgeS005G035082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c34870d298401dae : q11EdgeS005G035082F04AtanH4 = N3.frac (828906504994605674387615) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G035082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082F04AtanH4_exact : hsum (-q11EdgeS005G035082F04AtanDown ^ 2) 4 2 = q11EdgeS005G035082F04AtanH4 := by
  have hBridge1 : q11EdgeS005G035082F04AtanDown = N3.frac (15740944453) (274877906944) := by simp only [q11EdgeS005G035082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15740944453 : Int) * (15740944453 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (247777332272431469209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G035082F04AtanDown * q11EdgeS005G035082F04AtanDown) = N3.frac (247777332272431469209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082F04AtanDown ^ 2) = (q11EdgeS005G035082F04AtanDown * q11EdgeS005G035082F04AtanDown) := pow_two q11EdgeS005G035082F04AtanDown
  have hBridge8 : (q11EdgeS005G035082F04AtanDown ^ 2) = N3.frac (247777332272431469209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082F04AtanDown ^ 2)) = N3.frac (-247777332272431469209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (247777332272431469209) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082F04AtanH4 = N3.frac (828906504994605674387615) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_c34870d298401dae
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G035082F04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G035082F04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-247777332272431469209 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-247777332272431469209 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G035082F04AtanDown ^ 2)) * q11EdgeS005G035082F04AtanH5) = N3.frac (-247777332272431469209) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-247777332272431469209 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (828906504994605674387615 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G035082F04AtanDown ^ 2)) * q11EdgeS005G035082F04AtanH5)) = N3.frac (828906504994605674387615) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (828906504994605674387615 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (828906504994605674387615 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G035082F04AtanDown ^ 2)) * q11EdgeS005G035082F04AtanH5)) = q11EdgeS005G035082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G035082F04AtanDown ^ 2) 4 1 q11EdgeS005G035082F04AtanH5 q11EdgeS005G035082F04AtanH4 q11EdgeS005G035082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b0d059e67228c62e : q11EdgeS005G035082F04AtanH3 = N3.frac (563752396613984314901390432008746630496943537359) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G035082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082F04AtanH3_exact : hsum (-q11EdgeS005G035082F04AtanDown ^ 2) 3 3 = q11EdgeS005G035082F04AtanH3 := by
  have hBridge1 : q11EdgeS005G035082F04AtanDown = N3.frac (15740944453) (274877906944) := by simp only [q11EdgeS005G035082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15740944453 : Int) * (15740944453 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (247777332272431469209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G035082F04AtanDown * q11EdgeS005G035082F04AtanDown) = N3.frac (247777332272431469209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082F04AtanDown ^ 2) = (q11EdgeS005G035082F04AtanDown * q11EdgeS005G035082F04AtanDown) := pow_two q11EdgeS005G035082F04AtanDown
  have hBridge8 : (q11EdgeS005G035082F04AtanDown ^ 2) = N3.frac (247777332272431469209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082F04AtanDown ^ 2)) = N3.frac (-247777332272431469209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (247777332272431469209) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082F04AtanH3 = N3.frac (563752396613984314901390432008746630496943537359) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_b0d059e67228c62e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G035082F04AtanH4 = N3.frac (828906504994605674387615) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_c34870d298401dae
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-247777332272431469209 : Int) * (828906504994605674387615 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-205384242510828285384401699036206215803446535 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G035082F04AtanDown ^ 2)) * q11EdgeS005G035082F04AtanH4) = N3.frac (-205384242510828285384401699036206215803446535) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-205384242510828285384401699036206215803446535 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (563752396613984314901390432008746630496943537359 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G035082F04AtanDown ^ 2)) * q11EdgeS005G035082F04AtanH4)) = N3.frac (563752396613984314901390432008746630496943537359) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (563752396613984314901390432008746630496943537359 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (563752396613984314901390432008746630496943537359 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G035082F04AtanDown ^ 2)) * q11EdgeS005G035082F04AtanH4)) = q11EdgeS005G035082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G035082F04AtanDown ^ 2) 3 2 q11EdgeS005G035082F04AtanH4 q11EdgeS005G035082F04AtanH3 q11EdgeS005G035082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ac99e8974e8e4575 : q11EdgeS005G035082F04AtanH2 = N3.frac (298233463320890280237689078344487056168700654509498038071203680694911853) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G035082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082F04AtanH2_exact : hsum (-q11EdgeS005G035082F04AtanDown ^ 2) 2 4 = q11EdgeS005G035082F04AtanH2 := by
  have hBridge1 : q11EdgeS005G035082F04AtanDown = N3.frac (15740944453) (274877906944) := by simp only [q11EdgeS005G035082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15740944453 : Int) * (15740944453 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (247777332272431469209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G035082F04AtanDown * q11EdgeS005G035082F04AtanDown) = N3.frac (247777332272431469209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082F04AtanDown ^ 2) = (q11EdgeS005G035082F04AtanDown * q11EdgeS005G035082F04AtanDown) := pow_two q11EdgeS005G035082F04AtanDown
  have hBridge8 : (q11EdgeS005G035082F04AtanDown ^ 2) = N3.frac (247777332272431469209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082F04AtanDown ^ 2)) = N3.frac (-247777332272431469209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (247777332272431469209) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082F04AtanH2 = N3.frac (298233463320890280237689078344487056168700654509498038071203680694911853) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_ac99e8974e8e4575
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G035082F04AtanH3 = N3.frac (563752396613984314901390432008746630496943537359) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_b0d059e67228c62e
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-247777332272431469209 : Int) * (563752396613984314901390432008746630496943537359 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-139685064895202761115756988077321748117600569526365919854629949679031 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G035082F04AtanDown ^ 2)) * q11EdgeS005G035082F04AtanH3) = N3.frac (-139685064895202761115756988077321748117600569526365919854629949679031) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-139685064895202761115756988077321748117600569526365919854629949679031 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298233463320890280237689078344487056168700654509498038071203680694911853 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G035082F04AtanDown ^ 2)) * q11EdgeS005G035082F04AtanH3)) = N3.frac (298233463320890280237689078344487056168700654509498038071203680694911853) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298233463320890280237689078344487056168700654509498038071203680694911853 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298233463320890280237689078344487056168700654509498038071203680694911853 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G035082F04AtanDown ^ 2)) * q11EdgeS005G035082F04AtanH3)) = q11EdgeS005G035082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G035082F04AtanDown ^ 2) 2 3 q11EdgeS005G035082F04AtanH3 q11EdgeS005G035082F04AtanH2 q11EdgeS005G035082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9cd5f5842e63a2d7 : q11EdgeS005G035082F04AtanH1 = N3.frac (37570529350725284640159050844860531063196799410727962293354815768280960219428142788065644874203) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G035082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082F04AtanH1_exact : hsum (-q11EdgeS005G035082F04AtanDown ^ 2) 1 5 = q11EdgeS005G035082F04AtanH1 := by
  have hBridge1 : q11EdgeS005G035082F04AtanDown = N3.frac (15740944453) (274877906944) := by simp only [q11EdgeS005G035082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15740944453 : Int) * (15740944453 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (247777332272431469209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G035082F04AtanDown * q11EdgeS005G035082F04AtanDown) = N3.frac (247777332272431469209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082F04AtanDown ^ 2) = (q11EdgeS005G035082F04AtanDown * q11EdgeS005G035082F04AtanDown) := pow_two q11EdgeS005G035082F04AtanDown
  have hBridge8 : (q11EdgeS005G035082F04AtanDown ^ 2) = N3.frac (247777332272431469209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082F04AtanDown ^ 2)) = N3.frac (-247777332272431469209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (247777332272431469209) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082F04AtanH1 = N3.frac (37570529350725284640159050844860531063196799410727962293354815768280960219428142788065644874203) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_9cd5f5842e63a2d7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G035082F04AtanH2 = N3.frac (298233463320890280237689078344487056168700654509498038071203680694911853) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_ac99e8974e8e4575
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-247777332272431469209 : Int) * (298233463320890280237689078344487056168700654509498038071203680694911853 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-73895491936018234081825476944777353034336504218539618401059735788006200198319542203538634277 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G035082F04AtanDown ^ 2)) * q11EdgeS005G035082F04AtanH2) = N3.frac (-73895491936018234081825476944777353034336504218539618401059735788006200198319542203538634277) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-73895491936018234081825476944777353034336504218539618401059735788006200198319542203538634277 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37570529350725284640159050844860531063196799410727962293354815768280960219428142788065644874203 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G035082F04AtanDown ^ 2)) * q11EdgeS005G035082F04AtanH2)) = N3.frac (37570529350725284640159050844860531063196799410727962293354815768280960219428142788065644874203) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37570529350725284640159050844860531063196799410727962293354815768280960219428142788065644874203 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37570529350725284640159050844860531063196799410727962293354815768280960219428142788065644874203 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G035082F04AtanDown ^ 2)) * q11EdgeS005G035082F04AtanH2)) = q11EdgeS005G035082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G035082F04AtanDown ^ 2) 1 4 q11EdgeS005G035082F04AtanH2 q11EdgeS005G035082F04AtanH1 q11EdgeS005G035082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4d2a793e3a49dc68 : q11EdgeS005G035082F04AtanH0 = N3.frac (8523687841372093606606122485869096225258534722207001260460937148572750529073008331155779996930170087351572210877904413) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G035082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082F04AtanH0_exact : hsum (-q11EdgeS005G035082F04AtanDown ^ 2) 0 6 = q11EdgeS005G035082F04AtanH0 := by
  have hBridge1 : q11EdgeS005G035082F04AtanDown = N3.frac (15740944453) (274877906944) := by simp only [q11EdgeS005G035082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15740944453 : Int) * (15740944453 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (247777332272431469209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G035082F04AtanDown * q11EdgeS005G035082F04AtanDown) = N3.frac (247777332272431469209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082F04AtanDown ^ 2) = (q11EdgeS005G035082F04AtanDown * q11EdgeS005G035082F04AtanDown) := pow_two q11EdgeS005G035082F04AtanDown
  have hBridge8 : (q11EdgeS005G035082F04AtanDown ^ 2) = N3.frac (247777332272431469209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082F04AtanDown ^ 2)) = N3.frac (-247777332272431469209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (247777332272431469209) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082F04AtanH0 = N3.frac (8523687841372093606606122485869096225258534722207001260460937148572750529073008331155779996930170087351572210877904413) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_4d2a793e3a49dc68
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G035082F04AtanH1 = N3.frac (37570529350725284640159050844860531063196799410727962293354815768280960219428142788065644874203) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_9cd5f5842e63a2d7
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-247777332272431469209 : Int) * (37570529350725284640159050844860531063196799410727962293354815768280960219428142788065644874203 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-9309125534585797803057135818255139404046313553172033566615141784213592066856341878622038893344456110613163272915427 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G035082F04AtanDown ^ 2)) * q11EdgeS005G035082F04AtanH1) = N3.frac (-9309125534585797803057135818255139404046313553172033566615141784213592066856341878622038893344456110613163272915427) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-9309125534585797803057135818255139404046313553172033566615141784213592066856341878622038893344456110613163272915427 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8523687841372093606606122485869096225258534722207001260460937148572750529073008331155779996930170087351572210877904413 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G035082F04AtanDown ^ 2)) * q11EdgeS005G035082F04AtanH1)) = N3.frac (8523687841372093606606122485869096225258534722207001260460937148572750529073008331155779996930170087351572210877904413) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8523687841372093606606122485869096225258534722207001260460937148572750529073008331155779996930170087351572210877904413 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8523687841372093606606122485869096225258534722207001260460937148572750529073008331155779996930170087351572210877904413 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G035082F04AtanDown ^ 2)) * q11EdgeS005G035082F04AtanH1)) = q11EdgeS005G035082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G035082F04AtanDown ^ 2) 0 5 q11EdgeS005G035082F04AtanH1 q11EdgeS005G035082F04AtanH0 q11EdgeS005G035082F04AtanH1_exact hBridge33
theorem q11EdgeS005G035082F04AtanP0_exact : (q11EdgeS005G035082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G035082F04AtanP0 := by
  have hBridge1 : q11EdgeS005G035082F04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G035082F04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G035082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d9347b4d3fb91c65 : q11EdgeS005G035082F04AtanP1 = N3.frac (247777332272431469209) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G035082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082F04AtanP1_exact : (q11EdgeS005G035082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G035082F04AtanP1 := by
  have hBridge1 : q11EdgeS005G035082F04AtanP1 = N3.frac (247777332272431469209) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_d9347b4d3fb91c65
  have hBridge2 : q11EdgeS005G035082F04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G035082F04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082F04AtanDown = N3.frac (15740944453) (274877906944) := by simp only [q11EdgeS005G035082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15740944453 : Int) * (15740944453 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (247777332272431469209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G035082F04AtanDown * q11EdgeS005G035082F04AtanDown) = N3.frac (247777332272431469209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082F04AtanDown ^ 2) = (q11EdgeS005G035082F04AtanDown * q11EdgeS005G035082F04AtanDown) := pow_two q11EdgeS005G035082F04AtanDown
  have hBridge10 : (q11EdgeS005G035082F04AtanDown ^ 2) = N3.frac (247777332272431469209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (247777332272431469209 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (247777332272431469209 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G035082F04AtanP0 * (q11EdgeS005G035082F04AtanDown ^ 2)) = N3.frac (247777332272431469209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (247777332272431469209 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (247777332272431469209 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082F04AtanP0 * (q11EdgeS005G035082F04AtanDown ^ 2)) = q11EdgeS005G035082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082F04AtanDown ^ 2) 0 q11EdgeS005G035082F04AtanP0 q11EdgeS005G035082F04AtanP1 q11EdgeS005G035082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_72303ddf38ad099c : q11EdgeS005G035082F04AtanP2 = N3.frac (61393606388042909261111246191374315085681) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G035082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082F04AtanP2_exact : (q11EdgeS005G035082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G035082F04AtanP2 := by
  have hBridge1 : q11EdgeS005G035082F04AtanP2 = N3.frac (61393606388042909261111246191374315085681) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_72303ddf38ad099c
  have hBridge2 : q11EdgeS005G035082F04AtanP1 = N3.frac (247777332272431469209) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_d9347b4d3fb91c65
  have hBridge3 : q11EdgeS005G035082F04AtanDown = N3.frac (15740944453) (274877906944) := by simp only [q11EdgeS005G035082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15740944453 : Int) * (15740944453 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (247777332272431469209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G035082F04AtanDown * q11EdgeS005G035082F04AtanDown) = N3.frac (247777332272431469209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082F04AtanDown ^ 2) = (q11EdgeS005G035082F04AtanDown * q11EdgeS005G035082F04AtanDown) := pow_two q11EdgeS005G035082F04AtanDown
  have hBridge10 : (q11EdgeS005G035082F04AtanDown ^ 2) = N3.frac (247777332272431469209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (247777332272431469209 : Int) * (247777332272431469209 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (61393606388042909261111246191374315085681 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G035082F04AtanP1 * (q11EdgeS005G035082F04AtanDown ^ 2)) = N3.frac (61393606388042909261111246191374315085681) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (61393606388042909261111246191374315085681 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (61393606388042909261111246191374315085681 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082F04AtanP1 * (q11EdgeS005G035082F04AtanDown ^ 2)) = q11EdgeS005G035082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082F04AtanDown ^ 2) 1 q11EdgeS005G035082F04AtanP1 q11EdgeS005G035082F04AtanP2 q11EdgeS005G035082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1a17d1efdd47003c : q11EdgeS005G035082F04AtanP3 = N3.frac (15211944009412979146569813476633098613166399824750167548296329) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G035082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082F04AtanP3_exact : (q11EdgeS005G035082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G035082F04AtanP3 := by
  have hBridge1 : q11EdgeS005G035082F04AtanP3 = N3.frac (15211944009412979146569813476633098613166399824750167548296329) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_1a17d1efdd47003c
  have hBridge2 : q11EdgeS005G035082F04AtanP2 = N3.frac (61393606388042909261111246191374315085681) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_72303ddf38ad099c
  have hBridge3 : q11EdgeS005G035082F04AtanDown = N3.frac (15740944453) (274877906944) := by simp only [q11EdgeS005G035082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15740944453 : Int) * (15740944453 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (247777332272431469209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G035082F04AtanDown * q11EdgeS005G035082F04AtanDown) = N3.frac (247777332272431469209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082F04AtanDown ^ 2) = (q11EdgeS005G035082F04AtanDown * q11EdgeS005G035082F04AtanDown) := pow_two q11EdgeS005G035082F04AtanDown
  have hBridge10 : (q11EdgeS005G035082F04AtanDown ^ 2) = N3.frac (247777332272431469209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (61393606388042909261111246191374315085681 : Int) * (247777332272431469209 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (15211944009412979146569813476633098613166399824750167548296329 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G035082F04AtanP2 * (q11EdgeS005G035082F04AtanDown ^ 2)) = N3.frac (15211944009412979146569813476633098613166399824750167548296329) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15211944009412979146569813476633098613166399824750167548296329 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (15211944009412979146569813476633098613166399824750167548296329 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082F04AtanP2 * (q11EdgeS005G035082F04AtanDown ^ 2)) = q11EdgeS005G035082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082F04AtanDown ^ 2) 2 q11EdgeS005G035082F04AtanP2 q11EdgeS005G035082F04AtanP3 q11EdgeS005G035082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_34f4a48cfa88305e : q11EdgeS005G035082F04AtanP4 = N3.frac (3769174905329943115118129369511486755391513866444966737519653811565510374371233761) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G035082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082F04AtanP4_exact : (q11EdgeS005G035082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G035082F04AtanP4 := by
  have hBridge1 : q11EdgeS005G035082F04AtanP4 = N3.frac (3769174905329943115118129369511486755391513866444966737519653811565510374371233761) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_34f4a48cfa88305e
  have hBridge2 : q11EdgeS005G035082F04AtanP3 = N3.frac (15211944009412979146569813476633098613166399824750167548296329) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_1a17d1efdd47003c
  have hBridge3 : q11EdgeS005G035082F04AtanDown = N3.frac (15740944453) (274877906944) := by simp only [q11EdgeS005G035082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15740944453 : Int) * (15740944453 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (247777332272431469209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G035082F04AtanDown * q11EdgeS005G035082F04AtanDown) = N3.frac (247777332272431469209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082F04AtanDown ^ 2) = (q11EdgeS005G035082F04AtanDown * q11EdgeS005G035082F04AtanDown) := pow_two q11EdgeS005G035082F04AtanDown
  have hBridge10 : (q11EdgeS005G035082F04AtanDown ^ 2) = N3.frac (247777332272431469209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15211944009412979146569813476633098613166399824750167548296329 : Int) * (247777332272431469209 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (3769174905329943115118129369511486755391513866444966737519653811565510374371233761 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G035082F04AtanP3 * (q11EdgeS005G035082F04AtanDown ^ 2)) = N3.frac (3769174905329943115118129369511486755391513866444966737519653811565510374371233761) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3769174905329943115118129369511486755391513866444966737519653811565510374371233761 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (3769174905329943115118129369511486755391513866444966737519653811565510374371233761 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082F04AtanP3 * (q11EdgeS005G035082F04AtanDown ^ 2)) = q11EdgeS005G035082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082F04AtanDown ^ 2) 3 q11EdgeS005G035082F04AtanP3 q11EdgeS005G035082F04AtanP4 q11EdgeS005G035082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_dc8c2ab72f83b23e : q11EdgeS005G035082F04AtanP5 = N3.frac (933916102910847741940468847760424535331993108641992707697662613038947656177874306490792485095212765049) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G035082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082F04AtanP5_exact : (q11EdgeS005G035082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G035082F04AtanP5 := by
  have hBridge1 : q11EdgeS005G035082F04AtanP5 = N3.frac (933916102910847741940468847760424535331993108641992707697662613038947656177874306490792485095212765049) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_dc8c2ab72f83b23e
  have hBridge2 : q11EdgeS005G035082F04AtanP4 = N3.frac (3769174905329943115118129369511486755391513866444966737519653811565510374371233761) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_34f4a48cfa88305e
  have hBridge3 : q11EdgeS005G035082F04AtanDown = N3.frac (15740944453) (274877906944) := by simp only [q11EdgeS005G035082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15740944453 : Int) * (15740944453 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (247777332272431469209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G035082F04AtanDown * q11EdgeS005G035082F04AtanDown) = N3.frac (247777332272431469209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082F04AtanDown ^ 2) = (q11EdgeS005G035082F04AtanDown * q11EdgeS005G035082F04AtanDown) := pow_two q11EdgeS005G035082F04AtanDown
  have hBridge10 : (q11EdgeS005G035082F04AtanDown ^ 2) = N3.frac (247777332272431469209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3769174905329943115118129369511486755391513866444966737519653811565510374371233761 : Int) * (247777332272431469209 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (933916102910847741940468847760424535331993108641992707697662613038947656177874306490792485095212765049 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G035082F04AtanP4 * (q11EdgeS005G035082F04AtanDown ^ 2)) = N3.frac (933916102910847741940468847760424535331993108641992707697662613038947656177874306490792485095212765049) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (933916102910847741940468847760424535331993108641992707697662613038947656177874306490792485095212765049 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (933916102910847741940468847760424535331993108641992707697662613038947656177874306490792485095212765049 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082F04AtanP4 * (q11EdgeS005G035082F04AtanDown ^ 2)) = q11EdgeS005G035082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082F04AtanDown ^ 2) 4 q11EdgeS005G035082F04AtanP4 q11EdgeS005G035082F04AtanP5 q11EdgeS005G035082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_4dcf3cc1c272fb59 : q11EdgeS005G035082F04AtanP6 = N3.frac (231403240545515423390179765807734183361568792107765109446383933046477171780797563405424127278360146641409117102750394876241) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS005G035082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082F04AtanP6_exact : (q11EdgeS005G035082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G035082F04AtanP6 := by
  have hBridge1 : q11EdgeS005G035082F04AtanP6 = N3.frac (231403240545515423390179765807734183361568792107765109446383933046477171780797563405424127278360146641409117102750394876241) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_4dcf3cc1c272fb59
  have hBridge2 : q11EdgeS005G035082F04AtanP5 = N3.frac (933916102910847741940468847760424535331993108641992707697662613038947656177874306490792485095212765049) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_dc8c2ab72f83b23e
  have hBridge3 : q11EdgeS005G035082F04AtanDown = N3.frac (15740944453) (274877906944) := by simp only [q11EdgeS005G035082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15740944453 : Int) * (15740944453 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (247777332272431469209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G035082F04AtanDown * q11EdgeS005G035082F04AtanDown) = N3.frac (247777332272431469209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082F04AtanDown ^ 2) = (q11EdgeS005G035082F04AtanDown * q11EdgeS005G035082F04AtanDown) := pow_two q11EdgeS005G035082F04AtanDown
  have hBridge10 : (q11EdgeS005G035082F04AtanDown ^ 2) = N3.frac (247777332272431469209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (933916102910847741940468847760424535331993108641992707697662613038947656177874306490792485095212765049 : Int) * (247777332272431469209 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (231403240545515423390179765807734183361568792107765109446383933046477171780797563405424127278360146641409117102750394876241 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G035082F04AtanP5 * (q11EdgeS005G035082F04AtanDown ^ 2)) = N3.frac (231403240545515423390179765807734183361568792107765109446383933046477171780797563405424127278360146641409117102750394876241) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (231403240545515423390179765807734183361568792107765109446383933046477171780797563405424127278360146641409117102750394876241 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (231403240545515423390179765807734183361568792107765109446383933046477171780797563405424127278360146641409117102750394876241 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082F04AtanP5 * (q11EdgeS005G035082F04AtanDown ^ 2)) = q11EdgeS005G035082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082F04AtanDown ^ 2) 5 q11EdgeS005G035082F04AtanP5 q11EdgeS005G035082F04AtanP6 q11EdgeS005G035082F04AtanP5_exact hBridge19
def q11EdgeS005G035082F04AtanSeries : QI := ⟨((10137666339854855302428007699277025238531694218611566706773089650554364330282749741310240330208150360300220941816754484460747273859014542703144687061839 : Rat) / (3465 * 2 ^ 494)), ((10137666340016040999663455391102857596046223496469886716498664575985708206489651967391407634848783071207280174350672325459312415155414925662379792970929 : Rat) / (3465 * 2 ^ 494))⟩
def q11EdgeS005G035082F04AtanShifted : QI := ⟨((10137666339854855302428007699277025238531694218611566706773089650554364330282749741310240330208150360300220941816754484460747273859014542703144687061839 : Rat) / (3465 * 2 ^ 494)), ((10137666340016040999663455391102857596046223496469886716498664575985708206489651967391407634848783071207280174350672325459312415155414925662379792970929 : Rat) / (3465 * 2 ^ 494))⟩
def q11EdgeS005G035082F04AtanPositive : QI := ⟨((5116352470785645869787144922138553560912239326657155840001448629899805837274689538873535127016321649909530950393098399485994857668601910332531601924949804485643120851 : Rat) / (66089630126953125 * 2 ^ 494)), ((5116352470788720242996555871058402339392205366696358600439947519904947961437315735443174638577629402090048994993500823626730507983135502419450473252540515731969363757 : Rat) / (66089630126953125 * 2 ^ 494))⟩
def q11EdgeS005G035082F04AtanValue : QI := ⟨((832106869543 : Rat) / 549755813888), ((104013358693 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_bbf5aa6fee09060b : q11EdgeS005G035082F04AtanSeries.lo = N3.frac (10137666339854855302428007699277025238531694218611566706773089650554364330282749741310240330208150360300220941816754484460747273859014542703144687061839) (((3465 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G035082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bb0813e12f102efe : q11EdgeS005G035082F04AtanSeries.hi = N3.frac (10137666340016040999663455391102857596046223496469886716498664575985708206489651967391407634848783071207280174350672325459312415155414925662379792970929) (((3465 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G035082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082F04AtanSeries_exact : atser q11EdgeS005G035082F04AtanRatio = q11EdgeS005G035082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G035082F04AtanRatio q11EdgeS005G035082F04AtanDown q11EdgeS005G035082F04AtanUp q11EdgeS005G035082F04AtanH0 q11EdgeS005G035082F04AtanP6 q11EdgeS005G035082F04AtanSeries
    q11EdgeS005G035082F04AtanDown_exact q11EdgeS005G035082F04AtanUp_exact q11EdgeS005G035082F04AtanH0_exact q11EdgeS005G035082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082F04AtanDown = N3.frac (15740944453) (274877906944) := by simp only [q11EdgeS005G035082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G035082F04AtanUp = N3.frac (62963777813) (1099511627776) := by simp only [q11EdgeS005G035082F04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G035082F04AtanH0 = N3.frac (8523687841372093606606122485869096225258534722207001260460937148572750529073008331155779996930170087351572210877904413) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_4d2a793e3a49dc68
  have hBridge7 : q11EdgeS005G035082F04AtanP6 = N3.frac (231403240545515423390179765807734183361568792107765109446383933046477171780797563405424127278360146641409117102750394876241) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_4dcf3cc1c272fb59
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 274877906944 ≤ (15740944453 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G035082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (15740944453 : Int) * (8523687841372093606606122485869096225258534722207001260460937148572750529073008331155779996930170087351572210877904413 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (134170896845749600765903407899779721111106570626432192408616596832007874307564585722329362221566317864843256053647495730076571089 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G035082F04AtanDown * q11EdgeS005G035082F04AtanH0) = N3.frac (134170896845749600765903407899779721111106570626432192408616596832007874307564585722329362221566317864843256053647495730076571089) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (15740944453 : Int) * (231403240545515423390179765807734183361568792107765109446383933046477171780797563405424127278360146641409117102750394876241 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (3642505555671155697839596639264092458083771171506635377766995071796268228334073537602526706394669137211355421962166259270725390441173 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G035082F04AtanDown * q11EdgeS005G035082F04AtanP6) = N3.frac (3642505555671155697839596639264092458083771171506635377766995071796268228334073537602526706394669137211355421962166259270725390441173) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (3642505555671155697839596639264092458083771171506635377766995071796268228334073537602526706394669137211355421962166259270725390441173 : Int) * 1 * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (280192735051627361372276664558776342929520859346664259828230390138174479102621041354040515876513010554719647843243558405440414649321 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G035082F04AtanDown * q11EdgeS005G035082F04AtanP6) / (13 : Rat)) = N3.frac (280192735051627361372276664558776342929520859346664259828230390138174479102621041354040515876513010554719647843243558405440414649321) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : ((134170896845749600765903407899779721111106570626432192408616596832007874307564585722329362221566317864843256053647495730076571089 : Int) * ((1 * 2 ^ 494 : Nat) : Int) - (280192735051627361372276664558776342929520859346664259828230390138174479102621041354040515876513010554719647843243558405440414649321 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((3465 * 2 ^ 494 : Nat) : Int) : Int) = (10137666339854855302428007699277025238531694218611566706773089650554364330282749741310240330208150360300220941816754484460747273859014542703144687061839 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((1 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G035082F04AtanDown * q11EdgeS005G035082F04AtanH0) - ((q11EdgeS005G035082F04AtanDown * q11EdgeS005G035082F04AtanP6) / (13 : Rat))) = N3.frac (10137666339854855302428007699277025238531694218611566706773089650554364330282749741310240330208150360300220941816754484460747273859014542703144687061839) (((3465 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt37 : ((134170896845749600765903407899779721111106570626432192408616596832007874307564585722329362221566317864843256053647495730076571089 : Int) * ((1 * 2 ^ 494 : Nat) : Int) + (280192735051627361372276664558776342929520859346664259828230390138174479102621041354040515876513010554719647843243558405440414649321 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((3465 * 2 ^ 494 : Nat) : Int) : Int) = (10137666339854857244163661607054639548408979610931623208352644922937684939919353398859380511371966943800995966051917628667906827536874292405218206856369 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((1 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G035082F04AtanDown * q11EdgeS005G035082F04AtanH0) + ((q11EdgeS005G035082F04AtanDown * q11EdgeS005G035082F04AtanP6) / (13 : Rat))) = N3.frac (10137666339854857244163661607054639548408979610931623208352644922937684939919353398859380511371966943800995966051917628667906827536874292405218206856369) (((3465 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((62963777813 : Int) * 274877906944 - (15740944453 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge43 : (q11EdgeS005G035082F04AtanUp - q11EdgeS005G035082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt47 : ((10137666339854857244163661607054639548408979610931623208352644922937684939919353398859380511371966943800995966051917628667906827536874292405218206856369 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 494 : Nat) : Int)) * (((3465 * 2 ^ 494 : Nat) : Int) : Int) = (10137666340016040999663455391102857596046223496469886716498664575985708206489651967391407634848783071207280174350672325459312415155414925662379792970929 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G035082F04AtanDown * q11EdgeS005G035082F04AtanH0) + ((q11EdgeS005G035082F04AtanDown * q11EdgeS005G035082F04AtanP6) / (13 : Rat))) + (q11EdgeS005G035082F04AtanUp - q11EdgeS005G035082F04AtanDown)) = N3.frac (10137666340016040999663455391102857596046223496469886716498664575985708206489651967391407634848783071207280174350672325459312415155414925662379792970929) (((3465 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G035082F04AtanSeries.lo = N3.frac (10137666339854855302428007699277025238531694218611566706773089650554364330282749741310240330208150360300220941816754484460747273859014542703144687061839) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bbf5aa6fee09060b
  have hBridge52 : q11EdgeS005G035082F04AtanSeries.hi = N3.frac (10137666340016040999663455391102857596046223496469886716498664575985708206489651967391407634848783071207280174350672325459312415155414925662379792970929) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bb0813e12f102efe
  have hInt53 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt54 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (10137666339854855302428007699277025238531694218611566706773089650554364330282749741310240330208150360300220941816754484460747273859014542703144687061839 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) = (10137666339854855302428007699277025238531694218611566706773089650554364330282749741310240330208150360300220941816754484460747273859014542703144687061839 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G035082F04AtanDown * q11EdgeS005G035082F04AtanH0) - ((q11EdgeS005G035082F04AtanDown * q11EdgeS005G035082F04AtanP6) / (13 : Rat))) = q11EdgeS005G035082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt58 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (10137666340016040999663455391102857596046223496469886716498664575985708206489651967391407634848783071207280174350672325459312415155414925662379792970929 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) = (10137666340016040999663455391102857596046223496469886716498664575985708206489651967391407634848783071207280174350672325459312415155414925662379792970929 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G035082F04AtanDown * q11EdgeS005G035082F04AtanH0) + ((q11EdgeS005G035082F04AtanDown * q11EdgeS005G035082F04AtanP6) / (13 : Rat))) + (q11EdgeS005G035082F04AtanUp - q11EdgeS005G035082F04AtanDown)) = q11EdgeS005G035082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ff0fbb8ad7997a19 : q11EdgeS005G035082F04AtanShifted.lo = N3.frac (10137666339854855302428007699277025238531694218611566706773089650554364330282749741310240330208150360300220941816754484460747273859014542703144687061839) (((3465 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G035082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c763e0b85dc2c329 : q11EdgeS005G035082F04AtanShifted.hi = N3.frac (10137666340016040999663455391102857596046223496469886716498664575985708206489651967391407634848783071207280174350672325459312415155414925662379792970929) (((3465 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G035082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082F04AtanShifted_exact : atanS q11EdgeS005G035082F04AtanReduced = q11EdgeS005G035082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G035082F04AtanReduced q11EdgeS005G035082F04AtanRatio q11EdgeS005G035082F04AtanIndex q11EdgeS005G035082F04AtanSeries q11EdgeS005G035082F04AtanShifted
    q11EdgeS005G035082F04AtanIndex_exact q11EdgeS005G035082F04AtanRatio_exact q11EdgeS005G035082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082F04AtanSeries.lo = N3.frac (10137666339854855302428007699277025238531694218611566706773089650554364330282749741310240330208150360300220941816754484460747273859014542703144687061839) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bbf5aa6fee09060b
  have hBridge5 : q11EdgeS005G035082F04AtanSeries.hi = N3.frac (10137666340016040999663455391102857596046223496469886716498664575985708206489651967391407634848783071207280174350672325459312415155414925662379792970929) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bb0813e12f102efe
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt8 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt9 : ((0 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) + (10137666339854855302428007699277025238531694218611566706773089650554364330282749741310240330208150360300220941816754484460747273859014542703144687061839 : Int) * 1) * (((3465 * 2 ^ 494 : Nat) : Int) : Int) = (10137666339854855302428007699277025238531694218611566706773089650554364330282749741310240330208150360300220941816754484460747273859014542703144687061839 : Int) * 1 * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS005G035082F04AtanSeries.lo) = N3.frac (10137666339854855302428007699277025238531694218611566706773089650554364330282749741310240330208150360300220941816754484460747273859014542703144687061839) (((3465 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt13 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : ((0 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) + (10137666340016040999663455391102857596046223496469886716498664575985708206489651967391407634848783071207280174350672325459312415155414925662379792970929 : Int) * 1) * (((3465 * 2 ^ 494 : Nat) : Int) : Int) = (10137666340016040999663455391102857596046223496469886716498664575985708206489651967391407634848783071207280174350672325459312415155414925662379792970929 : Int) * 1 * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS005G035082F04AtanSeries.hi) = N3.frac (10137666340016040999663455391102857596046223496469886716498664575985708206489651967391407634848783071207280174350672325459312415155414925662379792970929) (((3465 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS005G035082F04AtanShifted.lo = N3.frac (10137666339854855302428007699277025238531694218611566706773089650554364330282749741310240330208150360300220941816754484460747273859014542703144687061839) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ff0fbb8ad7997a19
  have hBridge17 : q11EdgeS005G035082F04AtanShifted.hi = N3.frac (10137666340016040999663455391102857596046223496469886716498664575985708206489651967391407634848783071207280174350672325459312415155414925662379792970929) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c763e0b85dc2c329
  have hInt18 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt19 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : (10137666339854855302428007699277025238531694218611566706773089650554364330282749741310240330208150360300220941816754484460747273859014542703144687061839 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) = (10137666339854855302428007699277025238531694218611566706773089650554364330282749741310240330208150360300220941816754484460747273859014542703144687061839 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS005G035082F04AtanSeries.lo) = q11EdgeS005G035082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (10137666340016040999663455391102857596046223496469886716498664575985708206489651967391407634848783071207280174350672325459312415155414925662379792970929 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) = (10137666340016040999663455391102857596046223496469886716498664575985708206489651967391407634848783071207280174350672325459312415155414925662379792970929 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS005G035082F04AtanSeries.hi) = q11EdgeS005G035082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS005G035082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_6599c0f356918717 : q11EdgeS005G035082F04AtanPositive.lo = N3.frac (5116352470785645869787144922138553560912239326657155840001448629899805837274689538873535127016321649909530950393098399485994857668601910332531601924949804485643120851) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G035082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3c4f38563758ee39 : q11EdgeS005G035082F04AtanPositive.hi = N3.frac (5116352470788720242996555871058402339392205366696358600439947519904947961437315735443174638577629402090048994993500823626730507983135502419450473252540515731969363757) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G035082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082F04AtanPositive_exact : atanP q11EdgeS005G035082F04AtanMagnitude = q11EdgeS005G035082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G035082F04AtanMagnitude q11EdgeS005G035082F04AtanReduced q11EdgeS005G035082F04AtanShifted q11EdgeS005G035082F04AtanPositive
    q11EdgeS005G035082F04AtanReduced_exact q11EdgeS005G035082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082F04AtanMagnitude = N3.frac (11617146092343991477) (665258453750000000) := by simp only [q11EdgeS005G035082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (665258453750000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 665258453750000000 < (11617146092343991477 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G035082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := by decide +kernel
  have hBridge14 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt9 hInt12 hInt10 hInt11 hInt13)
  have hInt15 : 0 < (1 : Int) := by decide +kernel
  have hInt16 : 0 < (2 : Int) := by decide +kernel
  have hInt17 : (0 : Int) * 2 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge18 : (0 : Rat) ≤ ((1 : Rat) / (2 : Rat)) := by simpa only [hBridge1, hBridge14] using N3.le hInt15 hInt16 hInt17
  have hInt19 : (10 : Nat) ^ 20 = 100000000000000000000 := by decide +kernel
  have hBridge20 : (10 : Rat) ^ 20 = 100000000000000000000 := by exact_mod_cast hInt19
  have hBridge21 : PI.lo = N3.frac (314159265358979323846) (100000000000000000000) := by simp only [PI, hBridge20, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : PI.hi = N3.frac (314159265358979323847) (100000000000000000000) := by simp only [PI, hBridge20, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge23 : q11EdgeS005G035082F04AtanShifted.lo = N3.frac (10137666339854855302428007699277025238531694218611566706773089650554364330282749741310240330208150360300220941816754484460747273859014542703144687061839) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ff0fbb8ad7997a19
  have hBridge24 : q11EdgeS005G035082F04AtanShifted.hi = N3.frac (10137666340016040999663455391102857596046223496469886716498664575985708206489651967391407634848783071207280174350672325459312415155414925662379792970929) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c763e0b85dc2c329
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt33 : ((157079632679489661923 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) - (10137666340016040999663455391102857596046223496469886716498664575985708206489651967391407634848783071207280174350672325459312415155414925662379792970929 : Int) * 100000000000000000000) * (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) = (5116352470785645869787144922138553560912239326657155840001448629899805837274689538873535127016321649909530950393098399485994857668601910332531601924949804485643120851 : Int) * 100000000000000000000 * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G035082F04AtanShifted.hi) = N3.frac (5116352470785645869787144922138553560912239326657155840001448629899805837274689538873535127016321649909530950393098399485994857668601910332531601924949804485643120851) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt42 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt43 : ((314159265358979323847 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) - (10137666339854855302428007699277025238531694218611566706773089650554364330282749741310240330208150360300220941816754484460747273859014542703144687061839 : Int) * 200000000000000000000) * (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) = (5116352470788720242996555871058402339392205366696358600439947519904947961437315735443174638577629402090048994993500823626730507983135502419450473252540515731969363757 : Int) * 200000000000000000000 * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G035082F04AtanShifted.lo) = N3.frac (5116352470788720242996555871058402339392205366696358600439947519904947961437315735443174638577629402090048994993500823626730507983135502419450473252540515731969363757) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G035082F04AtanPositive.lo = N3.frac (5116352470785645869787144922138553560912239326657155840001448629899805837274689538873535127016321649909530950393098399485994857668601910332531601924949804485643120851) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6599c0f356918717
  have hBridge46 : q11EdgeS005G035082F04AtanPositive.hi = N3.frac (5116352470788720242996555871058402339392205366696358600439947519904947961437315735443174638577629402090048994993500823626730507983135502419450473252540515731969363757) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3c4f38563758ee39
  have hInt47 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt48 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt49 : (5116352470785645869787144922138553560912239326657155840001448629899805837274689538873535127016321649909530950393098399485994857668601910332531601924949804485643120851 : Int) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) = (5116352470785645869787144922138553560912239326657155840001448629899805837274689538873535127016321649909530950393098399485994857668601910332531601924949804485643120851 : Int) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G035082F04AtanShifted.hi) = q11EdgeS005G035082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt52 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt53 : (5116352470788720242996555871058402339392205366696358600439947519904947961437315735443174638577629402090048994993500823626730507983135502419450473252540515731969363757 : Int) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) = (5116352470788720242996555871058402339392205366696358600439947519904947961437315735443174638577629402090048994993500823626730507983135502419450473252540515731969363757 : Int) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G035082F04AtanShifted.lo) = q11EdgeS005G035082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G035082F04AtanValue_exact : atanI q11EdgeS005G035082F04AtanArgument = q11EdgeS005G035082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G035082F04AtanArgument q11EdgeS005G035082F04AtanMagnitude q11EdgeS005G035082F04AtanPositive q11EdgeS005G035082F04AtanValue
    q11EdgeS005G035082F04AtanMagnitude_exact q11EdgeS005G035082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082F04AtanArgument = N3.frac (11617146092343991477) (665258453750000000) := by simp only [q11EdgeS005G035082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (665258453750000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 665258453750000000 ≤ (11617146092343991477 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G035082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G035082F04AtanPositive.lo = N3.frac (5116352470785645869787144922138553560912239326657155840001448629899805837274689538873535127016321649909530950393098399485994857668601910332531601924949804485643120851) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6599c0f356918717
  have hBridge10 : q11EdgeS005G035082F04AtanPositive.hi = N3.frac (5116352470788720242996555871058402339392205366696358600439947519904947961437315735443174638577629402090048994993500823626730507983135502419450473252540515731969363757) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3c4f38563758ee39
  have hInt11 : 0 < ((66089630126953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt12 : (1664213739086 : Int) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) ≤ (5116352470785645869787144922138553560912239326657155840001448629899805837274689538873535127016321649909530950393098399485994857668601910332531601924949804485643120851 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1909249803718175909756952768017304790398782924164174912383138361066716474567423782960982598583402097339319593558787483762050915504362730252367233902414229099696357376 rfl
  have hInt13 : (5116352470785645869787144922138553560912239326657155840001448629899805837274689538873535127016321649909530950393098399485994857668601910332531601924949804485643120851 : Int) * 1099511627776 < ((1664213739086 : Int)+1) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1471018548420859428285932982368108100044621002190239161906542534277631361373353677575536353640035302682180505296110625091926345660866616180850097297585770900303642623 rfl
  have hBridge14 : (rdn q11EdgeS005G035082F04AtanPositive.lo) = N3.frac (1664213739086) 1099511627776 := root129_rdn_cert (1664213739086 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((66089630126953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt16 : ((1664213739088 : Int)-1) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) < (5116352470788720242996555871058402339392205366696358600439947519904947961437315735443174638577629402090048994993500823626730507983135502419450473252540515731969363757 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1909290543449498340693786399904591588659996980856250925616451413997798971930733020723521465648973310846856326340502362354829880059694473671106965448171266622128914431 rfl
  have hInt17 : (5116352470788720242996555871058402339392205366696358600439947519904947961437315735443174638577629402090048994993500823626730507983135502419450473252540515731969363757 : Int) * 1099511627776 ≤ (1664213739088 : Int) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1470977808689536997349099350480821301783406945498163148673229481346548864010044439812997486574464089174643772514395746499147381105534872762110365751828733377871085568 rfl
  have hBridge18 : (rup q11EdgeS005G035082F04AtanPositive.hi) = N3.frac (1664213739088) 1099511627776 := root129_rup_cert (1664213739088 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G035082F04AtanValue.lo = N3.frac (832106869543) (549755813888) := by simp only [q11EdgeS005G035082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G035082F04AtanValue.hi = N3.frac (104013358693) (68719476736) := by simp only [q11EdgeS005G035082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1664213739086 : Int) * 549755813888 = (832106869543 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G035082F04AtanPositive.lo) = q11EdgeS005G035082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1664213739088 : Int) * 68719476736 = (104013358693 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G035082F04AtanPositive.hi) = q11EdgeS005G035082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G035082F04 : EV := ⟨⟨((2724184821225 : Rat) / 1099511627776), ((2724184821231 : Rat) / 1099511627776)⟩, ⟨((813023985745 : Rat) / 549755813888), ((1626047971491 : Rat) / 1099511627776)⟩, ⟨((832106869543 : Rat) / 549755813888), ((104013358693 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS005G035082F04AtU_exact : edge q11EdgeS005G035082F04U q11EdgeS005G035082Y = q11EdgeS005G035082F04 := by
  refine q11Edge082_exact q11EdgeS005G035082F04U q11EdgeS005G035082Y q11EdgeS005G035082F04LogArgument q11EdgeS005G035082F04AtanArgument q11EdgeS005G035082F04LogValue q11EdgeS005G035082F04AtanValue q11EdgeS005G035082F04
    q11EdgeS005G035082F04LogArgument_exact q11EdgeS005G035082F04AtanArgument_exact q11EdgeS005G035082F04LogValue_exact q11EdgeS005G035082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082F04U = N3.frac (1126863170957367173269) (257224193286442405000) := by simp only [q11EdgeS005G035082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G035082Y = N3.frac (12906014002750000) (51444838657288481) := by simp only [q11EdgeS005G035082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := by decide +kernel
  have hBridge11 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : 0 < (1 : Int) := by decide +kernel
  have hInt13 : 0 < (2 : Int) := by decide +kernel
  have hInt14 : (0 : Int) * 2 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) ≤ ((1 : Rat) / (2 : Rat)) := by simpa only [hBridge1, hBridge11] using N3.le hInt12 hInt13 hInt14
  have hInt16 : 0 < (1 : Int) := by decide +kernel
  have hInt17 : 0 < (257224193286442405000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 257224193286442405000 ≤ (1126863170957367173269 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G035082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (51444838657288481 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 51444838657288481 ≤ (12906014002750000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G035082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G035082F04LogValue.lo = N3.frac (813023985745) (274877906944) := by simp only [q11EdgeS005G035082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G035082F04LogValue.hi = N3.frac (1626047971491) (549755813888) := by simp only [q11EdgeS005G035082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (813023985745 : Int) * (549755813888 : Int) = (813023985745 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082F04LogValue.lo) = N3.frac (813023985745) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (1626047971491 : Int) * (1099511627776 : Int) = (1626047971491 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082F04LogValue.hi) = N3.frac (1626047971491) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G035082F04AtanValue.lo = N3.frac (832106869543) (549755813888) := by simp only [q11EdgeS005G035082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G035082F04AtanValue.hi = N3.frac (104013358693) (68719476736) := by simp only [q11EdgeS005G035082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((813023985745 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (263268171857 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082F04LogValue.lo) - (1 : Rat)) = N3.frac (263268171857) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (141410495731872369876811120640000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1126863170957367173269 : Int) * (263268171857 : Int) * (141410495731872369876811120640000 : Int) = (296667206950928112192433388490533 : Int) * 257224193286442405000 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeS005G035082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082F04LogValue.lo) - (1 : Rat))) = N3.frac (296667206950928112192433388490533) (141410495731872369876811120640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1767631196648404623460139008 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (12906014002750000 : Int) * (832106869543 : Int) * (1767631196648404623460139008 : Int) = (671198931881651593327703125 : Int) * 51444838657288481 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G035082Y * q11EdgeS005G035082F04AtanValue.lo) = N3.frac (671198931881651593327703125) (1767631196648404623460139008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (141410495731872369876811120640000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1767631196648404623460139008 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (141410495731872369876811120640000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((296667206950928112192433388490533 : Int) * 1767631196648404623460139008 + (671198931881651593327703125 : Int) * 141410495731872369876811120640000) * (141410495731872369876811120640000 : Int) = (350363121501460239658649638490533 : Int) * 141410495731872369876811120640000 * 1767631196648404623460139008 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G035082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G035082Y * q11EdgeS005G035082F04AtanValue.lo)) = N3.frac (350363121501460239658649638490533) (141410495731872369876811120640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((1626047971491 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (526536343715 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082F04LogValue.hi) - (1 : Rat)) = N3.frac (526536343715) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (56564198292748947950724448256000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (1126863170957367173269 : Int) * (526536343715 : Int) * (56564198292748947950724448256000 : Int) = (118666882780596617511164828830867 : Int) * 257224193286442405000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G035082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082F04LogValue.hi) - (1 : Rat))) = N3.frac (118666882780596617511164828830867) (56564198292748947950724448256000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (220953899581050577932517376 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (12906014002750000 : Int) * (104013358693 : Int) * (220953899581050577932517376 : Int) = (83899866485307277400359375 : Int) * 51444838657288481 * 68719476736 := by decide +kernel
  have hBridge72 : (q11EdgeS005G035082Y * q11EdgeS005G035082F04AtanValue.hi) = N3.frac (83899866485307277400359375) (220953899581050577932517376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (56564198292748947950724448256000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (220953899581050577932517376 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (56564198292748947950724448256000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((118666882780596617511164828830867 : Int) * 220953899581050577932517376 + (83899866485307277400359375 : Int) * 56564198292748947950724448256000) * (56564198292748947950724448256000 : Int) = (140145248600835280525656828830867 : Int) * 56564198292748947950724448256000 * 220953899581050577932517376 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G035082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G035082Y * q11EdgeS005G035082F04AtanValue.hi)) = N3.frac (140145248600835280525656828830867) (56564198292748947950724448256000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (141410495731872369876811120640000 : Nat) := by decide +kernel
  have hInt79 : (2724184821225 : Int) * 141410495731872369876811120640000 ≤ (350363121501460239658649638490533 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (350363121501460239658649638490533 : Int) * 1099511627776 < ((2724184821225 : Int)+1) * 141410495731872369876811120640000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G035082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G035082Y * q11EdgeS005G035082F04AtanValue.lo))) = N3.frac (2724184821225) 1099511627776 := root129_rdn_cert (2724184821225 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (56564198292748947950724448256000 : Nat) := by decide +kernel
  have hInt83 : ((2724184821231 : Int)-1) * 56564198292748947950724448256000 < (140145248600835280525656828830867 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (140145248600835280525656828830867 : Int) * 1099511627776 ≤ (2724184821231 : Int) * 56564198292748947950724448256000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G035082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G035082Y * q11EdgeS005G035082F04AtanValue.hi))) = N3.frac (2724184821231) 1099511627776 := root129_rup_cert (2724184821231 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G035082F04.g.lo = N3.frac (2724184821225) (1099511627776) := by simp only [q11EdgeS005G035082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (2724184821225 : Int) * 1099511627776 = (2724184821225 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G035082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G035082Y * q11EdgeS005G035082F04AtanValue.lo))) = q11EdgeS005G035082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G035082F04.g.hi = N3.frac (2724184821231) (1099511627776) := by simp only [q11EdgeS005G035082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (2724184821231 : Int) * 1099511627776 = (2724184821231 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G035082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G035082Y * q11EdgeS005G035082F04AtanValue.hi))) = q11EdgeS005G035082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G035082F04.l.lo = N3.frac (813023985745) (549755813888) := by simp only [q11EdgeS005G035082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (813023985745 : Int) * 549755813888 = (813023985745 : Int) * 549755813888 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082F04LogValue.lo) = q11EdgeS005G035082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G035082F04.l.hi = N3.frac (1626047971491) (1099511627776) := by simp only [q11EdgeS005G035082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1626047971491 : Int) * 1099511627776 = (1626047971491 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082F04LogValue.hi) = q11EdgeS005G035082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G035082F04.a.lo = N3.frac (832106869543) (549755813888) := by simp only [q11EdgeS005G035082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (832106869543 : Int) * 549755813888 = (832106869543 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G035082F04AtanValue.lo = q11EdgeS005G035082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G035082F04.a.hi = N3.frac (104013358693) (68719476736) := by simp only [q11EdgeS005G035082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (104013358693 : Int) * 68719476736 = (104013358693 : Int) * 68719476736 := by decide +kernel
  have hBridge115 : q11EdgeS005G035082F04AtanValue.hi = q11EdgeS005G035082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G035082F04_exact : edge (q11EdgeS005G035082X + frequencyEdge 4) q11EdgeS005G035082Y = q11EdgeS005G035082F04 := by
  rw [q11EdgeS005G035082F04U_exact]
  exact q11EdgeS005G035082F04AtU_exact

end Li2Lean.P0.Q11Data
end
