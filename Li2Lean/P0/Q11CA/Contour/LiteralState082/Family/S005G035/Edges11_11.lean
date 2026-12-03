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

def q11EdgeS005G035082F02U : Rat := ((612414784384482363269 : Rat) / 257224193286442405000)
def q11EdgeS005G035082F02LogArgument : Rat := ((379215998068671499979404087956915280366361 : Rat) / 66164285611861082016257581382184025000000)
def q11EdgeS005G035082F02AtanArgument : Rat := ((612414784384482363269 : Rat) / 64530070013750000000)
theorem q11EdgeS005G035082F02U_exact : q11EdgeS005G035082X + frequencyEdge 2 = q11EdgeS005G035082F02U := by
  have hBridge1 : q11EdgeS005G035082X = N3.frac (-30645698831623649231) (257224193286442405000) := by simp only [q11EdgeS005G035082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-30645698831623649231 : Int) * 2 + (5 : Int) * 257224193286442405000) * (257224193286442405000 : Int) = (612414784384482363269 : Int) * 257224193286442405000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G035082X + frequencyEdge 2) = N3.frac (612414784384482363269) (257224193286442405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G035082F02U = N3.frac (612414784384482363269) (257224193286442405000) := by simp only [q11EdgeS005G035082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (612414784384482363269 : Int) * 257224193286442405000 = (612414784384482363269 : Int) * 257224193286442405000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G035082X + frequencyEdge 2) = q11EdgeS005G035082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G035082F02LogArgument_exact : q11EdgeS005G035082F02U ^ 2 + q11EdgeS005G035082Y ^ 2 = q11EdgeS005G035082F02LogArgument := by
  have hBridge1 : q11EdgeS005G035082F02U = N3.frac (612414784384482363269) (257224193286442405000) := by simp only [q11EdgeS005G035082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (66164285611861082016257581382184025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (612414784384482363269 : Int) * (612414784384482363269 : Int) * (66164285611861082016257581382184025000000 : Int) = (375051868132692023054215025456915280366361 : Int) * 257224193286442405000 * 257224193286442405000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082F02U * q11EdgeS005G035082F02U) = N3.frac (375051868132692023054215025456915280366361) (66164285611861082016257581382184025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082F02U ^ 2) = (q11EdgeS005G035082F02U * q11EdgeS005G035082F02U) := pow_two q11EdgeS005G035082F02U
  have hBridge8 : (q11EdgeS005G035082F02U ^ 2) = N3.frac (375051868132692023054215025456915280366361) (66164285611861082016257581382184025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((375051868132692023054215025456915280366361 : Int) * 2646571424474443280650303255287361 + (166565197439179077007562500000000 : Int) * 66164285611861082016257581382184025000000) * (66164285611861082016257581382184025000000 : Int) = (379215998068671499979404087956915280366361 : Int) * 66164285611861082016257581382184025000000 * 2646571424474443280650303255287361 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G035082F02U ^ 2) + (q11EdgeS005G035082Y ^ 2)) = N3.frac (379215998068671499979404087956915280366361) (66164285611861082016257581382184025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G035082F02LogArgument = N3.frac (379215998068671499979404087956915280366361) (66164285611861082016257581382184025000000) := by simp only [q11EdgeS005G035082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (66164285611861082016257581382184025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (66164285611861082016257581382184025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (379215998068671499979404087956915280366361 : Int) * 66164285611861082016257581382184025000000 = (379215998068671499979404087956915280366361 : Int) * 66164285611861082016257581382184025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G035082F02U ^ 2) + (q11EdgeS005G035082Y ^ 2)) = q11EdgeS005G035082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G035082F02AtanArgument_exact : q11EdgeS005G035082F02U / q11EdgeS005G035082Y = q11EdgeS005G035082F02AtanArgument := by
  have hBridge1 : q11EdgeS005G035082F02U = N3.frac (612414784384482363269) (257224193286442405000) := by simp only [q11EdgeS005G035082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082Y = N3.frac (12906014002750000) (51444838657288481) := by simp only [q11EdgeS005G035082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (64530070013750000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (12906014002750000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (612414784384482363269 : Int) * 51444838657288481 * (64530070013750000000 : Int) = (612414784384482363269 : Int) * 257224193286442405000 * (12906014002750000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082F02U / q11EdgeS005G035082Y) = N3.frac (612414784384482363269) (64530070013750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G035082F02AtanArgument = N3.frac (612414784384482363269) (64530070013750000000) := by simp only [q11EdgeS005G035082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (64530070013750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (64530070013750000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (612414784384482363269 : Int) * 64530070013750000000 = (612414784384482363269 : Int) * 64530070013750000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G035082F02U / q11EdgeS005G035082Y) = q11EdgeS005G035082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G035082F02LogK : Int := 3
def q11EdgeS005G035082F02LogDown : Rat := ((787721796319 : Rat) / 1099511627776)
def q11EdgeS005G035082F02LogUp : Rat := ((24616306135 : Rat) / 34359738368)
def q11EdgeS005G035082F02LogY : Rat := ((-311789831457 : Rat) / 1887233424095)
theorem q11EdgeS005G035082F02LogK_exact : logRed q11EdgeS005G035082F02LogArgument = q11EdgeS005G035082F02LogK := by
  have hBridge1 : q11EdgeS005G035082F02LogArgument = N3.frac (379215998068671499979404087956915280366361) (66164285611861082016257581382184025000000) := by simp only [q11EdgeS005G035082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (66164285611861082016257581382184025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-883706085049482110649977139399899612759 : Int) * 379215998068671499979404087956915280366361 + (5064899922101213875939939942438683442862 : Int) * 66164285611861082016257581382184025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G035082F02LogArgument.num = (379215998068671499979404087956915280366361 : Int) ∧ q11EdgeS005G035082F02LogArgument.den = (66164285611861082016257581382184025000000 : Nat) := N3.canonical hInt2 (-883706085049482110649977139399899612759) (5064899922101213875939939942438683442862) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 379215998068671499979404087956915280366361 := by decide +kernel
  have hInt6 : (379215998068671499979404087956915280366361 : Nat) < 2 ^ (138 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 379215998068671499979404087956915280366361 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 66164285611861082016257581382184025000000 := by decide +kernel
  have hInt9 : (66164285611861082016257581382184025000000 : Nat) < 2 ^ (135 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 66164285611861082016257581382184025000000 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (66164285611861082016257581382184025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (529314284894888656130060651057472200000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (379215998068671499979404087956915280366361 : Int) * 1 * (529314284894888656130060651057472200000000 : Int) = (379215998068671499979404087956915280366361 : Int) * 66164285611861082016257581382184025000000 * (8 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G035082F02LogArgument / pow2z (3 : Int)) = N3.frac (379215998068671499979404087956915280366361) (529314284894888656130060651057472200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (529314284894888656130060651057472200000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (379215998068671499979404087956915280366361 : Int) * 3 ≤ (4 : Int) * 529314284894888656130060651057472200000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G035082F02LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (529314284894888656130060651057472200000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 529314284894888656130060651057472200000000 ≤ (379215998068671499979404087956915280366361 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G035082F02LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (138 : Int) - 135 = 3 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G035082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G035082F02LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 379215998068671499979404087956915280366361 : Int) - (Nat.log2 66164285611861082016257581382184025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G035082F02LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS005G035082F02LogDown_exact : rdn (q11EdgeS005G035082F02LogArgument / pow2z q11EdgeS005G035082F02LogK) = q11EdgeS005G035082F02LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G035082F02LogK = pow2z (3 : Int) := by simp only [q11EdgeS005G035082F02LogK]
  have hBridge8 : pow2z q11EdgeS005G035082F02LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082F02LogArgument = N3.frac (379215998068671499979404087956915280366361) (66164285611861082016257581382184025000000) := by simp only [q11EdgeS005G035082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (66164285611861082016257581382184025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (529314284894888656130060651057472200000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (379215998068671499979404087956915280366361 : Int) * 1 * (529314284894888656130060651057472200000000 : Int) = (379215998068671499979404087956915280366361 : Int) * 66164285611861082016257581382184025000000 * (8 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082F02LogArgument / pow2z q11EdgeS005G035082F02LogK) = N3.frac (379215998068671499979404087956915280366361) (529314284894888656130060651057472200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (529314284894888656130060651057472200000000 : Nat) := by decide +kernel
  have hInt17 : (787721796319 : Int) * 529314284894888656130060651057472200000000 ≤ (379215998068671499979404087956915280366361 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (379215998068671499979404087956915280366361 : Int) * 1099511627776 < ((787721796319 : Int)+1) * 529314284894888656130060651057472200000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G035082F02LogArgument / pow2z q11EdgeS005G035082F02LogK)) = N3.frac (787721796319) 1099511627776 := root129_rdn_cert (787721796319 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G035082F02LogDown = N3.frac (787721796319) (1099511627776) := by simp only [q11EdgeS005G035082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (787721796319 : Int) * 1099511627776 = (787721796319 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G035082F02LogArgument / pow2z q11EdgeS005G035082F02LogK)) = q11EdgeS005G035082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G035082F02LogUp_exact : rup (q11EdgeS005G035082F02LogArgument / pow2z q11EdgeS005G035082F02LogK) = q11EdgeS005G035082F02LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G035082F02LogK = pow2z (3 : Int) := by simp only [q11EdgeS005G035082F02LogK]
  have hBridge8 : pow2z q11EdgeS005G035082F02LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082F02LogArgument = N3.frac (379215998068671499979404087956915280366361) (66164285611861082016257581382184025000000) := by simp only [q11EdgeS005G035082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (66164285611861082016257581382184025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (529314284894888656130060651057472200000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (379215998068671499979404087956915280366361 : Int) * 1 * (529314284894888656130060651057472200000000 : Int) = (379215998068671499979404087956915280366361 : Int) * 66164285611861082016257581382184025000000 * (8 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082F02LogArgument / pow2z q11EdgeS005G035082F02LogK) = N3.frac (379215998068671499979404087956915280366361) (529314284894888656130060651057472200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (529314284894888656130060651057472200000000 : Nat) := by decide +kernel
  have hInt17 : ((787721796320 : Int)-1) * 529314284894888656130060651057472200000000 < (379215998068671499979404087956915280366361 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (379215998068671499979404087956915280366361 : Int) * 1099511627776 ≤ (787721796320 : Int) * 529314284894888656130060651057472200000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G035082F02LogArgument / pow2z q11EdgeS005G035082F02LogK)) = N3.frac (787721796320) 1099511627776 := root129_rup_cert (787721796320 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G035082F02LogUp = N3.frac (24616306135) (34359738368) := by simp only [q11EdgeS005G035082F02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (787721796320 : Int) * 34359738368 = (24616306135 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G035082F02LogArgument / pow2z q11EdgeS005G035082F02LogK)) = q11EdgeS005G035082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G035082F02LogY_exact : logCoordinate q11EdgeS005G035082F02LogDown = q11EdgeS005G035082F02LogY := by
  have hBridge1 : q11EdgeS005G035082F02LogDown = N3.frac (787721796319) (1099511627776) := by simp only [q11EdgeS005G035082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((787721796319 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-311789831457 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G035082F02LogDown - (1 : Rat)) = N3.frac (-311789831457) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((787721796319 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1887233424095 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G035082F02LogDown + (1 : Rat)) = N3.frac (1887233424095) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1887233424095 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1887233424095 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-311789831457 : Int) * 1099511627776 * (1887233424095 : Int) = (-311789831457 : Int) * 1099511627776 * (1887233424095 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G035082F02LogDown - (1 : Rat)) / (q11EdgeS005G035082F02LogDown + (1 : Rat))) = N3.frac (-311789831457) (1887233424095) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G035082F02LogDown = ((q11EdgeS005G035082F02LogDown - (1 : Rat)) / (q11EdgeS005G035082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G035082F02LogDown = N3.frac (-311789831457) (1887233424095) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G035082F02LogY = N3.frac (-311789831457) (1887233424095) := by simp only [q11EdgeS005G035082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1887233424095 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1887233424095 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-311789831457 : Int) * 1887233424095 = (-311789831457 : Int) * 1887233424095 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G035082F02LogDown = q11EdgeS005G035082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G035082F02LogH0 : Rat := ((44539538511167714119816290096709680244284115940297782511854421313271985026869239478359089071350013075775636655247713525703068 : Rat) / 44131320326812804934410862468026777427803464295387929908440601836465212022582116819775057821011537671999158415771823017578125)
def q11EdgeS005G035082F02LogH1 : Rat := ((12597654896238854463431706921915851910470234205595148222240601384191341075221524937747229570805975021 : Rat) / 37172086277753707117393422363967194571298031693673600306481025159162961099317585696970474206277734375)
def q11EdgeS005G035082F02LogH2 : Rat := ((709643378776257391475373752951307330813243415967080141476342057866844883168 : Rat) / 3478920005132573035663010481729447714627886564512782630687633234136175578125)
def q11EdgeS005G035082F02LogH3 : Rat := ((142567271342715526638689577591382261355465734772407 : Rat) / 976772003998721537211340300082312081257592887698125)
def q11EdgeS005G035082F02LogH4 : Rat := ((40053066058234579592944916 : Rat) / 352603349705112474530333475)
def q11EdgeS005G035082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G035082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G035082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G035082F02LogP1 : Rat := ((97212898999984466742849 : Rat) / 3561649997021338126569025)
def q11EdgeS005G035082F02LogP2 : Rat := ((9450347731981180934082877859784077719092636801 : Rat) / 12685350701282097885861562338731325730618089450625)
def q11EdgeS005G035082F02LogP3 : Rat := ((918695699583818817364237229702383941392160722378750063530179420986049 : Rat) / 45180779287436013450168967295187632657505020318347826372566665378391890625)
def q11EdgeS005G035082F02LogP4 : Rat := ((89309072255361850390183886721728938752858104711413092326766684459040489982255655414899513601 : Rat) / 160918122414518212629408754822368807667956847158760174486930844844861303460249288731473914312890625)
def q11EdgeS005G035082F02LogP5 : Rat := ((8681993820942806509648796996146210512360155624657058617462947828673873017725448870769814094320555619258410844989249 : Rat) / 573134030218348116031309902182165940620824211628414674135592231642405350942624893763312439233916073662326732672361337890625)
def q11EdgeS005G035082F02LogP6 : Rat := ((844001788433802274356426930195086940244367124920185879255261006383450189103131982442910540021534076949194803015385380179276174795452630401 : Rat) / 2041302817020007083285685076169915863228187580366953128863130323941209191330996101976034721481525171237087291823846664171697149582454140761962890625)
theorem q11EdgeS005G035082F02LogH6_exact : hsum (q11EdgeS005G035082F02LogY ^ 2) 6 0 = q11EdgeS005G035082F02LogH6 := by
  have hBridge1 : q11EdgeS005G035082F02LogY = N3.frac (-311789831457) (1887233424095) := by simp only [q11EdgeS005G035082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1887233424095 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1887233424095 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3561649997021338126569025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-311789831457 : Int) * (-311789831457 : Int) * (3561649997021338126569025 : Int) = (97212898999984466742849 : Int) * 1887233424095 * 1887233424095 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082F02LogY * q11EdgeS005G035082F02LogY) = N3.frac (97212898999984466742849) (3561649997021338126569025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082F02LogY ^ 2) = (q11EdgeS005G035082F02LogY * q11EdgeS005G035082F02LogY) := pow_two q11EdgeS005G035082F02LogY
  have hBridge8 : (q11EdgeS005G035082F02LogY ^ 2) = N3.frac (97212898999984466742849) (3561649997021338126569025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082F02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G035082F02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G035082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G035082F02LogH5_exact : hsum (q11EdgeS005G035082F02LogY ^ 2) 5 1 = q11EdgeS005G035082F02LogH5 := by
  have hBridge1 : q11EdgeS005G035082F02LogY = N3.frac (-311789831457) (1887233424095) := by simp only [q11EdgeS005G035082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1887233424095 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1887233424095 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3561649997021338126569025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-311789831457 : Int) * (-311789831457 : Int) * (3561649997021338126569025 : Int) = (97212898999984466742849 : Int) * 1887233424095 * 1887233424095 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082F02LogY * q11EdgeS005G035082F02LogY) = N3.frac (97212898999984466742849) (3561649997021338126569025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082F02LogY ^ 2) = (q11EdgeS005G035082F02LogY * q11EdgeS005G035082F02LogY) := pow_two q11EdgeS005G035082F02LogY
  have hBridge8 : (q11EdgeS005G035082F02LogY ^ 2) = N3.frac (97212898999984466742849) (3561649997021338126569025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082F02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G035082F02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G035082F02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G035082F02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3561649997021338126569025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (97212898999984466742849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3561649997021338126569025 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G035082F02LogY ^ 2) * q11EdgeS005G035082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G035082F02LogY ^ 2) * q11EdgeS005G035082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G035082F02LogY ^ 2) * q11EdgeS005G035082F02LogH6)) = q11EdgeS005G035082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G035082F02LogY ^ 2) 5 0 q11EdgeS005G035082F02LogH6 q11EdgeS005G035082F02LogH5 q11EdgeS005G035082F02LogH6_exact hBridge32
theorem q11EdgeS005G035082F02LogH4_exact : hsum (q11EdgeS005G035082F02LogY ^ 2) 4 2 = q11EdgeS005G035082F02LogH4 := by
  have hBridge1 : q11EdgeS005G035082F02LogY = N3.frac (-311789831457) (1887233424095) := by simp only [q11EdgeS005G035082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1887233424095 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1887233424095 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3561649997021338126569025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-311789831457 : Int) * (-311789831457 : Int) * (3561649997021338126569025 : Int) = (97212898999984466742849 : Int) * 1887233424095 * 1887233424095 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082F02LogY * q11EdgeS005G035082F02LogY) = N3.frac (97212898999984466742849) (3561649997021338126569025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082F02LogY ^ 2) = (q11EdgeS005G035082F02LogY * q11EdgeS005G035082F02LogY) := pow_two q11EdgeS005G035082F02LogY
  have hBridge8 : (q11EdgeS005G035082F02LogY ^ 2) = N3.frac (97212898999984466742849) (3561649997021338126569025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082F02LogH4 = N3.frac (40053066058234579592944916) (352603349705112474530333475) := by simp only [q11EdgeS005G035082F02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G035082F02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G035082F02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3561649997021338126569025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (39178149967234719392259275 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (97212898999984466742849 : Int) * (1 : Int) * (39178149967234719392259275 : Int) = (97212898999984466742849 : Int) * 3561649997021338126569025 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G035082F02LogY ^ 2) * q11EdgeS005G035082F02LogH5) = N3.frac (97212898999984466742849) (39178149967234719392259275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (39178149967234719392259275 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (352603349705112474530333475 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 39178149967234719392259275 + (97212898999984466742849 : Int) * 9) * (352603349705112474530333475 : Int) = (40053066058234579592944916 : Int) * 9 * 39178149967234719392259275 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G035082F02LogY ^ 2) * q11EdgeS005G035082F02LogH5)) = N3.frac (40053066058234579592944916) (352603349705112474530333475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (352603349705112474530333475 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (352603349705112474530333475 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (40053066058234579592944916 : Int) * 352603349705112474530333475 = (40053066058234579592944916 : Int) * 352603349705112474530333475 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G035082F02LogY ^ 2) * q11EdgeS005G035082F02LogH5)) = q11EdgeS005G035082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G035082F02LogY ^ 2) 4 1 q11EdgeS005G035082F02LogH5 q11EdgeS005G035082F02LogH4 q11EdgeS005G035082F02LogH5_exact hBridge32
theorem q11EdgeS005G035082F02LogH3_exact : hsum (q11EdgeS005G035082F02LogY ^ 2) 3 3 = q11EdgeS005G035082F02LogH3 := by
  have hBridge1 : q11EdgeS005G035082F02LogY = N3.frac (-311789831457) (1887233424095) := by simp only [q11EdgeS005G035082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1887233424095 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1887233424095 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3561649997021338126569025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-311789831457 : Int) * (-311789831457 : Int) * (3561649997021338126569025 : Int) = (97212898999984466742849 : Int) * 1887233424095 * 1887233424095 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082F02LogY * q11EdgeS005G035082F02LogY) = N3.frac (97212898999984466742849) (3561649997021338126569025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082F02LogY ^ 2) = (q11EdgeS005G035082F02LogY * q11EdgeS005G035082F02LogY) := pow_two q11EdgeS005G035082F02LogY
  have hBridge8 : (q11EdgeS005G035082F02LogY ^ 2) = N3.frac (97212898999984466742849) (3561649997021338126569025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082F02LogH3 = N3.frac (142567271342715526638689577591382261355465734772407) (976772003998721537211340300082312081257592887698125) := by simp only [q11EdgeS005G035082F02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G035082F02LogH4 = N3.frac (40053066058234579592944916) (352603349705112474530333475) := by simp only [q11EdgeS005G035082F02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3561649997021338126569025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (352603349705112474530333475 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (139538857714103076744477185726044583036798983956875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (97212898999984466742849 : Int) * (40053066058234579592944916 : Int) * (139538857714103076744477185726044583036798983956875 : Int) = (432630518373207127744627409333954045523821545076 : Int) * 3561649997021338126569025 * 352603349705112474530333475 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G035082F02LogY ^ 2) * q11EdgeS005G035082F02LogH4) = N3.frac (432630518373207127744627409333954045523821545076) (139538857714103076744477185726044583036798983956875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (139538857714103076744477185726044583036798983956875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (976772003998721537211340300082312081257592887698125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 139538857714103076744477185726044583036798983956875 + (432630518373207127744627409333954045523821545076 : Int) * 7) * (976772003998721537211340300082312081257592887698125 : Int) = (142567271342715526638689577591382261355465734772407 : Int) * 7 * 139538857714103076744477185726044583036798983956875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G035082F02LogY ^ 2) * q11EdgeS005G035082F02LogH4)) = N3.frac (142567271342715526638689577591382261355465734772407) (976772003998721537211340300082312081257592887698125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (976772003998721537211340300082312081257592887698125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (976772003998721537211340300082312081257592887698125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (142567271342715526638689577591382261355465734772407 : Int) * 976772003998721537211340300082312081257592887698125 = (142567271342715526638689577591382261355465734772407 : Int) * 976772003998721537211340300082312081257592887698125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G035082F02LogY ^ 2) * q11EdgeS005G035082F02LogH4)) = q11EdgeS005G035082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G035082F02LogY ^ 2) 3 2 q11EdgeS005G035082F02LogH4 q11EdgeS005G035082F02LogH3 q11EdgeS005G035082F02LogH4_exact hBridge32
theorem q11EdgeS005G035082F02LogH2_exact : hsum (q11EdgeS005G035082F02LogY ^ 2) 2 4 = q11EdgeS005G035082F02LogH2 := by
  have hBridge1 : q11EdgeS005G035082F02LogY = N3.frac (-311789831457) (1887233424095) := by simp only [q11EdgeS005G035082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1887233424095 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1887233424095 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3561649997021338126569025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-311789831457 : Int) * (-311789831457 : Int) * (3561649997021338126569025 : Int) = (97212898999984466742849 : Int) * 1887233424095 * 1887233424095 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082F02LogY * q11EdgeS005G035082F02LogY) = N3.frac (97212898999984466742849) (3561649997021338126569025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082F02LogY ^ 2) = (q11EdgeS005G035082F02LogY * q11EdgeS005G035082F02LogY) := pow_two q11EdgeS005G035082F02LogY
  have hBridge8 : (q11EdgeS005G035082F02LogY ^ 2) = N3.frac (97212898999984466742849) (3561649997021338126569025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082F02LogH2 = N3.frac (709643378776257391475373752951307330813243415967080141476342057866844883168) (3478920005132573035663010481729447714627886564512782630687633234136175578125) := by simp only [q11EdgeS005G035082F02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G035082F02LogH3 = N3.frac (142567271342715526638689577591382261355465734772407) (976772003998721537211340300082312081257592887698125) := by simp only [q11EdgeS005G035082F02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3561649997021338126569025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (976772003998721537211340300082312081257592887698125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3478920005132573035663010481729447714627886564512782630687633234136175578125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (97212898999984466742849 : Int) * (142567271342715526638689577591382261355465734772407 : Int) * (3478920005132573035663010481729447714627886564512782630687633234136175578125 : Int) = (13859377749742784342771656605417787887666103064523615338815411039609767543 : Int) * 3561649997021338126569025 * 976772003998721537211340300082312081257592887698125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G035082F02LogY ^ 2) * q11EdgeS005G035082F02LogH3) = N3.frac (13859377749742784342771656605417787887666103064523615338815411039609767543) (3478920005132573035663010481729447714627886564512782630687633234136175578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3478920005132573035663010481729447714627886564512782630687633234136175578125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3478920005132573035663010481729447714627886564512782630687633234136175578125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3478920005132573035663010481729447714627886564512782630687633234136175578125 + (13859377749742784342771656605417787887666103064523615338815411039609767543 : Int) * 5) * (3478920005132573035663010481729447714627886564512782630687633234136175578125 : Int) = (709643378776257391475373752951307330813243415967080141476342057866844883168 : Int) * 5 * 3478920005132573035663010481729447714627886564512782630687633234136175578125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G035082F02LogY ^ 2) * q11EdgeS005G035082F02LogH3)) = N3.frac (709643378776257391475373752951307330813243415967080141476342057866844883168) (3478920005132573035663010481729447714627886564512782630687633234136175578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3478920005132573035663010481729447714627886564512782630687633234136175578125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3478920005132573035663010481729447714627886564512782630687633234136175578125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (709643378776257391475373752951307330813243415967080141476342057866844883168 : Int) * 3478920005132573035663010481729447714627886564512782630687633234136175578125 = (709643378776257391475373752951307330813243415967080141476342057866844883168 : Int) * 3478920005132573035663010481729447714627886564512782630687633234136175578125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G035082F02LogY ^ 2) * q11EdgeS005G035082F02LogH3)) = q11EdgeS005G035082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G035082F02LogY ^ 2) 2 3 q11EdgeS005G035082F02LogH3 q11EdgeS005G035082F02LogH2 q11EdgeS005G035082F02LogH3_exact hBridge32
theorem q11EdgeS005G035082F02LogH1_exact : hsum (q11EdgeS005G035082F02LogY ^ 2) 1 5 = q11EdgeS005G035082F02LogH1 := by
  have hBridge1 : q11EdgeS005G035082F02LogY = N3.frac (-311789831457) (1887233424095) := by simp only [q11EdgeS005G035082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1887233424095 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1887233424095 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3561649997021338126569025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-311789831457 : Int) * (-311789831457 : Int) * (3561649997021338126569025 : Int) = (97212898999984466742849 : Int) * 1887233424095 * 1887233424095 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082F02LogY * q11EdgeS005G035082F02LogY) = N3.frac (97212898999984466742849) (3561649997021338126569025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082F02LogY ^ 2) = (q11EdgeS005G035082F02LogY * q11EdgeS005G035082F02LogY) := pow_two q11EdgeS005G035082F02LogY
  have hBridge8 : (q11EdgeS005G035082F02LogY ^ 2) = N3.frac (97212898999984466742849) (3561649997021338126569025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082F02LogH1 = N3.frac (12597654896238854463431706921915851910470234205595148222240601384191341075221524937747229570805975021) (37172086277753707117393422363967194571298031693673600306481025159162961099317585696970474206277734375) := by simp only [q11EdgeS005G035082F02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G035082F02LogH2 = N3.frac (709643378776257391475373752951307330813243415967080141476342057866844883168) (3478920005132573035663010481729447714627886564512782630687633234136175578125) := by simp only [q11EdgeS005G035082F02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3561649997021338126569025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3478920005132573035663010481729447714627886564512782630687633234136175578125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (12390695425917902372464474121322398190432677231224533435493675053054320366439195232323491402092578125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (97212898999984466742849 : Int) * (709643378776257391475373752951307330813243415967080141476342057866844883168 : Int) * (12390695425917902372464474121322398190432677231224533435493675053054320366439195232323491402092578125 : Int) = (68986490106984030322410933531151240012518991456871595582308777045673569594109901807912722904465632 : Int) * 3561649997021338126569025 * 3478920005132573035663010481729447714627886564512782630687633234136175578125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G035082F02LogY ^ 2) * q11EdgeS005G035082F02LogH2) = N3.frac (68986490106984030322410933531151240012518991456871595582308777045673569594109901807912722904465632) (12390695425917902372464474121322398190432677231224533435493675053054320366439195232323491402092578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (12390695425917902372464474121322398190432677231224533435493675053054320366439195232323491402092578125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (37172086277753707117393422363967194571298031693673600306481025159162961099317585696970474206277734375 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 12390695425917902372464474121322398190432677231224533435493675053054320366439195232323491402092578125 + (68986490106984030322410933531151240012518991456871595582308777045673569594109901807912722904465632 : Int) * 3) * (37172086277753707117393422363967194571298031693673600306481025159162961099317585696970474206277734375 : Int) = (12597654896238854463431706921915851910470234205595148222240601384191341075221524937747229570805975021 : Int) * 3 * 12390695425917902372464474121322398190432677231224533435493675053054320366439195232323491402092578125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G035082F02LogY ^ 2) * q11EdgeS005G035082F02LogH2)) = N3.frac (12597654896238854463431706921915851910470234205595148222240601384191341075221524937747229570805975021) (37172086277753707117393422363967194571298031693673600306481025159162961099317585696970474206277734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37172086277753707117393422363967194571298031693673600306481025159162961099317585696970474206277734375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (37172086277753707117393422363967194571298031693673600306481025159162961099317585696970474206277734375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (12597654896238854463431706921915851910470234205595148222240601384191341075221524937747229570805975021 : Int) * 37172086277753707117393422363967194571298031693673600306481025159162961099317585696970474206277734375 = (12597654896238854463431706921915851910470234205595148222240601384191341075221524937747229570805975021 : Int) * 37172086277753707117393422363967194571298031693673600306481025159162961099317585696970474206277734375 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G035082F02LogY ^ 2) * q11EdgeS005G035082F02LogH2)) = q11EdgeS005G035082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G035082F02LogY ^ 2) 1 4 q11EdgeS005G035082F02LogH2 q11EdgeS005G035082F02LogH1 q11EdgeS005G035082F02LogH2_exact hBridge32
theorem q11EdgeS005G035082F02LogH0_exact : hsum (q11EdgeS005G035082F02LogY ^ 2) 0 6 = q11EdgeS005G035082F02LogH0 := by
  have hBridge1 : q11EdgeS005G035082F02LogY = N3.frac (-311789831457) (1887233424095) := by simp only [q11EdgeS005G035082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1887233424095 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1887233424095 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3561649997021338126569025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-311789831457 : Int) * (-311789831457 : Int) * (3561649997021338126569025 : Int) = (97212898999984466742849 : Int) * 1887233424095 * 1887233424095 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082F02LogY * q11EdgeS005G035082F02LogY) = N3.frac (97212898999984466742849) (3561649997021338126569025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082F02LogY ^ 2) = (q11EdgeS005G035082F02LogY * q11EdgeS005G035082F02LogY) := pow_two q11EdgeS005G035082F02LogY
  have hBridge8 : (q11EdgeS005G035082F02LogY ^ 2) = N3.frac (97212898999984466742849) (3561649997021338126569025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082F02LogH0 = N3.frac (44539538511167714119816290096709680244284115940297782511854421313271985026869239478359089071350013075775636655247713525703068) (44131320326812804934410862468026777427803464295387929908440601836465212022582116819775057821011537671999158415771823017578125) := by simp only [q11EdgeS005G035082F02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G035082F02LogH1 = N3.frac (12597654896238854463431706921915851910470234205595148222240601384191341075221524937747229570805975021) (37172086277753707117393422363967194571298031693673600306481025159162961099317585696970474206277734375) := by simp only [q11EdgeS005G035082F02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3561649997021338126569025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (37172086277753707117393422363967194571298031693673600306481025159162961099317585696970474206277734375 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (44131320326812804934410862468026777427803464295387929908440601836465212022582116819775057821011537671999158415771823017578125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (97212898999984466742849 : Int) * (12597654896238854463431706921915851910470234205595148222240601384191341075221524937747229570805975021 : Int) * (44131320326812804934410862468026777427803464295387929908440601836465212022582116819775057821011537671999158415771823017578125 : Int) = (408218184354909185405427628682902816480651644909852603413819476806773004287122658584031250338475403776478239475890508124943 : Int) * 3561649997021338126569025 * 37172086277753707117393422363967194571298031693673600306481025159162961099317585696970474206277734375 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G035082F02LogY ^ 2) * q11EdgeS005G035082F02LogH1) = N3.frac (408218184354909185405427628682902816480651644909852603413819476806773004287122658584031250338475403776478239475890508124943) (44131320326812804934410862468026777427803464295387929908440601836465212022582116819775057821011537671999158415771823017578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (44131320326812804934410862468026777427803464295387929908440601836465212022582116819775057821011537671999158415771823017578125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (44131320326812804934410862468026777427803464295387929908440601836465212022582116819775057821011537671999158415771823017578125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 44131320326812804934410862468026777427803464295387929908440601836465212022582116819775057821011537671999158415771823017578125 + (408218184354909185405427628682902816480651644909852603413819476806773004287122658584031250338475403776478239475890508124943 : Int) * 1) * (44131320326812804934410862468026777427803464295387929908440601836465212022582116819775057821011537671999158415771823017578125 : Int) = (44539538511167714119816290096709680244284115940297782511854421313271985026869239478359089071350013075775636655247713525703068 : Int) * 1 * 44131320326812804934410862468026777427803464295387929908440601836465212022582116819775057821011537671999158415771823017578125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G035082F02LogY ^ 2) * q11EdgeS005G035082F02LogH1)) = N3.frac (44539538511167714119816290096709680244284115940297782511854421313271985026869239478359089071350013075775636655247713525703068) (44131320326812804934410862468026777427803464295387929908440601836465212022582116819775057821011537671999158415771823017578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (44131320326812804934410862468026777427803464295387929908440601836465212022582116819775057821011537671999158415771823017578125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (44131320326812804934410862468026777427803464295387929908440601836465212022582116819775057821011537671999158415771823017578125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (44539538511167714119816290096709680244284115940297782511854421313271985026869239478359089071350013075775636655247713525703068 : Int) * 44131320326812804934410862468026777427803464295387929908440601836465212022582116819775057821011537671999158415771823017578125 = (44539538511167714119816290096709680244284115940297782511854421313271985026869239478359089071350013075775636655247713525703068 : Int) * 44131320326812804934410862468026777427803464295387929908440601836465212022582116819775057821011537671999158415771823017578125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G035082F02LogY ^ 2) * q11EdgeS005G035082F02LogH1)) = q11EdgeS005G035082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G035082F02LogY ^ 2) 0 5 q11EdgeS005G035082F02LogH1 q11EdgeS005G035082F02LogH0 q11EdgeS005G035082F02LogH1_exact hBridge32
theorem q11EdgeS005G035082F02LogP0_exact : (q11EdgeS005G035082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G035082F02LogP0 := by
  have hBridge1 : q11EdgeS005G035082F02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G035082F02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G035082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G035082F02LogP1_exact : (q11EdgeS005G035082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G035082F02LogP1 := by
  have hBridge1 : q11EdgeS005G035082F02LogP1 = N3.frac (97212898999984466742849) (3561649997021338126569025) := by simp only [q11EdgeS005G035082F02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082F02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G035082F02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082F02LogY = N3.frac (-311789831457) (1887233424095) := by simp only [q11EdgeS005G035082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1887233424095 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1887233424095 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3561649997021338126569025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-311789831457 : Int) * (-311789831457 : Int) * (3561649997021338126569025 : Int) = (97212898999984466742849 : Int) * 1887233424095 * 1887233424095 := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082F02LogY * q11EdgeS005G035082F02LogY) = N3.frac (97212898999984466742849) (3561649997021338126569025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082F02LogY ^ 2) = (q11EdgeS005G035082F02LogY * q11EdgeS005G035082F02LogY) := pow_two q11EdgeS005G035082F02LogY
  have hBridge10 : (q11EdgeS005G035082F02LogY ^ 2) = N3.frac (97212898999984466742849) (3561649997021338126569025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3561649997021338126569025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3561649997021338126569025 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (97212898999984466742849 : Int) * (3561649997021338126569025 : Int) = (97212898999984466742849 : Int) * 1 * 3561649997021338126569025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082F02LogP0 * (q11EdgeS005G035082F02LogY ^ 2)) = N3.frac (97212898999984466742849) (3561649997021338126569025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3561649997021338126569025 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3561649997021338126569025 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (97212898999984466742849 : Int) * 3561649997021338126569025 = (97212898999984466742849 : Int) * 3561649997021338126569025 := by decide +kernel
  have hBridge19 : (q11EdgeS005G035082F02LogP0 * (q11EdgeS005G035082F02LogY ^ 2)) = q11EdgeS005G035082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082F02LogY ^ 2) 0 q11EdgeS005G035082F02LogP0 q11EdgeS005G035082F02LogP1 q11EdgeS005G035082F02LogP0_exact hBridge19
theorem q11EdgeS005G035082F02LogP2_exact : (q11EdgeS005G035082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G035082F02LogP2 := by
  have hBridge1 : q11EdgeS005G035082F02LogP2 = N3.frac (9450347731981180934082877859784077719092636801) (12685350701282097885861562338731325730618089450625) := by simp only [q11EdgeS005G035082F02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082F02LogP1 = N3.frac (97212898999984466742849) (3561649997021338126569025) := by simp only [q11EdgeS005G035082F02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082F02LogY = N3.frac (-311789831457) (1887233424095) := by simp only [q11EdgeS005G035082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1887233424095 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1887233424095 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3561649997021338126569025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-311789831457 : Int) * (-311789831457 : Int) * (3561649997021338126569025 : Int) = (97212898999984466742849 : Int) * 1887233424095 * 1887233424095 := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082F02LogY * q11EdgeS005G035082F02LogY) = N3.frac (97212898999984466742849) (3561649997021338126569025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082F02LogY ^ 2) = (q11EdgeS005G035082F02LogY * q11EdgeS005G035082F02LogY) := pow_two q11EdgeS005G035082F02LogY
  have hBridge10 : (q11EdgeS005G035082F02LogY ^ 2) = N3.frac (97212898999984466742849) (3561649997021338126569025) := hBridge9.trans hBridge8
  have hInt11 : (3561649997021338126569025 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3561649997021338126569025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (12685350701282097885861562338731325730618089450625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (97212898999984466742849 : Int) * (97212898999984466742849 : Int) * (12685350701282097885861562338731325730618089450625 : Int) = (9450347731981180934082877859784077719092636801 : Int) * 3561649997021338126569025 * 3561649997021338126569025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082F02LogP1 * (q11EdgeS005G035082F02LogY ^ 2)) = N3.frac (9450347731981180934082877859784077719092636801) (12685350701282097885861562338731325730618089450625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12685350701282097885861562338731325730618089450625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (12685350701282097885861562338731325730618089450625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (9450347731981180934082877859784077719092636801 : Int) * 12685350701282097885861562338731325730618089450625 = (9450347731981180934082877859784077719092636801 : Int) * 12685350701282097885861562338731325730618089450625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G035082F02LogP1 * (q11EdgeS005G035082F02LogY ^ 2)) = q11EdgeS005G035082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082F02LogY ^ 2) 1 q11EdgeS005G035082F02LogP1 q11EdgeS005G035082F02LogP2 q11EdgeS005G035082F02LogP1_exact hBridge19
theorem q11EdgeS005G035082F02LogP3_exact : (q11EdgeS005G035082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G035082F02LogP3 := by
  have hBridge1 : q11EdgeS005G035082F02LogP3 = N3.frac (918695699583818817364237229702383941392160722378750063530179420986049) (45180779287436013450168967295187632657505020318347826372566665378391890625) := by simp only [q11EdgeS005G035082F02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082F02LogP2 = N3.frac (9450347731981180934082877859784077719092636801) (12685350701282097885861562338731325730618089450625) := by simp only [q11EdgeS005G035082F02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082F02LogY = N3.frac (-311789831457) (1887233424095) := by simp only [q11EdgeS005G035082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1887233424095 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1887233424095 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3561649997021338126569025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-311789831457 : Int) * (-311789831457 : Int) * (3561649997021338126569025 : Int) = (97212898999984466742849 : Int) * 1887233424095 * 1887233424095 := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082F02LogY * q11EdgeS005G035082F02LogY) = N3.frac (97212898999984466742849) (3561649997021338126569025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082F02LogY ^ 2) = (q11EdgeS005G035082F02LogY * q11EdgeS005G035082F02LogY) := pow_two q11EdgeS005G035082F02LogY
  have hBridge10 : (q11EdgeS005G035082F02LogY ^ 2) = N3.frac (97212898999984466742849) (3561649997021338126569025) := hBridge9.trans hBridge8
  have hInt11 : (12685350701282097885861562338731325730618089450625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3561649997021338126569025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (45180779287436013450168967295187632657505020318347826372566665378391890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9450347731981180934082877859784077719092636801 : Int) * (97212898999984466742849 : Int) * (45180779287436013450168967295187632657505020318347826372566665378391890625 : Int) = (918695699583818817364237229702383941392160722378750063530179420986049 : Int) * 12685350701282097885861562338731325730618089450625 * 3561649997021338126569025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082F02LogP2 * (q11EdgeS005G035082F02LogY ^ 2)) = N3.frac (918695699583818817364237229702383941392160722378750063530179420986049) (45180779287436013450168967295187632657505020318347826372566665378391890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (45180779287436013450168967295187632657505020318347826372566665378391890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (45180779287436013450168967295187632657505020318347826372566665378391890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (918695699583818817364237229702383941392160722378750063530179420986049 : Int) * 45180779287436013450168967295187632657505020318347826372566665378391890625 = (918695699583818817364237229702383941392160722378750063530179420986049 : Int) * 45180779287436013450168967295187632657505020318347826372566665378391890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G035082F02LogP2 * (q11EdgeS005G035082F02LogY ^ 2)) = q11EdgeS005G035082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082F02LogY ^ 2) 2 q11EdgeS005G035082F02LogP2 q11EdgeS005G035082F02LogP3 q11EdgeS005G035082F02LogP2_exact hBridge19
theorem q11EdgeS005G035082F02LogP4_exact : (q11EdgeS005G035082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G035082F02LogP4 := by
  have hBridge1 : q11EdgeS005G035082F02LogP4 = N3.frac (89309072255361850390183886721728938752858104711413092326766684459040489982255655414899513601) (160918122414518212629408754822368807667956847158760174486930844844861303460249288731473914312890625) := by simp only [q11EdgeS005G035082F02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082F02LogP3 = N3.frac (918695699583818817364237229702383941392160722378750063530179420986049) (45180779287436013450168967295187632657505020318347826372566665378391890625) := by simp only [q11EdgeS005G035082F02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082F02LogY = N3.frac (-311789831457) (1887233424095) := by simp only [q11EdgeS005G035082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1887233424095 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1887233424095 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3561649997021338126569025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-311789831457 : Int) * (-311789831457 : Int) * (3561649997021338126569025 : Int) = (97212898999984466742849 : Int) * 1887233424095 * 1887233424095 := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082F02LogY * q11EdgeS005G035082F02LogY) = N3.frac (97212898999984466742849) (3561649997021338126569025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082F02LogY ^ 2) = (q11EdgeS005G035082F02LogY * q11EdgeS005G035082F02LogY) := pow_two q11EdgeS005G035082F02LogY
  have hBridge10 : (q11EdgeS005G035082F02LogY ^ 2) = N3.frac (97212898999984466742849) (3561649997021338126569025) := hBridge9.trans hBridge8
  have hInt11 : (45180779287436013450168967295187632657505020318347826372566665378391890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3561649997021338126569025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (160918122414518212629408754822368807667956847158760174486930844844861303460249288731473914312890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (918695699583818817364237229702383941392160722378750063530179420986049 : Int) * (97212898999984466742849 : Int) * (160918122414518212629408754822368807667956847158760174486930844844861303460249288731473914312890625 : Int) = (89309072255361850390183886721728938752858104711413092326766684459040489982255655414899513601 : Int) * 45180779287436013450168967295187632657505020318347826372566665378391890625 * 3561649997021338126569025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082F02LogP3 * (q11EdgeS005G035082F02LogY ^ 2)) = N3.frac (89309072255361850390183886721728938752858104711413092326766684459040489982255655414899513601) (160918122414518212629408754822368807667956847158760174486930844844861303460249288731473914312890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (160918122414518212629408754822368807667956847158760174486930844844861303460249288731473914312890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (160918122414518212629408754822368807667956847158760174486930844844861303460249288731473914312890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (89309072255361850390183886721728938752858104711413092326766684459040489982255655414899513601 : Int) * 160918122414518212629408754822368807667956847158760174486930844844861303460249288731473914312890625 = (89309072255361850390183886721728938752858104711413092326766684459040489982255655414899513601 : Int) * 160918122414518212629408754822368807667956847158760174486930844844861303460249288731473914312890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G035082F02LogP3 * (q11EdgeS005G035082F02LogY ^ 2)) = q11EdgeS005G035082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082F02LogY ^ 2) 3 q11EdgeS005G035082F02LogP3 q11EdgeS005G035082F02LogP4 q11EdgeS005G035082F02LogP3_exact hBridge19
theorem q11EdgeS005G035082F02LogP5_exact : (q11EdgeS005G035082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G035082F02LogP5 := by
  have hBridge1 : q11EdgeS005G035082F02LogP5 = N3.frac (8681993820942806509648796996146210512360155624657058617462947828673873017725448870769814094320555619258410844989249) (573134030218348116031309902182165940620824211628414674135592231642405350942624893763312439233916073662326732672361337890625) := by simp only [q11EdgeS005G035082F02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082F02LogP4 = N3.frac (89309072255361850390183886721728938752858104711413092326766684459040489982255655414899513601) (160918122414518212629408754822368807667956847158760174486930844844861303460249288731473914312890625) := by simp only [q11EdgeS005G035082F02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082F02LogY = N3.frac (-311789831457) (1887233424095) := by simp only [q11EdgeS005G035082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1887233424095 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1887233424095 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3561649997021338126569025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-311789831457 : Int) * (-311789831457 : Int) * (3561649997021338126569025 : Int) = (97212898999984466742849 : Int) * 1887233424095 * 1887233424095 := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082F02LogY * q11EdgeS005G035082F02LogY) = N3.frac (97212898999984466742849) (3561649997021338126569025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082F02LogY ^ 2) = (q11EdgeS005G035082F02LogY * q11EdgeS005G035082F02LogY) := pow_two q11EdgeS005G035082F02LogY
  have hBridge10 : (q11EdgeS005G035082F02LogY ^ 2) = N3.frac (97212898999984466742849) (3561649997021338126569025) := hBridge9.trans hBridge8
  have hInt11 : (160918122414518212629408754822368807667956847158760174486930844844861303460249288731473914312890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3561649997021338126569025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (573134030218348116031309902182165940620824211628414674135592231642405350942624893763312439233916073662326732672361337890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (89309072255361850390183886721728938752858104711413092326766684459040489982255655414899513601 : Int) * (97212898999984466742849 : Int) * (573134030218348116031309902182165940620824211628414674135592231642405350942624893763312439233916073662326732672361337890625 : Int) = (8681993820942806509648796996146210512360155624657058617462947828673873017725448870769814094320555619258410844989249 : Int) * 160918122414518212629408754822368807667956847158760174486930844844861303460249288731473914312890625 * 3561649997021338126569025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082F02LogP4 * (q11EdgeS005G035082F02LogY ^ 2)) = N3.frac (8681993820942806509648796996146210512360155624657058617462947828673873017725448870769814094320555619258410844989249) (573134030218348116031309902182165940620824211628414674135592231642405350942624893763312439233916073662326732672361337890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (573134030218348116031309902182165940620824211628414674135592231642405350942624893763312439233916073662326732672361337890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (573134030218348116031309902182165940620824211628414674135592231642405350942624893763312439233916073662326732672361337890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8681993820942806509648796996146210512360155624657058617462947828673873017725448870769814094320555619258410844989249 : Int) * 573134030218348116031309902182165940620824211628414674135592231642405350942624893763312439233916073662326732672361337890625 = (8681993820942806509648796996146210512360155624657058617462947828673873017725448870769814094320555619258410844989249 : Int) * 573134030218348116031309902182165940620824211628414674135592231642405350942624893763312439233916073662326732672361337890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G035082F02LogP4 * (q11EdgeS005G035082F02LogY ^ 2)) = q11EdgeS005G035082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082F02LogY ^ 2) 4 q11EdgeS005G035082F02LogP4 q11EdgeS005G035082F02LogP5 q11EdgeS005G035082F02LogP4_exact hBridge19
theorem q11EdgeS005G035082F02LogP6_exact : (q11EdgeS005G035082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G035082F02LogP6 := by
  have hBridge1 : q11EdgeS005G035082F02LogP6 = N3.frac (844001788433802274356426930195086940244367124920185879255261006383450189103131982442910540021534076949194803015385380179276174795452630401) (2041302817020007083285685076169915863228187580366953128863130323941209191330996101976034721481525171237087291823846664171697149582454140761962890625) := by simp only [q11EdgeS005G035082F02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082F02LogP5 = N3.frac (8681993820942806509648796996146210512360155624657058617462947828673873017725448870769814094320555619258410844989249) (573134030218348116031309902182165940620824211628414674135592231642405350942624893763312439233916073662326732672361337890625) := by simp only [q11EdgeS005G035082F02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082F02LogY = N3.frac (-311789831457) (1887233424095) := by simp only [q11EdgeS005G035082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1887233424095 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1887233424095 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3561649997021338126569025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-311789831457 : Int) * (-311789831457 : Int) * (3561649997021338126569025 : Int) = (97212898999984466742849 : Int) * 1887233424095 * 1887233424095 := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082F02LogY * q11EdgeS005G035082F02LogY) = N3.frac (97212898999984466742849) (3561649997021338126569025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082F02LogY ^ 2) = (q11EdgeS005G035082F02LogY * q11EdgeS005G035082F02LogY) := pow_two q11EdgeS005G035082F02LogY
  have hBridge10 : (q11EdgeS005G035082F02LogY ^ 2) = N3.frac (97212898999984466742849) (3561649997021338126569025) := hBridge9.trans hBridge8
  have hInt11 : (573134030218348116031309902182165940620824211628414674135592231642405350942624893763312439233916073662326732672361337890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3561649997021338126569025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2041302817020007083285685076169915863228187580366953128863130323941209191330996101976034721481525171237087291823846664171697149582454140761962890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8681993820942806509648796996146210512360155624657058617462947828673873017725448870769814094320555619258410844989249 : Int) * (97212898999984466742849 : Int) * (2041302817020007083285685076169915863228187580366953128863130323941209191330996101976034721481525171237087291823846664171697149582454140761962890625 : Int) = (844001788433802274356426930195086940244367124920185879255261006383450189103131982442910540021534076949194803015385380179276174795452630401 : Int) * 573134030218348116031309902182165940620824211628414674135592231642405350942624893763312439233916073662326732672361337890625 * 3561649997021338126569025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082F02LogP5 * (q11EdgeS005G035082F02LogY ^ 2)) = N3.frac (844001788433802274356426930195086940244367124920185879255261006383450189103131982442910540021534076949194803015385380179276174795452630401) (2041302817020007083285685076169915863228187580366953128863130323941209191330996101976034721481525171237087291823846664171697149582454140761962890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2041302817020007083285685076169915863228187580366953128863130323941209191330996101976034721481525171237087291823846664171697149582454140761962890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2041302817020007083285685076169915863228187580366953128863130323941209191330996101976034721481525171237087291823846664171697149582454140761962890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (844001788433802274356426930195086940244367124920185879255261006383450189103131982442910540021534076949194803015385380179276174795452630401 : Int) * 2041302817020007083285685076169915863228187580366953128863130323941209191330996101976034721481525171237087291823846664171697149582454140761962890625 = (844001788433802274356426930195086940244367124920185879255261006383450189103131982442910540021534076949194803015385380179276174795452630401 : Int) * 2041302817020007083285685076169915863228187580366953128863130323941209191330996101976034721481525171237087291823846664171697149582454140761962890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G035082F02LogP5 * (q11EdgeS005G035082F02LogY ^ 2)) = q11EdgeS005G035082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082F02LogY ^ 2) 5 q11EdgeS005G035082F02LogP5 q11EdgeS005G035082F02LogP6 q11EdgeS005G035082F02LogP5_exact hBridge19
def q11EdgeS005G035082F02LogPositive : QI := ⟨((959854482857 : Rat) / 549755813888), ((1919708966025 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G035082F02LogPositive_exact : logPos q11EdgeS005G035082F02LogArgument q11EdgeS005G035082F02LogK = q11EdgeS005G035082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G035082F02LogArgument q11EdgeS005G035082F02LogK q11EdgeS005G035082F02LogDown q11EdgeS005G035082F02LogUp q11EdgeS005G035082F02LogY q11EdgeS005G035082F02LogH0 q11EdgeS005G035082F02LogP6 q11EdgeS005G035082F02LogPositive
    q11EdgeS005G035082F02LogDown_exact q11EdgeS005G035082F02LogUp_exact q11EdgeS005G035082F02LogY_exact q11EdgeS005G035082F02LogH0_exact q11EdgeS005G035082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082F02LogDown = N3.frac (787721796319) (1099511627776) := by simp only [q11EdgeS005G035082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G035082F02LogUp = N3.frac (24616306135) (34359738368) := by simp only [q11EdgeS005G035082F02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G035082F02LogY = N3.frac (-311789831457) (1887233424095) := by simp only [q11EdgeS005G035082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G035082F02LogH0 = N3.frac (44539538511167714119816290096709680244284115940297782511854421313271985026869239478359089071350013075775636655247713525703068) (44131320326812804934410862468026777427803464295387929908440601836465212022582116819775057821011537671999158415771823017578125) := by simp only [q11EdgeS005G035082F02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G035082F02LogP6 = N3.frac (844001788433802274356426930195086940244367124920185879255261006383450189103131982442910540021534076949194803015385380179276174795452630401) (2041302817020007083285685076169915863228187580366953128863130323941209191330996101976034721481525171237087291823846664171697149582454140761962890625) := by simp only [q11EdgeS005G035082F02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (787721796319 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G035082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1887233424095 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-311789831457 : Int) * 1 < (0 : Int) * 1887233424095 := by decide +kernel
  have hBridge16 : q11EdgeS005G035082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G035082F02LogY) = N3.frac (311789831457) (1887233424095) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-311789831457) (1887233424095))
  have hInt18 : (1887233424095 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (44131320326812804934410862468026777427803464295387929908440601836465212022582116819775057821011537671999158415771823017578125 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (83286102770204204294459523867096297623221988576888039477440216845754787316727808789097374379224213877228056740955393205684300217919921875 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-311789831457 : Int) * (44539538511167714119816290096709680244284115940297782511854421313271985026869239478359089071350013075775636655247713525703068 : Int) * (83286102770204204294459523867096297623221988576888039477440216845754787316727808789097374379224213877228056740955393205684300217919921875 : Int) = (-13886975205569542297677480193056129433625707096647692683761932125785340808727387793335350980480271224350831922286555814763578809147810076 : Int) * 1887233424095 * 44131320326812804934410862468026777427803464295387929908440601836465212022582116819775057821011537671999158415771823017578125 := by decide +kernel
  have hBridge22 : (q11EdgeS005G035082F02LogY * q11EdgeS005G035082F02LogH0) = N3.frac (-13886975205569542297677480193056129433625707096647692683761932125785340808727387793335350980480271224350831922286555814763578809147810076) (83286102770204204294459523867096297623221988576888039477440216845754787316727808789097374379224213877228056740955393205684300217919921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (83286102770204204294459523867096297623221988576888039477440216845754787316727808789097374379224213877228056740955393205684300217919921875 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (83286102770204204294459523867096297623221988576888039477440216845754787316727808789097374379224213877228056740955393205684300217919921875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-13886975205569542297677480193056129433625707096647692683761932125785340808727387793335350980480271224350831922286555814763578809147810076 : Int) * (83286102770204204294459523867096297623221988576888039477440216845754787316727808789097374379224213877228056740955393205684300217919921875 : Int) = (-27773950411139084595354960386112258867251414193295385367523864251570681617454775586670701960960542448701663844573111629527157618295620152 : Int) * 1 * 83286102770204204294459523867096297623221988576888039477440216845754787316727808789097374379224213877228056740955393205684300217919921875 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G035082F02LogY * q11EdgeS005G035082F02LogH0)) = N3.frac (-27773950411139084595354960386112258867251414193295385367523864251570681617454775586670701960960542448701663844573111629527157618295620152) (83286102770204204294459523867096297623221988576888039477440216845754787316727808789097374379224213877228056740955393205684300217919921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1887233424095 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (2041302817020007083285685076169915863228187580366953128863130323941209191330996101976034721481525171237087291823846664171697149582454140761962890625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3852414904979437211910397289397991202588190147616877949966739215851794777630281764039329803052188400196699456803128637598995568593846327603510338407542724609375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (311789831457 : Int) * (844001788433802274356426930195086940244367124920185879255261006383450189103131982442910540021534076949194803015385380179276174795452630401 : Int) * (3852414904979437211910397289397991202588190147616877949966739215851794777630281764039329803052188400196699456803128637598995568593846327603510338407542724609375 : Int) = (263151175365181783123253625710262061228253056272496419870109181860840135574620298796701360397842963002571516384027323063998386983729847082755104324257 : Int) * 1887233424095 * 2041302817020007083285685076169915863228187580366953128863130323941209191330996101976034721481525171237087291823846664171697149582454140761962890625 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G035082F02LogY) * q11EdgeS005G035082F02LogP6) = N3.frac (263151175365181783123253625710262061228253056272496419870109181860840135574620298796701360397842963002571516384027323063998386983729847082755104324257) (3852414904979437211910397289397991202588190147616877949966739215851794777630281764039329803052188400196699456803128637598995568593846327603510338407542724609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1887233424095 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1887233424095 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3561649997021338126569025 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-311789831457 : Int) * (-311789831457 : Int) * (3561649997021338126569025 : Int) = (97212898999984466742849 : Int) * 1887233424095 * 1887233424095 := by decide +kernel
  have hBridge37 : (q11EdgeS005G035082F02LogY * q11EdgeS005G035082F02LogY) = N3.frac (97212898999984466742849) (3561649997021338126569025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G035082F02LogY ^ 2) = (q11EdgeS005G035082F02LogY * q11EdgeS005G035082F02LogY) := pow_two q11EdgeS005G035082F02LogY
  have hBridge39 : (q11EdgeS005G035082F02LogY ^ 2) = N3.frac (97212898999984466742849) (3561649997021338126569025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3561649997021338126569025 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3561649997021338126569025 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3561649997021338126569025 - (97212898999984466742849 : Int) * 1) * (3561649997021338126569025 : Int) = (3464437098021353659826176 : Int) * 1 * 3561649997021338126569025 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G035082F02LogY ^ 2)) = N3.frac (3464437098021353659826176) (3561649997021338126569025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3852414904979437211910397289397991202588190147616877949966739215851794777630281764039329803052188400196699456803128637598995568593846327603510338407542724609375 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3561649997021338126569025 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (3747265768658629577923368383451055687967262477469273934658029005562029590622021411116060253567059602864751949384703637637163817634700312761275829452800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3464437098021353659826176 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (263151175365181783123253625710262061228253056272496419870109181860840135574620298796701360397842963002571516384027323063998386983729847082755104324257 : Int) * 3561649997021338126569025 * (3747265768658629577923368383451055687967262477469273934658029005562029590622021411116060253567059602864751949384703637637163817634700312761275829452800000000000 : Int) = (263151175365181783123253625710262061228253056272496419870109181860840135574620298796701360397842963002571516384027323063998386983729847082755104324257 : Int) * 3852414904979437211910397289397991202588190147616877949966739215851794777630281764039329803052188400196699456803128637598995568593846327603510338407542724609375 * (3464437098021353659826176 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G035082F02LogY) * q11EdgeS005G035082F02LogP6) / ((1 : Rat) - (q11EdgeS005G035082F02LogY ^ 2))) = N3.frac (263151175365181783123253625710262061228253056272496419870109181860840135574620298796701360397842963002571516384027323063998386983729847082755104324257) (3747265768658629577923368383451055687967262477469273934658029005562029590622021411116060253567059602864751949384703637637163817634700312761275829452800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (3747265768658629577923368383451055687967262477469273934658029005562029590622021411116060253567059602864751949384703637637163817634700312761275829452800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (1873632884329314788961684191725527843983631238734636967329014502781014795311010705558030126783529801432375974692351818818581908817350156380637914726400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (263151175365181783123253625710262061228253056272496419870109181860840135574620298796701360397842963002571516384027323063998386983729847082755104324257 : Int) * (1873632884329314788961684191725527843983631238734636967329014502781014795311010705558030126783529801432375974692351818818581908817350156380637914726400000000000 : Int) = (263151175365181783123253625710262061228253056272496419870109181860840135574620298796701360397842963002571516384027323063998386983729847082755104324257 : Int) * 1 * 3747265768658629577923368383451055687967262477469273934658029005562029590622021411116060253567059602864751949384703637637163817634700312761275829452800000000000 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G035082F02LogY) * q11EdgeS005G035082F02LogP6) / ((1 : Rat) - (q11EdgeS005G035082F02LogY ^ 2)))) = N3.frac (263151175365181783123253625710262061228253056272496419870109181860840135574620298796701360397842963002571516384027323063998386983729847082755104324257) (1873632884329314788961684191725527843983631238734636967329014502781014795311010705558030126783529801432375974692351818818581908817350156380637914726400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS005G035082F02LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS005G035082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G035082F02LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G035082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((24616306135 : Int) * 1099511627776 - (787721796319 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G035082F02LogUp - q11EdgeS005G035082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (787721796319 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (787721796319 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (787721796319 : Int) = (1 : Int) * 1099511627776 * (787721796319 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G035082F02LogUp - q11EdgeS005G035082F02LogDown) / q11EdgeS005G035082F02LogDown) = N3.frac (1) (787721796319) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (83286102770204204294459523867096297623221988576888039477440216845754787316727808789097374379224213877228056740955393205684300217919921875 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (1873632884329314788961684191725527843983631238734636967329014502781014795311010705558030126783529801432375974692351818818581908817350156380637914726400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (28853946418671447750009936552573128797347921076513409296866823342827627847789564865593663952466358942058590010262218009806161395787192408261823886786560000000000 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-27773950411139084595354960386112258867251414193295385367523864251570681617454775586670701960960542448701663844573111629527157618295620152 : Int) * 1873632884329314788961684191725527843983631238734636967329014502781014795311010705558030126783529801432375974692351818818581908817350156380637914726400000000000 - (263151175365181783123253625710262061228253056272496419870109181860840135574620298796701360397842963002571516384027323063998386983729847082755104324257 : Int) * 83286102770204204294459523867096297623221988576888039477440216845754787316727808789097374379224213877228056740955393205684300217919921875) * (28853946418671447750009936552573128797347921076513409296866823342827627847789564865593663952466358942058590010262218009806161395787192408261823886786560000000000 : Int) = (-9622110420348095360525458290984337913436114331689494115328218249142599074421607637978057737972666826481185905906354486633751385793231390965616115311662450863433 : Int) * 83286102770204204294459523867096297623221988576888039477440216845754787316727808789097374379224213877228056740955393205684300217919921875 * 1873632884329314788961684191725527843983631238734636967329014502781014795311010705558030126783529801432375974692351818818581908817350156380637914726400000000000 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G035082F02LogY * q11EdgeS005G035082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G035082F02LogY) * q11EdgeS005G035082F02LogP6) / ((1 : Rat) - (q11EdgeS005G035082F02LogY ^ 2))))) = N3.frac (-9622110420348095360525458290984337913436114331689494115328218249142599074421607637978057737972666826481185905906354486633751385793231390965616115311662450863433) (28853946418671447750009936552573128797347921076513409296866823342827627847789564865593663952466358942058590010262218009806161395787192408261823886786560000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G035082F02LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (28853946418671447750009936552573128797347921076513409296866823342827627847789564865593663952466358942058590010262218009806161395787192408261823886786560000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (1408884102474191784668453933231109804558003958814131313323575358536505266005349846952815622679021432717704590344834863760066474403671504309659369472000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-9622110420348095360525458290984337913436114331689494115328218249142599074421607637978057737972666826481185905906354486633751385793231390965616115311662450863433 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 28853946418671447750009936552573128797347921076513409296866823342827627847789564865593663952466358942058590010262218009806161395787192408261823886786560000000000) * (1408884102474191784668453933231109804558003958814131313323575358536505266005349846952815622679021432717704590344834863760066474403671504309659369472000000000000000000000 : Int) = (2459862519728585965268472055592217146426010315591129483016056453057900622458852233927826410160760446677801898903568057139178543699604514239158194874326592634050427300347 : Int) * 28853946418671447750009936552573128797347921076513409296866823342827627847789564865593663952466358942058590010262218009806161395787192408261823886786560000000000 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G035082F02LogY * q11EdgeS005G035082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G035082F02LogY) * q11EdgeS005G035082F02LogP6) / ((1 : Rat) - (q11EdgeS005G035082F02LogY ^ 2))))) + ((q11EdgeS005G035082F02LogK : Rat) * L2.lo)) = N3.frac (2459862519728585965268472055592217146426010315591129483016056453057900622458852233927826410160760446677801898903568057139178543699604514239158194874326592634050427300347) (1408884102474191784668453933231109804558003958814131313323575358536505266005349846952815622679021432717704590344834863760066474403671504309659369472000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (83286102770204204294459523867096297623221988576888039477440216845754787316727808789097374379224213877228056740955393205684300217919921875 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1873632884329314788961684191725527843983631238734636967329014502781014795311010705558030126783529801432375974692351818818581908817350156380637914726400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (144269732093357238750049682762865643986739605382567046484334116714138139238947824327968319762331794710292950051311090049030806978935962041309119433932800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-27773950411139084595354960386112258867251414193295385367523864251570681617454775586670701960960542448701663844573111629527157618295620152 : Int) * 1873632884329314788961684191725527843983631238734636967329014502781014795311010705558030126783529801432375974692351818818581908817350156380637914726400000000000 + (263151175365181783123253625710262061228253056272496419870109181860840135574620298796701360397842963002571516384027323063998386983729847082755104324257 : Int) * 83286102770204204294459523867096297623221988576888039477440216845754787316727808789097374379224213877228056740955393205684300217919921875) * (144269732093357238750049682762865643986739605382567046484334116714138139238947824327968319762331794710292950051311090049030806978935962041309119433932800000000000 : Int) = (-48110552061215195796389296853940631207800214229296499910676642585716181365538657311398762675171324631138113227135758910028549177110405359333684125814026188381587 : Int) * 83286102770204204294459523867096297623221988576888039477440216845754787316727808789097374379224213877228056740955393205684300217919921875 * 1873632884329314788961684191725527843983631238734636967329014502781014795311010705558030126783529801432375974692351818818581908817350156380637914726400000000000 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G035082F02LogY * q11EdgeS005G035082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G035082F02LogY) * q11EdgeS005G035082F02LogP6) / ((1 : Rat) - (q11EdgeS005G035082F02LogY ^ 2))))) = N3.frac (-48110552061215195796389296853940631207800214229296499910676642585716181365538657311398762675171324631138113227135758910028549177110405359333684125814026188381587) (144269732093357238750049682762865643986739605382567046484334116714138139238947824327968319762331794710292950051311090049030806978935962041309119433932800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (144269732093357238750049682762865643986739605382567046484334116714138139238947824327968319762331794710292950051311090049030806978935962041309119433932800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (787721796319 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (144269732093357238750049682762865643986739605382567046484334116714138139238947824327968319762331794710292950051311090049030806978935962041309119433932800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-48110552061215195796389296853940631207800214229296499910676642585716181365538657311398762675171324631138113227135758910028549177110405359333684125814026188381587 : Int) * 787721796319 + (1 : Int) * 144269732093357238750049682762865643986739605382567046484334116714138139238947824327968319762331794710292950051311090049030806978935962041309119433932800000000000) * (144269732093357238750049682762865643986739605382567046484334116714138139238947824327968319762331794710292950051311090049030806978935962041309119433932800000000000 : Int) = (-48110552061032047719533323958869191126389700284323996373480702893679490083031052786362842530540072363967176241303308932256498869212429207916538916162826188381587 : Int) * 144269732093357238750049682762865643986739605382567046484334116714138139238947824327968319762331794710292950051311090049030806978935962041309119433932800000000000 * 787721796319 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G035082F02LogY * q11EdgeS005G035082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G035082F02LogY) * q11EdgeS005G035082F02LogP6) / ((1 : Rat) - (q11EdgeS005G035082F02LogY ^ 2))))) + ((q11EdgeS005G035082F02LogUp - q11EdgeS005G035082F02LogDown) / q11EdgeS005G035082F02LogDown)) = N3.frac (-48110552061032047719533323958869191126389700284323996373480702893679490083031052786362842530540072363967176241303308932256498869212429207916538916162826188381587) (144269732093357238750049682762865643986739605382567046484334116714138139238947824327968319762331794710292950051311090049030806978935962041309119433932800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G035082F02LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (144269732093357238750049682762865643986739605382567046484334116714138139238947824327968319762331794710292950051311090049030806978935962041309119433932800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (1408884102474191784668453933231109804558003958814131313323575358536505266005349846952815622679021432717704590344834863760066474403671504309659369472000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-48110552061032047719533323958869191126389700284323996373480702893679490083031052786362842530540072363967176241303308932256498869212429207916538916162826188381587 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 144269732093357238750049682762865643986739605382567046484334116714138139238947824327968319762331794710292950051311090049030806978935962041309119433932800000000000) * (1408884102474191784668453933231109804558003958814131313323575358536505266005349846952815622679021432717704590344834863760066474403671504309659369472000000000000000000000 : Int) = (2459862520126129218037288234228277401865864030653747365194968632434670216487465395584758642358417724426070045851961210313427927585421516358871418324837275759631534315013 : Int) * 144269732093357238750049682762865643986739605382567046484334116714138139238947824327968319762331794710292950051311090049030806978935962041309119433932800000000000 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G035082F02LogY * q11EdgeS005G035082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G035082F02LogY) * q11EdgeS005G035082F02LogP6) / ((1 : Rat) - (q11EdgeS005G035082F02LogY ^ 2))))) + ((q11EdgeS005G035082F02LogUp - q11EdgeS005G035082F02LogDown) / q11EdgeS005G035082F02LogDown)) + ((q11EdgeS005G035082F02LogK : Rat) * L2.hi)) = N3.frac (2459862520126129218037288234228277401865864030653747365194968632434670216487465395584758642358417724426070045851961210313427927585421516358871418324837275759631534315013) (1408884102474191784668453933231109804558003958814131313323575358536505266005349846952815622679021432717704590344834863760066474403671504309659369472000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1408884102474191784668453933231109804558003958814131313323575358536505266005349846952815622679021432717704590344834863760066474403671504309659369472000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (1919708965714 : Int) * 1408884102474191784668453933231109804558003958814131313323575358536505266005349846952815622679021432717704590344834863760066474403671504309659369472000000000000000000000 ≤ (2459862519728585965268472055592217146426010315591129483016056453057900622458852233927826410160760446677801898903568057139178543699604514239158194874326592634050427300347 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (2459862519728585965268472055592217146426010315591129483016056453057900622458852233927826410160760446677801898903568057139178543699604514239158194874326592634050427300347 : Int) * 1099511627776 < ((1919708965714 : Int)+1) * 1408884102474191784668453933231109804558003958814131313323575358536505266005349846952815622679021432717704590344834863760066474403671504309659369472000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G035082F02LogY * q11EdgeS005G035082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G035082F02LogY) * q11EdgeS005G035082F02LogP6) / ((1 : Rat) - (q11EdgeS005G035082F02LogY ^ 2))))) + ((q11EdgeS005G035082F02LogK : Rat) * L2.lo))) = N3.frac (1919708965714) 1099511627776 := root129_rdn_cert (1919708965714 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1408884102474191784668453933231109804558003958814131313323575358536505266005349846952815622679021432717704590344834863760066474403671504309659369472000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((1919708966025 : Int)-1) * 1408884102474191784668453933231109804558003958814131313323575358536505266005349846952815622679021432717704590344834863760066474403671504309659369472000000000000000000000 < (2459862520126129218037288234228277401865864030653747365194968632434670216487465395584758642358417724426070045851961210313427927585421516358871418324837275759631534315013 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (2459862520126129218037288234228277401865864030653747365194968632434670216487465395584758642358417724426070045851961210313427927585421516358871418324837275759631534315013 : Int) * 1099511627776 ≤ (1919708966025 : Int) * 1408884102474191784668453933231109804558003958814131313323575358536505266005349846952815622679021432717704590344834863760066474403671504309659369472000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G035082F02LogY * q11EdgeS005G035082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G035082F02LogY) * q11EdgeS005G035082F02LogP6) / ((1 : Rat) - (q11EdgeS005G035082F02LogY ^ 2))))) + ((q11EdgeS005G035082F02LogUp - q11EdgeS005G035082F02LogDown) / q11EdgeS005G035082F02LogDown)) + ((q11EdgeS005G035082F02LogK : Rat) * L2.hi))) = N3.frac (1919708966025) 1099511627776 := root129_rup_cert (1919708966025 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G035082F02LogPositive.lo = N3.frac (959854482857) (549755813888) := by simp only [q11EdgeS005G035082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G035082F02LogPositive.hi = N3.frac (1919708966025) (1099511627776) := by simp only [q11EdgeS005G035082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (1919708965714 : Int) * 549755813888 = (959854482857 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G035082F02LogY * q11EdgeS005G035082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G035082F02LogY) * q11EdgeS005G035082F02LogP6) / ((1 : Rat) - (q11EdgeS005G035082F02LogY ^ 2))))) + ((q11EdgeS005G035082F02LogK : Rat) * L2.lo))) = q11EdgeS005G035082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (1919708966025 : Int) * 1099511627776 = (1919708966025 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G035082F02LogY * q11EdgeS005G035082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G035082F02LogY) * q11EdgeS005G035082F02LogP6) / ((1 : Rat) - (q11EdgeS005G035082F02LogY ^ 2))))) + ((q11EdgeS005G035082F02LogUp - q11EdgeS005G035082F02LogDown) / q11EdgeS005G035082F02LogDown)) + ((q11EdgeS005G035082F02LogK : Rat) * L2.hi))) = q11EdgeS005G035082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G035082F02LogValue : QI := ⟨((959854482857 : Rat) / 549755813888), ((1919708966025 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G035082F02LogValue_exact : logI q11EdgeS005G035082F02LogArgument = q11EdgeS005G035082F02LogValue := by
  refine q11LogI082_exact q11EdgeS005G035082F02LogArgument q11EdgeS005G035082F02LogK q11EdgeS005G035082F02LogPositive q11EdgeS005G035082F02LogValue q11EdgeS005G035082F02LogK_exact q11EdgeS005G035082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082F02LogArgument = N3.frac (379215998068671499979404087956915280366361) (66164285611861082016257581382184025000000) := by simp only [q11EdgeS005G035082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (66164285611861082016257581382184025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 66164285611861082016257581382184025000000 < (379215998068671499979404087956915280366361 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G035082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G035082F02LogPositive.lo = N3.frac (959854482857) (549755813888) := by simp only [q11EdgeS005G035082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G035082F02LogPositive.hi = N3.frac (1919708966025) (1099511627776) := by simp only [q11EdgeS005G035082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G035082F02LogValue.lo = N3.frac (959854482857) (549755813888) := by simp only [q11EdgeS005G035082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G035082F02LogValue.hi = N3.frac (1919708966025) (1099511627776) := by simp only [q11EdgeS005G035082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (959854482857 : Int) * 549755813888 = (959854482857 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G035082F02LogPositive.lo = q11EdgeS005G035082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1919708966025 : Int) * 1099511627776 = (1919708966025 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G035082F02LogPositive.hi = q11EdgeS005G035082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G035082F02AtanMagnitude : Rat := ((612414784384482363269 : Rat) / 64530070013750000000)
def q11EdgeS005G035082F02AtanReduced : Rat := ((64530070013750000000 : Rat) / 612414784384482363269)
def q11EdgeS005G035082F02AtanRatio : Rat := ((64530070013750000000 : Rat) / 612414784384482363269)
def q11EdgeS005G035082F02AtanDown : Rat := ((115855404099 : Rat) / 1099511627776)
def q11EdgeS005G035082F02AtanUp : Rat := ((28963851025 : Rat) / 274877906944)
def q11EdgeS005G035082F02AtanIndex : Nat := 0
theorem q11EdgeS005G035082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G035082F02AtanArgument = q11EdgeS005G035082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS005G035082F02AtanArgument = N3.frac (612414784384482363269) (64530070013750000000) := by simp only [q11EdgeS005G035082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (64530070013750000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 64530070013750000000 ≤ (612414784384482363269 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G035082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G035082F02AtanMagnitude = N3.frac (612414784384482363269) (64530070013750000000) := by simp only [q11EdgeS005G035082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (64530070013750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (64530070013750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (612414784384482363269 : Int) * 64530070013750000000 = (612414784384482363269 : Int) * 64530070013750000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G035082F02AtanArgument = q11EdgeS005G035082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G035082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS005G035082F02AtanMagnitude = q11EdgeS005G035082F02AtanReduced := by
  have hBridge1 : q11EdgeS005G035082F02AtanMagnitude = N3.frac (612414784384482363269) (64530070013750000000) := by simp only [q11EdgeS005G035082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (64530070013750000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 64530070013750000000 < (612414784384482363269 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G035082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (64530070013750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (612414784384482363269 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (612414784384482363269 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 64530070013750000000 * (612414784384482363269 : Int) = (64530070013750000000 : Int) * 1 * (612414784384482363269 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G035082F02AtanMagnitude) = N3.frac (64530070013750000000) (612414784384482363269) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G035082F02AtanReduced = N3.frac (64530070013750000000) (612414784384482363269) := by simp only [q11EdgeS005G035082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (612414784384482363269 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (612414784384482363269 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (64530070013750000000 : Int) * 612414784384482363269 = (64530070013750000000 : Int) * 612414784384482363269 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G035082F02AtanMagnitude) = q11EdgeS005G035082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G035082F02AtanIndex_exact : atIdx q11EdgeS005G035082F02AtanReduced = q11EdgeS005G035082F02AtanIndex := by
  have hBridge1 : q11EdgeS005G035082F02AtanReduced = N3.frac (64530070013750000000) (612414784384482363269) := by simp only [q11EdgeS005G035082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (612414784384482363269 : Int) := by decide +kernel
  have hInt11 : 0 < (8 : Int) := by decide +kernel
  have hInt12 : (64530070013750000000 : Int) * 8 < (1 : Int) * 612414784384482363269 := by decide +kernel
  have hBridge13 : q11EdgeS005G035082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS005G035082F02AtanIndex]
theorem q11EdgeS005G035082F02AtanRatio_exact : (q11EdgeS005G035082F02AtanReduced - (q11EdgeS005G035082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS005G035082F02AtanReduced * ((q11EdgeS005G035082F02AtanIndex : Rat) / 4)) = q11EdgeS005G035082F02AtanRatio := by
  have hBridge1 : q11EdgeS005G035082F02AtanReduced = N3.frac (64530070013750000000) (612414784384482363269) := by simp only [q11EdgeS005G035082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS005G035082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G035082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS005G035082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G035082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (612414784384482363269 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (612414784384482363269 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((64530070013750000000 : Int) * 1 - (0 : Int) * 612414784384482363269) * (612414784384482363269 : Int) = (64530070013750000000 : Int) * 612414784384482363269 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeS005G035082F02AtanReduced - ((q11EdgeS005G035082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (64530070013750000000) (612414784384482363269) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (612414784384482363269 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (64530070013750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 612414784384482363269 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeS005G035082F02AtanReduced * ((q11EdgeS005G035082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G035082F02AtanReduced * ((q11EdgeS005G035082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (612414784384482363269 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (612414784384482363269 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (64530070013750000000 : Int) * 1 * (612414784384482363269 : Int) = (64530070013750000000 : Int) * 612414784384482363269 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G035082F02AtanReduced - ((q11EdgeS005G035082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G035082F02AtanReduced * ((q11EdgeS005G035082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (64530070013750000000) (612414784384482363269) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G035082F02AtanRatio = N3.frac (64530070013750000000) (612414784384482363269) := by simp only [q11EdgeS005G035082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (612414784384482363269 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (612414784384482363269 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (64530070013750000000 : Int) * 612414784384482363269 = (64530070013750000000 : Int) * 612414784384482363269 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G035082F02AtanReduced - ((q11EdgeS005G035082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G035082F02AtanReduced * ((q11EdgeS005G035082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G035082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G035082F02AtanDown_exact : rdn q11EdgeS005G035082F02AtanRatio = q11EdgeS005G035082F02AtanDown := by
  have hBridge1 : q11EdgeS005G035082F02AtanRatio = N3.frac (64530070013750000000) (612414784384482363269) := by simp only [q11EdgeS005G035082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (612414784384482363269 : Nat) := by decide +kernel
  have hInt3 : (115855404099 : Int) * 612414784384482363269 ≤ (64530070013750000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (64530070013750000000 : Int) * 1099511627776 < ((115855404099 : Int)+1) * 612414784384482363269 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G035082F02AtanRatio) = N3.frac (115855404099) 1099511627776 := root129_rdn_cert (115855404099 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G035082F02AtanDown = N3.frac (115855404099) (1099511627776) := by simp only [q11EdgeS005G035082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (115855404099 : Int) * 1099511627776 = (115855404099 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G035082F02AtanRatio) = q11EdgeS005G035082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G035082F02AtanUp_exact : rup q11EdgeS005G035082F02AtanRatio = q11EdgeS005G035082F02AtanUp := by
  have hBridge1 : q11EdgeS005G035082F02AtanRatio = N3.frac (64530070013750000000) (612414784384482363269) := by simp only [q11EdgeS005G035082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (612414784384482363269 : Nat) := by decide +kernel
  have hInt3 : ((115855404100 : Int)-1) * 612414784384482363269 < (64530070013750000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (64530070013750000000 : Int) * 1099511627776 ≤ (115855404100 : Int) * 612414784384482363269 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G035082F02AtanRatio) = N3.frac (115855404100) 1099511627776 := root129_rup_cert (115855404100 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G035082F02AtanUp = N3.frac (28963851025) (274877906944) := by simp only [q11EdgeS005G035082F02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (115855404100 : Int) * 274877906944 = (28963851025 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G035082F02AtanRatio) = q11EdgeS005G035082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G035082F02AtanH0 : Rat := ((990511174573262719344291249186567175486602328327628194012253432717077185531013112108804937531475018174484468475793896175717 : Rat) / (385 * 2 ^ 400))
def q11EdgeS005G035082F02AtanH1 : Rat := ((816919811674659213995027323900231149273989431767172004019373287761670592185612017920707212862449929 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS005G035082F02AtanH2 : Rat := ((134977523221224669325000451756015608991738596107749599890084834310981758677 : Rat) / (385 * 2 ^ 240))
def q11EdgeS005G035082F02AtanH3 : Rat := ((15938950065340550212547551476070044676787773525815 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G035082F02AtanH4 : Rat := ((13177381743830437647751727 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G035082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G035082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G035082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G035082F02AtanP1 : Rat := ((13422474658942586001801 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G035082F02AtanP2 : Rat := ((180162825969955890409207398088907194775243601 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G035082F02AtanP3 : Rat := ((2418230966065216166199601643203618175946590441251703080682399725401 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G035082F02AtanP4 : Rat := ((32458643861480612623840851040712594930337503560608531632337526845523499063733828891447201 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G035082F02AtanP5 : Rat := ((435675324694365848643094292044299967468472911658583272494359424696288312475508543890034725020790535235282409001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G035082F02AtanP6 : Rat := ((5847841005236708661179611609252719896462883419804828972557584912313865967313215615207526782451082641186233609496841255387360204610801 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G035082F02AtanH6_exact : hsum (-q11EdgeS005G035082F02AtanDown ^ 2) 6 0 = q11EdgeS005G035082F02AtanH6 := by
  have hBridge1 : q11EdgeS005G035082F02AtanDown = N3.frac (115855404099) (1099511627776) := by simp only [q11EdgeS005G035082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (115855404099 : Int) * (115855404099 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13422474658942586001801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G035082F02AtanDown * q11EdgeS005G035082F02AtanDown) = N3.frac (13422474658942586001801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082F02AtanDown ^ 2) = (q11EdgeS005G035082F02AtanDown * q11EdgeS005G035082F02AtanDown) := pow_two q11EdgeS005G035082F02AtanDown
  have hBridge8 : (q11EdgeS005G035082F02AtanDown ^ 2) = N3.frac (13422474658942586001801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082F02AtanDown ^ 2)) = N3.frac (-13422474658942586001801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13422474658942586001801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082F02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G035082F02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G035082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G035082F02AtanH5_exact : hsum (-q11EdgeS005G035082F02AtanDown ^ 2) 5 1 = q11EdgeS005G035082F02AtanH5 := by
  have hBridge1 : q11EdgeS005G035082F02AtanDown = N3.frac (115855404099) (1099511627776) := by simp only [q11EdgeS005G035082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (115855404099 : Int) * (115855404099 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13422474658942586001801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G035082F02AtanDown * q11EdgeS005G035082F02AtanDown) = N3.frac (13422474658942586001801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082F02AtanDown ^ 2) = (q11EdgeS005G035082F02AtanDown * q11EdgeS005G035082F02AtanDown) := pow_two q11EdgeS005G035082F02AtanDown
  have hBridge8 : (q11EdgeS005G035082F02AtanDown ^ 2) = N3.frac (13422474658942586001801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082F02AtanDown ^ 2)) = N3.frac (-13422474658942586001801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13422474658942586001801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082F02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G035082F02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G035082F02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G035082F02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-13422474658942586001801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G035082F02AtanDown ^ 2)) * q11EdgeS005G035082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G035082F02AtanDown ^ 2)) * q11EdgeS005G035082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G035082F02AtanDown ^ 2)) * q11EdgeS005G035082F02AtanH6)) = q11EdgeS005G035082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G035082F02AtanDown ^ 2) 5 0 q11EdgeS005G035082F02AtanH6 q11EdgeS005G035082F02AtanH5 q11EdgeS005G035082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9670b2c3b9f36322 : q11EdgeS005G035082F02AtanH4 = N3.frac (13177381743830437647751727) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G035082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082F02AtanH4_exact : hsum (-q11EdgeS005G035082F02AtanDown ^ 2) 4 2 = q11EdgeS005G035082F02AtanH4 := by
  have hBridge1 : q11EdgeS005G035082F02AtanDown = N3.frac (115855404099) (1099511627776) := by simp only [q11EdgeS005G035082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (115855404099 : Int) * (115855404099 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13422474658942586001801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G035082F02AtanDown * q11EdgeS005G035082F02AtanDown) = N3.frac (13422474658942586001801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082F02AtanDown ^ 2) = (q11EdgeS005G035082F02AtanDown * q11EdgeS005G035082F02AtanDown) := pow_two q11EdgeS005G035082F02AtanDown
  have hBridge8 : (q11EdgeS005G035082F02AtanDown ^ 2) = N3.frac (13422474658942586001801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082F02AtanDown ^ 2)) = N3.frac (-13422474658942586001801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13422474658942586001801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082F02AtanH4 = N3.frac (13177381743830437647751727) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9670b2c3b9f36322
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G035082F02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G035082F02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-13422474658942586001801 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-13422474658942586001801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G035082F02AtanDown ^ 2)) * q11EdgeS005G035082F02AtanH5) = N3.frac (-13422474658942586001801) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-13422474658942586001801 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13177381743830437647751727 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G035082F02AtanDown ^ 2)) * q11EdgeS005G035082F02AtanH5)) = N3.frac (13177381743830437647751727) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13177381743830437647751727 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13177381743830437647751727 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G035082F02AtanDown ^ 2)) * q11EdgeS005G035082F02AtanH5)) = q11EdgeS005G035082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G035082F02AtanDown ^ 2) 4 1 q11EdgeS005G035082F02AtanH5 q11EdgeS005G035082F02AtanH4 q11EdgeS005G035082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a0d81100fa2b4daf : q11EdgeS005G035082F02AtanH3 = N3.frac (15938950065340550212547551476070044676787773525815) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G035082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082F02AtanH3_exact : hsum (-q11EdgeS005G035082F02AtanDown ^ 2) 3 3 = q11EdgeS005G035082F02AtanH3 := by
  have hBridge1 : q11EdgeS005G035082F02AtanDown = N3.frac (115855404099) (1099511627776) := by simp only [q11EdgeS005G035082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (115855404099 : Int) * (115855404099 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13422474658942586001801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G035082F02AtanDown * q11EdgeS005G035082F02AtanDown) = N3.frac (13422474658942586001801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082F02AtanDown ^ 2) = (q11EdgeS005G035082F02AtanDown * q11EdgeS005G035082F02AtanDown) := pow_two q11EdgeS005G035082F02AtanDown
  have hBridge8 : (q11EdgeS005G035082F02AtanDown ^ 2) = N3.frac (13422474658942586001801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082F02AtanDown ^ 2)) = N3.frac (-13422474658942586001801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13422474658942586001801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082F02AtanH3 = N3.frac (15938950065340550212547551476070044676787773525815) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a0d81100fa2b4daf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G035082F02AtanH4 = N3.frac (13177381743830437647751727) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9670b2c3b9f36322
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-13422474658942586001801 : Int) * (13177381743830437647751727 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-19652563614197412527568811972724077061069206703 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G035082F02AtanDown ^ 2)) * q11EdgeS005G035082F02AtanH4) = N3.frac (-19652563614197412527568811972724077061069206703) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-19652563614197412527568811972724077061069206703 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15938950065340550212547551476070044676787773525815 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G035082F02AtanDown ^ 2)) * q11EdgeS005G035082F02AtanH4)) = N3.frac (15938950065340550212547551476070044676787773525815) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15938950065340550212547551476070044676787773525815 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15938950065340550212547551476070044676787773525815 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G035082F02AtanDown ^ 2)) * q11EdgeS005G035082F02AtanH4)) = q11EdgeS005G035082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G035082F02AtanDown ^ 2) 3 2 q11EdgeS005G035082F02AtanH4 q11EdgeS005G035082F02AtanH3 q11EdgeS005G035082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d844ea5be96e1bca : q11EdgeS005G035082F02AtanH2 = N3.frac (134977523221224669325000451756015608991738596107749599890084834310981758677) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G035082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082F02AtanH2_exact : hsum (-q11EdgeS005G035082F02AtanDown ^ 2) 2 4 = q11EdgeS005G035082F02AtanH2 := by
  have hBridge1 : q11EdgeS005G035082F02AtanDown = N3.frac (115855404099) (1099511627776) := by simp only [q11EdgeS005G035082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (115855404099 : Int) * (115855404099 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13422474658942586001801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G035082F02AtanDown * q11EdgeS005G035082F02AtanDown) = N3.frac (13422474658942586001801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082F02AtanDown ^ 2) = (q11EdgeS005G035082F02AtanDown * q11EdgeS005G035082F02AtanDown) := pow_two q11EdgeS005G035082F02AtanDown
  have hBridge8 : (q11EdgeS005G035082F02AtanDown ^ 2) = N3.frac (13422474658942586001801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082F02AtanDown ^ 2)) = N3.frac (-13422474658942586001801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13422474658942586001801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082F02AtanH2 = N3.frac (134977523221224669325000451756015608991738596107749599890084834310981758677) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d844ea5be96e1bca
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G035082F02AtanH3 = N3.frac (15938950065340550212547551476070044676787773525815) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a0d81100fa2b4daf
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-13422474658942586001801 : Int) * (15938950065340550212547551476070044676787773525815 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-213940153342184810582691160237823345395532790334611977055768637709992815 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G035082F02AtanDown ^ 2)) * q11EdgeS005G035082F02AtanH3) = N3.frac (-213940153342184810582691160237823345395532790334611977055768637709992815) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-213940153342184810582691160237823345395532790334611977055768637709992815 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (134977523221224669325000451756015608991738596107749599890084834310981758677 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G035082F02AtanDown ^ 2)) * q11EdgeS005G035082F02AtanH3)) = N3.frac (134977523221224669325000451756015608991738596107749599890084834310981758677) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (134977523221224669325000451756015608991738596107749599890084834310981758677 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (134977523221224669325000451756015608991738596107749599890084834310981758677 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G035082F02AtanDown ^ 2)) * q11EdgeS005G035082F02AtanH3)) = q11EdgeS005G035082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G035082F02AtanDown ^ 2) 2 3 q11EdgeS005G035082F02AtanH3 q11EdgeS005G035082F02AtanH2 q11EdgeS005G035082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c91e4e7b9d70c47b : q11EdgeS005G035082F02AtanH1 = N3.frac (816919811674659213995027323900231149273989431767172004019373287761670592185612017920707212862449929) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G035082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082F02AtanH1_exact : hsum (-q11EdgeS005G035082F02AtanDown ^ 2) 1 5 = q11EdgeS005G035082F02AtanH1 := by
  have hBridge1 : q11EdgeS005G035082F02AtanDown = N3.frac (115855404099) (1099511627776) := by simp only [q11EdgeS005G035082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (115855404099 : Int) * (115855404099 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13422474658942586001801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G035082F02AtanDown * q11EdgeS005G035082F02AtanDown) = N3.frac (13422474658942586001801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082F02AtanDown ^ 2) = (q11EdgeS005G035082F02AtanDown * q11EdgeS005G035082F02AtanDown) := pow_two q11EdgeS005G035082F02AtanDown
  have hBridge8 : (q11EdgeS005G035082F02AtanDown ^ 2) = N3.frac (13422474658942586001801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082F02AtanDown ^ 2)) = N3.frac (-13422474658942586001801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13422474658942586001801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082F02AtanH1 = N3.frac (816919811674659213995027323900231149273989431767172004019373287761670592185612017920707212862449929) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c91e4e7b9d70c47b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G035082F02AtanH2 = N3.frac (134977523221224669325000451756015608991738596107749599890084834310981758677) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d844ea5be96e1bca
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-13422474658942586001801 : Int) * (134977523221224669325000451756015608991738596107749599890084834310981758677 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-1811732384963722575685344325015471616017269780046437470079243749961334079978197946044396869377277 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G035082F02AtanDown ^ 2)) * q11EdgeS005G035082F02AtanH2) = N3.frac (-1811732384963722575685344325015471616017269780046437470079243749961334079978197946044396869377277) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-1811732384963722575685344325015471616017269780046437470079243749961334079978197946044396869377277 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (816919811674659213995027323900231149273989431767172004019373287761670592185612017920707212862449929 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G035082F02AtanDown ^ 2)) * q11EdgeS005G035082F02AtanH2)) = N3.frac (816919811674659213995027323900231149273989431767172004019373287761670592185612017920707212862449929) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (816919811674659213995027323900231149273989431767172004019373287761670592185612017920707212862449929 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (816919811674659213995027323900231149273989431767172004019373287761670592185612017920707212862449929 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G035082F02AtanDown ^ 2)) * q11EdgeS005G035082F02AtanH2)) = q11EdgeS005G035082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G035082F02AtanDown ^ 2) 1 4 q11EdgeS005G035082F02AtanH2 q11EdgeS005G035082F02AtanH1 q11EdgeS005G035082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_77e6019e322e478f : q11EdgeS005G035082F02AtanH0 = N3.frac (990511174573262719344291249186567175486602328327628194012253432717077185531013112108804937531475018174484468475793896175717) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G035082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082F02AtanH0_exact : hsum (-q11EdgeS005G035082F02AtanDown ^ 2) 0 6 = q11EdgeS005G035082F02AtanH0 := by
  have hBridge1 : q11EdgeS005G035082F02AtanDown = N3.frac (115855404099) (1099511627776) := by simp only [q11EdgeS005G035082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (115855404099 : Int) * (115855404099 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13422474658942586001801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G035082F02AtanDown * q11EdgeS005G035082F02AtanDown) = N3.frac (13422474658942586001801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082F02AtanDown ^ 2) = (q11EdgeS005G035082F02AtanDown * q11EdgeS005G035082F02AtanDown) := pow_two q11EdgeS005G035082F02AtanDown
  have hBridge8 : (q11EdgeS005G035082F02AtanDown ^ 2) = N3.frac (13422474658942586001801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082F02AtanDown ^ 2)) = N3.frac (-13422474658942586001801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13422474658942586001801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082F02AtanH0 = N3.frac (990511174573262719344291249186567175486602328327628194012253432717077185531013112108804937531475018174484468475793896175717) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_77e6019e322e478f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G035082F02AtanH1 = N3.frac (816919811674659213995027323900231149273989431767172004019373287761670592185612017920707212862449929) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c91e4e7b9d70c47b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-13422474658942586001801 : Int) * (816919811674659213995027323900231149273989431767172004019373287761670592185612017920707212862449929 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-3655028490197087673237632034592396130334401911622858427550419551072148945470747823608523481378046928338252733713888774043 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G035082F02AtanDown ^ 2)) * q11EdgeS005G035082F02AtanH1) = N3.frac (-3655028490197087673237632034592396130334401911622858427550419551072148945470747823608523481378046928338252733713888774043) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-3655028490197087673237632034592396130334401911622858427550419551072148945470747823608523481378046928338252733713888774043 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (990511174573262719344291249186567175486602328327628194012253432717077185531013112108804937531475018174484468475793896175717 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G035082F02AtanDown ^ 2)) * q11EdgeS005G035082F02AtanH1)) = N3.frac (990511174573262719344291249186567175486602328327628194012253432717077185531013112108804937531475018174484468475793896175717) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (990511174573262719344291249186567175486602328327628194012253432717077185531013112108804937531475018174484468475793896175717 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (990511174573262719344291249186567175486602328327628194012253432717077185531013112108804937531475018174484468475793896175717 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G035082F02AtanDown ^ 2)) * q11EdgeS005G035082F02AtanH1)) = q11EdgeS005G035082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G035082F02AtanDown ^ 2) 0 5 q11EdgeS005G035082F02AtanH1 q11EdgeS005G035082F02AtanH0 q11EdgeS005G035082F02AtanH1_exact hBridge33
theorem q11EdgeS005G035082F02AtanP0_exact : (q11EdgeS005G035082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G035082F02AtanP0 := by
  have hBridge1 : q11EdgeS005G035082F02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G035082F02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G035082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0a43d306fab4663a : q11EdgeS005G035082F02AtanP1 = N3.frac (13422474658942586001801) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G035082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082F02AtanP1_exact : (q11EdgeS005G035082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G035082F02AtanP1 := by
  have hBridge1 : q11EdgeS005G035082F02AtanP1 = N3.frac (13422474658942586001801) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0a43d306fab4663a
  have hBridge2 : q11EdgeS005G035082F02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G035082F02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082F02AtanDown = N3.frac (115855404099) (1099511627776) := by simp only [q11EdgeS005G035082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (115855404099 : Int) * (115855404099 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13422474658942586001801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G035082F02AtanDown * q11EdgeS005G035082F02AtanDown) = N3.frac (13422474658942586001801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082F02AtanDown ^ 2) = (q11EdgeS005G035082F02AtanDown * q11EdgeS005G035082F02AtanDown) := pow_two q11EdgeS005G035082F02AtanDown
  have hBridge10 : (q11EdgeS005G035082F02AtanDown ^ 2) = N3.frac (13422474658942586001801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (13422474658942586001801 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13422474658942586001801 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G035082F02AtanP0 * (q11EdgeS005G035082F02AtanDown ^ 2)) = N3.frac (13422474658942586001801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13422474658942586001801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (13422474658942586001801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082F02AtanP0 * (q11EdgeS005G035082F02AtanDown ^ 2)) = q11EdgeS005G035082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082F02AtanDown ^ 2) 0 q11EdgeS005G035082F02AtanP0 q11EdgeS005G035082F02AtanP1 q11EdgeS005G035082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ceb5e94a8817e122 : q11EdgeS005G035082F02AtanP2 = N3.frac (180162825969955890409207398088907194775243601) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G035082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082F02AtanP2_exact : (q11EdgeS005G035082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G035082F02AtanP2 := by
  have hBridge1 : q11EdgeS005G035082F02AtanP2 = N3.frac (180162825969955890409207398088907194775243601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ceb5e94a8817e122
  have hBridge2 : q11EdgeS005G035082F02AtanP1 = N3.frac (13422474658942586001801) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0a43d306fab4663a
  have hBridge3 : q11EdgeS005G035082F02AtanDown = N3.frac (115855404099) (1099511627776) := by simp only [q11EdgeS005G035082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (115855404099 : Int) * (115855404099 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13422474658942586001801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G035082F02AtanDown * q11EdgeS005G035082F02AtanDown) = N3.frac (13422474658942586001801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082F02AtanDown ^ 2) = (q11EdgeS005G035082F02AtanDown * q11EdgeS005G035082F02AtanDown) := pow_two q11EdgeS005G035082F02AtanDown
  have hBridge10 : (q11EdgeS005G035082F02AtanDown ^ 2) = N3.frac (13422474658942586001801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13422474658942586001801 : Int) * (13422474658942586001801 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (180162825969955890409207398088907194775243601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G035082F02AtanP1 * (q11EdgeS005G035082F02AtanDown ^ 2)) = N3.frac (180162825969955890409207398088907194775243601) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (180162825969955890409207398088907194775243601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (180162825969955890409207398088907194775243601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082F02AtanP1 * (q11EdgeS005G035082F02AtanDown ^ 2)) = q11EdgeS005G035082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082F02AtanDown ^ 2) 1 q11EdgeS005G035082F02AtanP1 q11EdgeS005G035082F02AtanP2 q11EdgeS005G035082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5128a53439d28603 : q11EdgeS005G035082F02AtanP3 = N3.frac (2418230966065216166199601643203618175946590441251703080682399725401) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G035082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082F02AtanP3_exact : (q11EdgeS005G035082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G035082F02AtanP3 := by
  have hBridge1 : q11EdgeS005G035082F02AtanP3 = N3.frac (2418230966065216166199601643203618175946590441251703080682399725401) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5128a53439d28603
  have hBridge2 : q11EdgeS005G035082F02AtanP2 = N3.frac (180162825969955890409207398088907194775243601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ceb5e94a8817e122
  have hBridge3 : q11EdgeS005G035082F02AtanDown = N3.frac (115855404099) (1099511627776) := by simp only [q11EdgeS005G035082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (115855404099 : Int) * (115855404099 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13422474658942586001801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G035082F02AtanDown * q11EdgeS005G035082F02AtanDown) = N3.frac (13422474658942586001801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082F02AtanDown ^ 2) = (q11EdgeS005G035082F02AtanDown * q11EdgeS005G035082F02AtanDown) := pow_two q11EdgeS005G035082F02AtanDown
  have hBridge10 : (q11EdgeS005G035082F02AtanDown ^ 2) = N3.frac (13422474658942586001801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (180162825969955890409207398088907194775243601 : Int) * (13422474658942586001801 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2418230966065216166199601643203618175946590441251703080682399725401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G035082F02AtanP2 * (q11EdgeS005G035082F02AtanDown ^ 2)) = N3.frac (2418230966065216166199601643203618175946590441251703080682399725401) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2418230966065216166199601643203618175946590441251703080682399725401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2418230966065216166199601643203618175946590441251703080682399725401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082F02AtanP2 * (q11EdgeS005G035082F02AtanDown ^ 2)) = q11EdgeS005G035082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082F02AtanDown ^ 2) 2 q11EdgeS005G035082F02AtanP2 q11EdgeS005G035082F02AtanP3 q11EdgeS005G035082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_22fde771bef91f57 : q11EdgeS005G035082F02AtanP4 = N3.frac (32458643861480612623840851040712594930337503560608531632337526845523499063733828891447201) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G035082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082F02AtanP4_exact : (q11EdgeS005G035082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G035082F02AtanP4 := by
  have hBridge1 : q11EdgeS005G035082F02AtanP4 = N3.frac (32458643861480612623840851040712594930337503560608531632337526845523499063733828891447201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_22fde771bef91f57
  have hBridge2 : q11EdgeS005G035082F02AtanP3 = N3.frac (2418230966065216166199601643203618175946590441251703080682399725401) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5128a53439d28603
  have hBridge3 : q11EdgeS005G035082F02AtanDown = N3.frac (115855404099) (1099511627776) := by simp only [q11EdgeS005G035082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (115855404099 : Int) * (115855404099 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13422474658942586001801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G035082F02AtanDown * q11EdgeS005G035082F02AtanDown) = N3.frac (13422474658942586001801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082F02AtanDown ^ 2) = (q11EdgeS005G035082F02AtanDown * q11EdgeS005G035082F02AtanDown) := pow_two q11EdgeS005G035082F02AtanDown
  have hBridge10 : (q11EdgeS005G035082F02AtanDown ^ 2) = N3.frac (13422474658942586001801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2418230966065216166199601643203618175946590441251703080682399725401 : Int) * (13422474658942586001801 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (32458643861480612623840851040712594930337503560608531632337526845523499063733828891447201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G035082F02AtanP3 * (q11EdgeS005G035082F02AtanDown ^ 2)) = N3.frac (32458643861480612623840851040712594930337503560608531632337526845523499063733828891447201) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (32458643861480612623840851040712594930337503560608531632337526845523499063733828891447201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (32458643861480612623840851040712594930337503560608531632337526845523499063733828891447201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082F02AtanP3 * (q11EdgeS005G035082F02AtanDown ^ 2)) = q11EdgeS005G035082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082F02AtanDown ^ 2) 3 q11EdgeS005G035082F02AtanP3 q11EdgeS005G035082F02AtanP4 q11EdgeS005G035082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a5af98e5747f3400 : q11EdgeS005G035082F02AtanP5 = N3.frac (435675324694365848643094292044299967468472911658583272494359424696288312475508543890034725020790535235282409001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G035082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082F02AtanP5_exact : (q11EdgeS005G035082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G035082F02AtanP5 := by
  have hBridge1 : q11EdgeS005G035082F02AtanP5 = N3.frac (435675324694365848643094292044299967468472911658583272494359424696288312475508543890034725020790535235282409001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a5af98e5747f3400
  have hBridge2 : q11EdgeS005G035082F02AtanP4 = N3.frac (32458643861480612623840851040712594930337503560608531632337526845523499063733828891447201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_22fde771bef91f57
  have hBridge3 : q11EdgeS005G035082F02AtanDown = N3.frac (115855404099) (1099511627776) := by simp only [q11EdgeS005G035082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (115855404099 : Int) * (115855404099 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13422474658942586001801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G035082F02AtanDown * q11EdgeS005G035082F02AtanDown) = N3.frac (13422474658942586001801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082F02AtanDown ^ 2) = (q11EdgeS005G035082F02AtanDown * q11EdgeS005G035082F02AtanDown) := pow_two q11EdgeS005G035082F02AtanDown
  have hBridge10 : (q11EdgeS005G035082F02AtanDown ^ 2) = N3.frac (13422474658942586001801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (32458643861480612623840851040712594930337503560608531632337526845523499063733828891447201 : Int) * (13422474658942586001801 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (435675324694365848643094292044299967468472911658583272494359424696288312475508543890034725020790535235282409001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G035082F02AtanP4 * (q11EdgeS005G035082F02AtanDown ^ 2)) = N3.frac (435675324694365848643094292044299967468472911658583272494359424696288312475508543890034725020790535235282409001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (435675324694365848643094292044299967468472911658583272494359424696288312475508543890034725020790535235282409001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (435675324694365848643094292044299967468472911658583272494359424696288312475508543890034725020790535235282409001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082F02AtanP4 * (q11EdgeS005G035082F02AtanDown ^ 2)) = q11EdgeS005G035082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082F02AtanDown ^ 2) 4 q11EdgeS005G035082F02AtanP4 q11EdgeS005G035082F02AtanP5 q11EdgeS005G035082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_437a7bc5a8132d9d : q11EdgeS005G035082F02AtanP6 = N3.frac (5847841005236708661179611609252719896462883419804828972557584912313865967313215615207526782451082641186233609496841255387360204610801) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G035082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082F02AtanP6_exact : (q11EdgeS005G035082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G035082F02AtanP6 := by
  have hBridge1 : q11EdgeS005G035082F02AtanP6 = N3.frac (5847841005236708661179611609252719896462883419804828972557584912313865967313215615207526782451082641186233609496841255387360204610801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_437a7bc5a8132d9d
  have hBridge2 : q11EdgeS005G035082F02AtanP5 = N3.frac (435675324694365848643094292044299967468472911658583272494359424696288312475508543890034725020790535235282409001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a5af98e5747f3400
  have hBridge3 : q11EdgeS005G035082F02AtanDown = N3.frac (115855404099) (1099511627776) := by simp only [q11EdgeS005G035082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (115855404099 : Int) * (115855404099 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13422474658942586001801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G035082F02AtanDown * q11EdgeS005G035082F02AtanDown) = N3.frac (13422474658942586001801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082F02AtanDown ^ 2) = (q11EdgeS005G035082F02AtanDown * q11EdgeS005G035082F02AtanDown) := pow_two q11EdgeS005G035082F02AtanDown
  have hBridge10 : (q11EdgeS005G035082F02AtanDown ^ 2) = N3.frac (13422474658942586001801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (435675324694365848643094292044299967468472911658583272494359424696288312475508543890034725020790535235282409001 : Int) * (13422474658942586001801 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (5847841005236708661179611609252719896462883419804828972557584912313865967313215615207526782451082641186233609496841255387360204610801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G035082F02AtanP5 * (q11EdgeS005G035082F02AtanDown ^ 2)) = N3.frac (5847841005236708661179611609252719896462883419804828972557584912313865967313215615207526782451082641186233609496841255387360204610801) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5847841005236708661179611609252719896462883419804828972557584912313865967313215615207526782451082641186233609496841255387360204610801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (5847841005236708661179611609252719896462883419804828972557584912313865967313215615207526782451082641186233609496841255387360204610801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082F02AtanP5 * (q11EdgeS005G035082F02AtanDown ^ 2)) = q11EdgeS005G035082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082F02AtanDown ^ 2) 5 q11EdgeS005G035082F02AtanP5 q11EdgeS005G035082F02AtanP6 q11EdgeS005G035082F02AtanP5_exact hBridge19
def q11EdgeS005G035082F02AtanSeries : QI := ⟨((1803510525382429209483289371320234517634944218990623790029061917604512786750027843797747568920166635761890818336611391490913968721059349369268983545529873146989 : Rat) / (5005 * 2 ^ 520)), ((1803510525398575239044352581406258478596356597425180588628604384165214843658756823236068772861579066184671566941909225274145544237585423437051004281601661918099 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS005G035082F02AtanShifted : QI := ⟨((1803510525382429209483289371320234517634944218990623790029061917604512786750027843797747568920166635761890818336611391490913968721059349369268983545529873146989 : Rat) / (5005 * 2 ^ 520)), ((1803510525398575239044352581406258478596356597425180588628604384165214843658756823236068772861579066184671566941909225274145544237585423437051004281601661918099 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS005G035082F02AtanPositive : QI := ⟨((480297943950302893611132690189508976865058814252616485862689448361383498420153651325930694890338811236620780716997920218098312378270406947247258100569124178227525142946343673 : Rat) / (95462799072265625 * 2 ^ 520)), ((480297943950610854686857463421175698495539073426640356926506020088253943020140246545950613580518170706510693820274636143360477364171514321514292814522490329594995550985295111 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS005G035082F02AtanValue : QI := ⟨((805839680863 : Rat) / 549755813888), ((25182490027 : Rat) / 17179869184)⟩
private theorem root158SharedFracBridge_a7547f940bd27f66 : q11EdgeS005G035082F02AtanSeries.lo = N3.frac (1803510525382429209483289371320234517634944218990623790029061917604512786750027843797747568920166635761890818336611391490913968721059349369268983545529873146989) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G035082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c40abe2c15810559 : q11EdgeS005G035082F02AtanSeries.hi = N3.frac (1803510525398575239044352581406258478596356597425180588628604384165214843658756823236068772861579066184671566941909225274145544237585423437051004281601661918099) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G035082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082F02AtanSeries_exact : atser q11EdgeS005G035082F02AtanRatio = q11EdgeS005G035082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G035082F02AtanRatio q11EdgeS005G035082F02AtanDown q11EdgeS005G035082F02AtanUp q11EdgeS005G035082F02AtanH0 q11EdgeS005G035082F02AtanP6 q11EdgeS005G035082F02AtanSeries
    q11EdgeS005G035082F02AtanDown_exact q11EdgeS005G035082F02AtanUp_exact q11EdgeS005G035082F02AtanH0_exact q11EdgeS005G035082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082F02AtanDown = N3.frac (115855404099) (1099511627776) := by simp only [q11EdgeS005G035082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G035082F02AtanUp = N3.frac (28963851025) (274877906944) := by simp only [q11EdgeS005G035082F02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G035082F02AtanH0 = N3.frac (990511174573262719344291249186567175486602328327628194012253432717077185531013112108804937531475018174484468475793896175717) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_77e6019e322e478f
  have hBridge7 : q11EdgeS005G035082F02AtanP6 = N3.frac (5847841005236708661179611609252719896462883419804828972557584912313865967313215615207526782451082641186233609496841255387360204610801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_437a7bc5a8132d9d
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (115855404099 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G035082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (115855404099 : Int) * (990511174573262719344291249186567175486602328327628194012253432717077185531013112108804937531475018174484468475793896175717 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (114756072394760486230524486983259245158609359708911639283515193605036884867869120000233186093675489762128267386262328441275343746063983 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G035082F02AtanDown * q11EdgeS005G035082F02AtanH0) = N3.frac (114756072394760486230524486983259245158609359708911639283515193605036884867869120000233186093675489762128267386262328441275343746063983) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (115855404099 : Int) * (5847841005236708661179611609252719896462883419804828972557584912313865967313215615207526782451082641186233609496841255387360204610801 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (677503982768401257089697177009845551019564799356215520327241981563628422763996120402984905127235441094675315544071907706957077282055672875073299 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G035082F02AtanDown * q11EdgeS005G035082F02AtanP6) = N3.frac (677503982768401257089697177009845551019564799356215520327241981563628422763996120402984905127235441094675315544071907706957077282055672875073299) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (677503982768401257089697177009845551019564799356215520327241981563628422763996120402984905127235441094675315544071907706957077282055672875073299 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (677503982768401257089697177009845551019564799356215520327241981563628422763996120402984905127235441094675315544071907706957077282055672875073299 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G035082F02AtanDown * q11EdgeS005G035082F02AtanP6) / (13 : Rat)) = N3.frac (677503982768401257089697177009845551019564799356215520327241981563628422763996120402984905127235441094675315544071907706957077282055672875073299) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((114756072394760486230524486983259245158609359708911639283515193605036884867869120000233186093675489762128267386262328441275343746063983 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (677503982768401257089697177009845551019564799356215520327241981563628422763996120402984905127235441094675315544071907706957077282055672875073299 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1803510525382429209483289371320234517634944218990623790029061917604512786750027843797747568920166635761890818336611391490913968721059349369268983545529873146989 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G035082F02AtanDown * q11EdgeS005G035082F02AtanH0) - ((q11EdgeS005G035082F02AtanDown * q11EdgeS005G035082F02AtanP6) / (13 : Rat))) = N3.frac (1803510525382429209483289371320234517634944218990623790029061917604512786750027843797747568920166635761890818336611391490913968721059349369268983545529873146989) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((114756072394760486230524486983259245158609359708911639283515193605036884867869120000233186093675489762128267386262328441275343746063983 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (677503982768401257089697177009845551019564799356215520327241981563628422763996120402984905127235441094675315544071907706957077282055672875073299 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1803510525382950887550021040288193584461241800064908854924566203555164763075831837683275845932876934138838789626254291483882904089993706318776166413643679587219 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G035082F02AtanDown * q11EdgeS005G035082F02AtanH0) + ((q11EdgeS005G035082F02AtanDown * q11EdgeS005G035082F02AtanP6) / (13 : Rat))) = N3.frac (1803510525382950887550021040288193584461241800064908854924566203555164763075831837683275845932876934138838789626254291483882904089993706318776166413643679587219) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((28963851025 : Int) * 1099511627776 - (115855404099 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G035082F02AtanUp - q11EdgeS005G035082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1803510525382950887550021040288193584461241800064908854924566203555164763075831837683275845932876934138838789626254291483882904089993706318776166413643679587219 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1803510525398575239044352581406258478596356597425180588628604384165214843658756823236068772861579066184671566941909225274145544237585423437051004281601661918099 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G035082F02AtanDown * q11EdgeS005G035082F02AtanH0) + ((q11EdgeS005G035082F02AtanDown * q11EdgeS005G035082F02AtanP6) / (13 : Rat))) + (q11EdgeS005G035082F02AtanUp - q11EdgeS005G035082F02AtanDown)) = N3.frac (1803510525398575239044352581406258478596356597425180588628604384165214843658756823236068772861579066184671566941909225274145544237585423437051004281601661918099) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G035082F02AtanSeries.lo = N3.frac (1803510525382429209483289371320234517634944218990623790029061917604512786750027843797747568920166635761890818336611391490913968721059349369268983545529873146989) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a7547f940bd27f66
  have hBridge52 : q11EdgeS005G035082F02AtanSeries.hi = N3.frac (1803510525398575239044352581406258478596356597425180588628604384165214843658756823236068772861579066184671566941909225274145544237585423437051004281601661918099) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c40abe2c15810559
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1803510525382429209483289371320234517634944218990623790029061917604512786750027843797747568920166635761890818336611391490913968721059349369268983545529873146989 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1803510525382429209483289371320234517634944218990623790029061917604512786750027843797747568920166635761890818336611391490913968721059349369268983545529873146989 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G035082F02AtanDown * q11EdgeS005G035082F02AtanH0) - ((q11EdgeS005G035082F02AtanDown * q11EdgeS005G035082F02AtanP6) / (13 : Rat))) = q11EdgeS005G035082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1803510525398575239044352581406258478596356597425180588628604384165214843658756823236068772861579066184671566941909225274145544237585423437051004281601661918099 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1803510525398575239044352581406258478596356597425180588628604384165214843658756823236068772861579066184671566941909225274145544237585423437051004281601661918099 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G035082F02AtanDown * q11EdgeS005G035082F02AtanH0) + ((q11EdgeS005G035082F02AtanDown * q11EdgeS005G035082F02AtanP6) / (13 : Rat))) + (q11EdgeS005G035082F02AtanUp - q11EdgeS005G035082F02AtanDown)) = q11EdgeS005G035082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_cf00c01a28e7ecf2 : q11EdgeS005G035082F02AtanShifted.lo = N3.frac (1803510525382429209483289371320234517634944218990623790029061917604512786750027843797747568920166635761890818336611391490913968721059349369268983545529873146989) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G035082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_94ec1a3f81a89afa : q11EdgeS005G035082F02AtanShifted.hi = N3.frac (1803510525398575239044352581406258478596356597425180588628604384165214843658756823236068772861579066184671566941909225274145544237585423437051004281601661918099) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G035082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082F02AtanShifted_exact : atanS q11EdgeS005G035082F02AtanReduced = q11EdgeS005G035082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G035082F02AtanReduced q11EdgeS005G035082F02AtanRatio q11EdgeS005G035082F02AtanIndex q11EdgeS005G035082F02AtanSeries q11EdgeS005G035082F02AtanShifted
    q11EdgeS005G035082F02AtanIndex_exact q11EdgeS005G035082F02AtanRatio_exact q11EdgeS005G035082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082F02AtanSeries.lo = N3.frac (1803510525382429209483289371320234517634944218990623790029061917604512786750027843797747568920166635761890818336611391490913968721059349369268983545529873146989) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a7547f940bd27f66
  have hBridge5 : q11EdgeS005G035082F02AtanSeries.hi = N3.frac (1803510525398575239044352581406258478596356597425180588628604384165214843658756823236068772861579066184671566941909225274145544237585423437051004281601661918099) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c40abe2c15810559
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1803510525382429209483289371320234517634944218990623790029061917604512786750027843797747568920166635761890818336611391490913968721059349369268983545529873146989 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1803510525382429209483289371320234517634944218990623790029061917604512786750027843797747568920166635761890818336611391490913968721059349369268983545529873146989 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS005G035082F02AtanSeries.lo) = N3.frac (1803510525382429209483289371320234517634944218990623790029061917604512786750027843797747568920166635761890818336611391490913968721059349369268983545529873146989) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1803510525398575239044352581406258478596356597425180588628604384165214843658756823236068772861579066184671566941909225274145544237585423437051004281601661918099 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1803510525398575239044352581406258478596356597425180588628604384165214843658756823236068772861579066184671566941909225274145544237585423437051004281601661918099 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS005G035082F02AtanSeries.hi) = N3.frac (1803510525398575239044352581406258478596356597425180588628604384165214843658756823236068772861579066184671566941909225274145544237585423437051004281601661918099) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS005G035082F02AtanShifted.lo = N3.frac (1803510525382429209483289371320234517634944218990623790029061917604512786750027843797747568920166635761890818336611391490913968721059349369268983545529873146989) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cf00c01a28e7ecf2
  have hBridge17 : q11EdgeS005G035082F02AtanShifted.hi = N3.frac (1803510525398575239044352581406258478596356597425180588628604384165214843658756823236068772861579066184671566941909225274145544237585423437051004281601661918099) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_94ec1a3f81a89afa
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (1803510525382429209483289371320234517634944218990623790029061917604512786750027843797747568920166635761890818336611391490913968721059349369268983545529873146989 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1803510525382429209483289371320234517634944218990623790029061917604512786750027843797747568920166635761890818336611391490913968721059349369268983545529873146989 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS005G035082F02AtanSeries.lo) = q11EdgeS005G035082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (1803510525398575239044352581406258478596356597425180588628604384165214843658756823236068772861579066184671566941909225274145544237585423437051004281601661918099 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1803510525398575239044352581406258478596356597425180588628604384165214843658756823236068772861579066184671566941909225274145544237585423437051004281601661918099 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS005G035082F02AtanSeries.hi) = q11EdgeS005G035082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS005G035082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_b73f16297cf8faf7 : q11EdgeS005G035082F02AtanPositive.lo = N3.frac (480297943950302893611132690189508976865058814252616485862689448361383498420153651325930694890338811236620780716997920218098312378270406947247258100569124178227525142946343673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G035082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3527280ebd856875 : q11EdgeS005G035082F02AtanPositive.hi = N3.frac (480297943950610854686857463421175698495539073426640356926506020088253943020140246545950613580518170706510693820274636143360477364171514321514292814522490329594995550985295111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G035082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082F02AtanPositive_exact : atanP q11EdgeS005G035082F02AtanMagnitude = q11EdgeS005G035082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G035082F02AtanMagnitude q11EdgeS005G035082F02AtanReduced q11EdgeS005G035082F02AtanShifted q11EdgeS005G035082F02AtanPositive
    q11EdgeS005G035082F02AtanReduced_exact q11EdgeS005G035082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082F02AtanMagnitude = N3.frac (612414784384482363269) (64530070013750000000) := by simp only [q11EdgeS005G035082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (64530070013750000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 64530070013750000000 < (612414784384482363269 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G035082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G035082F02AtanShifted.lo = N3.frac (1803510525382429209483289371320234517634944218990623790029061917604512786750027843797747568920166635761890818336611391490913968721059349369268983545529873146989) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cf00c01a28e7ecf2
  have hBridge24 : q11EdgeS005G035082F02AtanShifted.hi = N3.frac (1803510525398575239044352581406258478596356597425180588628604384165214843658756823236068772861579066184671566941909225274145544237585423437051004281601661918099) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_94ec1a3f81a89afa
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1803510525398575239044352581406258478596356597425180588628604384165214843658756823236068772861579066184671566941909225274145544237585423437051004281601661918099 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (480297943950302893611132690189508976865058814252616485862689448361383498420153651325930694890338811236620780716997920218098312378270406947247258100569124178227525142946343673 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G035082F02AtanShifted.hi) = N3.frac (480297943950302893611132690189508976865058814252616485862689448361383498420153651325930694890338811236620780716997920218098312378270406947247258100569124178227525142946343673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1803510525382429209483289371320234517634944218990623790029061917604512786750027843797747568920166635761890818336611391490913968721059349369268983545529873146989 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (480297943950610854686857463421175698495539073426640356926506020088253943020140246545950613580518170706510693820274636143360477364171514321514292814522490329594995550985295111 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G035082F02AtanShifted.lo) = N3.frac (480297943950610854686857463421175698495539073426640356926506020088253943020140246545950613580518170706510693820274636143360477364171514321514292814522490329594995550985295111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G035082F02AtanPositive.lo = N3.frac (480297943950302893611132690189508976865058814252616485862689448361383498420153651325930694890338811236620780716997920218098312378270406947247258100569124178227525142946343673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b73f16297cf8faf7
  have hBridge46 : q11EdgeS005G035082F02AtanPositive.hi = N3.frac (480297943950610854686857463421175698495539073426640356926506020088253943020140246545950613580518170706510693820274636143360477364171514321514292814522490329594995550985295111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3527280ebd856875
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (480297943950302893611132690189508976865058814252616485862689448361383498420153651325930694890338811236620780716997920218098312378270406947247258100569124178227525142946343673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (480297943950302893611132690189508976865058814252616485862689448361383498420153651325930694890338811236620780716997920218098312378270406947247258100569124178227525142946343673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G035082F02AtanShifted.hi) = q11EdgeS005G035082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (480297943950610854686857463421175698495539073426640356926506020088253943020140246545950613580518170706510693820274636143360477364171514321514292814522490329594995550985295111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (480297943950610854686857463421175698495539073426640356926506020088253943020140246545950613580518170706510693820274636143360477364171514321514292814522490329594995550985295111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G035082F02AtanShifted.lo) = q11EdgeS005G035082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G035082F02AtanValue_exact : atanI q11EdgeS005G035082F02AtanArgument = q11EdgeS005G035082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G035082F02AtanArgument q11EdgeS005G035082F02AtanMagnitude q11EdgeS005G035082F02AtanPositive q11EdgeS005G035082F02AtanValue
    q11EdgeS005G035082F02AtanMagnitude_exact q11EdgeS005G035082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082F02AtanArgument = N3.frac (612414784384482363269) (64530070013750000000) := by simp only [q11EdgeS005G035082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (64530070013750000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 64530070013750000000 ≤ (612414784384482363269 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G035082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G035082F02AtanPositive.lo = N3.frac (480297943950302893611132690189508976865058814252616485862689448361383498420153651325930694890338811236620780716997920218098312378270406947247258100569124178227525142946343673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b73f16297cf8faf7
  have hBridge10 : q11EdgeS005G035082F02AtanPositive.hi = N3.frac (480297943950610854686857463421175698495539073426640356926506020088253943020140246545950613580518170706510693820274636143360477364171514321514292814522490329594995550985295111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3527280ebd856875
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1611679361726 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (480297943950302893611132690189508976865058814252616485862689448361383498420153651325930694890338811236620780716997920218098312378270406947247258100569124178227525142946343673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 308446020063211803968029755644955635616474719226678486570556343870575199680106983607854051369330027833510750981020058487614686713482638443767038037464610808901416527748661248 rfl
  have hInt13 : (480297943950302893611132690189508976865058814252616485862689448361383498420153651325930694890338811236620780716997920218098312378270406947247258100569124178227525142946343673 : Int) * 1099511627776 < ((1611679361726 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 19220379787191997220290533007487039520411149582232298856721122075847793340000939335961284872492978297293006100148704620407960666760489400871147574231926791098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS005G035082F02AtanPositive.lo) = N3.frac (1611679361726) 1099511627776 := root129_rdn_cert (1611679361726 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1611679361728 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (480297943950610854686857463421175698495539073426640356926506020088253943020140246545950613580518170706510693820274636143360477364171514321514292814522490329594995550985295111 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 319386403874601417698058516451331501544932579675471255638460698320242704804120722846312071263205837409680520244396278573590698574544103834693009670355869887319828135344603135 rfl
  have hInt17 : (480297943950610854686857463421175698495539073426640356926506020088253943020140246545950613580518170706510693820274636143360477364171514321514292814522490329594995550985295111 : Int) * 1099511627776 ≤ (1611679361728 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8279995975802383490261772201111173591953289133439529788816767626180288215987200097503264978617168721123236836772484534431948805699024009945175941340667712680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS005G035082F02AtanPositive.hi) = N3.frac (1611679361728) 1099511627776 := root129_rup_cert (1611679361728 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G035082F02AtanValue.lo = N3.frac (805839680863) (549755813888) := by simp only [q11EdgeS005G035082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G035082F02AtanValue.hi = N3.frac (25182490027) (17179869184) := by simp only [q11EdgeS005G035082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1611679361726 : Int) * 549755813888 = (805839680863 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G035082F02AtanPositive.lo) = q11EdgeS005G035082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1611679361728 : Int) * 17179869184 = (25182490027 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G035082F02AtanPositive.hi) = q11EdgeS005G035082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G035082F02 : EV := ⟨⟨((71819378739 : Rat) / 1099511627776), ((71819379111 : Rat) / 1099511627776)⟩, ⟨((959854482857 : Rat) / 1099511627776), ((1919708966025 : Rat) / 2199023255552)⟩, ⟨((805839680863 : Rat) / 549755813888), ((25182490027 : Rat) / 17179869184)⟩⟩
theorem q11EdgeS005G035082F02AtU_exact : edge q11EdgeS005G035082F02U q11EdgeS005G035082Y = q11EdgeS005G035082F02 := by
  refine q11Edge082_exact q11EdgeS005G035082F02U q11EdgeS005G035082Y q11EdgeS005G035082F02LogArgument q11EdgeS005G035082F02AtanArgument q11EdgeS005G035082F02LogValue q11EdgeS005G035082F02AtanValue q11EdgeS005G035082F02
    q11EdgeS005G035082F02LogArgument_exact q11EdgeS005G035082F02AtanArgument_exact q11EdgeS005G035082F02LogValue_exact q11EdgeS005G035082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082F02U = N3.frac (612414784384482363269) (257224193286442405000) := by simp only [q11EdgeS005G035082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 257224193286442405000 ≤ (612414784384482363269 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G035082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (51444838657288481 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 51444838657288481 ≤ (12906014002750000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G035082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G035082F02LogValue.lo = N3.frac (959854482857) (549755813888) := by simp only [q11EdgeS005G035082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G035082F02LogValue.hi = N3.frac (1919708966025) (1099511627776) := by simp only [q11EdgeS005G035082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (959854482857 : Int) * (1099511627776 : Int) = (959854482857 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082F02LogValue.lo) = N3.frac (959854482857) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (1919708966025 : Int) * (2199023255552 : Int) = (1919708966025 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082F02LogValue.hi) = N3.frac (1919708966025) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G035082F02AtanValue.lo = N3.frac (805839680863) (549755813888) := by simp only [q11EdgeS005G035082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G035082F02AtanValue.hi = N3.frac (25182490027) (17179869184) := by simp only [q11EdgeS005G035082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((959854482857 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-139657144919 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082F02LogValue.lo) - (1 : Rat)) = N3.frac (-139657144919) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (282820991463744739753622241280000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (612414784384482363269 : Int) * (-139657144919 : Int) * (282820991463744739753622241280000 : Int) = (-85528100293321791621858335580211 : Int) * 257224193286442405000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G035082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082F02LogValue.lo) - (1 : Rat))) = N3.frac (-85528100293321791621858335580211) (282820991463744739753622241280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1767631196648404623460139008 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (12906014002750000 : Int) * (805839680863 : Int) * (1767631196648404623460139008 : Int) = (650011137824341825273328125 : Int) * 51444838657288481 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G035082Y * q11EdgeS005G035082F02AtanValue.lo) = N3.frac (650011137824341825273328125) (1767631196648404623460139008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (282820991463744739753622241280000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1767631196648404623460139008 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (282820991463744739753622241280000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-85528100293321791621858335580211 : Int) * 1767631196648404623460139008 + (650011137824341825273328125 : Int) * 282820991463744739753622241280000) * (282820991463744739753622241280000 : Int) = (18473681758572900421874164419789 : Int) * 282820991463744739753622241280000 * 1767631196648404623460139008 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G035082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G035082Y * q11EdgeS005G035082F02AtanValue.lo)) = N3.frac (18473681758572900421874164419789) (282820991463744739753622241280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((1919708966025 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-279314289527 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082F02LogValue.hi) - (1 : Rat)) = N3.frac (-279314289527) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (565641982927489479507244482560000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (612414784384482363269 : Int) * (-279314289527 : Int) * (565641982927489479507244482560000 : Int) = (-171056200396182585300142656183763 : Int) * 257224193286442405000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G035082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082F02LogValue.hi) - (1 : Rat))) = N3.frac (-171056200396182585300142656183763) (565641982927489479507244482560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (55238474895262644483129344 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (12906014002750000 : Int) * (25182490027 : Int) * (55238474895262644483129344 : Int) = (20312848057035889098390625 : Int) * 51444838657288481 * 17179869184 := by decide +kernel
  have hBridge72 : (q11EdgeS005G035082Y * q11EdgeS005G035082F02AtanValue.hi) = N3.frac (20312848057035889098390625) (55238474895262644483129344) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (565641982927489479507244482560000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (55238474895262644483129344 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (565641982927489479507244482560000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-171056200396182585300142656183763 : Int) * 55238474895262644483129344 + (20312848057035889098390625 : Int) * 565641982927489479507244482560000) * (565641982927489479507244482560000 : Int) = (36947363707864919067377343816237 : Int) * 565641982927489479507244482560000 * 55238474895262644483129344 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G035082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G035082Y * q11EdgeS005G035082F02AtanValue.hi)) = N3.frac (36947363707864919067377343816237) (565641982927489479507244482560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (282820991463744739753622241280000 : Nat) := by decide +kernel
  have hInt79 : (71819378739 : Int) * 282820991463744739753622241280000 ≤ (18473681758572900421874164419789 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (18473681758572900421874164419789 : Int) * 1099511627776 < ((71819378739 : Int)+1) * 282820991463744739753622241280000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G035082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G035082Y * q11EdgeS005G035082F02AtanValue.lo))) = N3.frac (71819378739) 1099511627776 := root129_rdn_cert (71819378739 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (565641982927489479507244482560000 : Nat) := by decide +kernel
  have hInt83 : ((71819379111 : Int)-1) * 565641982927489479507244482560000 < (36947363707864919067377343816237 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (36947363707864919067377343816237 : Int) * 1099511627776 ≤ (71819379111 : Int) * 565641982927489479507244482560000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G035082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G035082Y * q11EdgeS005G035082F02AtanValue.hi))) = N3.frac (71819379111) 1099511627776 := root129_rup_cert (71819379111 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G035082F02.g.lo = N3.frac (71819378739) (1099511627776) := by simp only [q11EdgeS005G035082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (71819378739 : Int) * 1099511627776 = (71819378739 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G035082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G035082Y * q11EdgeS005G035082F02AtanValue.lo))) = q11EdgeS005G035082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G035082F02.g.hi = N3.frac (71819379111) (1099511627776) := by simp only [q11EdgeS005G035082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (71819379111 : Int) * 1099511627776 = (71819379111 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G035082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G035082Y * q11EdgeS005G035082F02AtanValue.hi))) = q11EdgeS005G035082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G035082F02.l.lo = N3.frac (959854482857) (1099511627776) := by simp only [q11EdgeS005G035082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (959854482857 : Int) * 1099511627776 = (959854482857 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082F02LogValue.lo) = q11EdgeS005G035082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G035082F02.l.hi = N3.frac (1919708966025) (2199023255552) := by simp only [q11EdgeS005G035082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1919708966025 : Int) * 2199023255552 = (1919708966025 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082F02LogValue.hi) = q11EdgeS005G035082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G035082F02.a.lo = N3.frac (805839680863) (549755813888) := by simp only [q11EdgeS005G035082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (805839680863 : Int) * 549755813888 = (805839680863 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G035082F02AtanValue.lo = q11EdgeS005G035082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G035082F02.a.hi = N3.frac (25182490027) (17179869184) := by simp only [q11EdgeS005G035082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (25182490027 : Int) * 17179869184 = (25182490027 : Int) * 17179869184 := by decide +kernel
  have hBridge115 : q11EdgeS005G035082F02AtanValue.hi = q11EdgeS005G035082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G035082F02_exact : edge (q11EdgeS005G035082X + frequencyEdge 2) q11EdgeS005G035082Y = q11EdgeS005G035082F02 := by
  rw [q11EdgeS005G035082F02U_exact]
  exact q11EdgeS005G035082F02AtU_exact

end Li2Lean.P0.Q11Data
end
