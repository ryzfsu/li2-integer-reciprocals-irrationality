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

def q11EdgeS005G035082P04U : Rat := ((-223563843796455452981 : Rat) / 257224193286442405000)
def q11EdgeS005G035082P04LogArgument : Rat := ((54144922189025410253006683049169901786361 : Rat) / 66164285611861082016257581382184025000000)
def q11EdgeS005G035082P04AtanArgument : Rat := ((-223563843796455452981 : Rat) / 64530070013750000000)
theorem q11EdgeS005G035082P04U_exact : q11EdgeS005G035082X - pinnedEdge 4 = q11EdgeS005G035082P04U := by
  have hBridge1 : q11EdgeS005G035082X = N3.frac (-30645698831623649231) (257224193286442405000) := by simp only [q11EdgeS005G035082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-30645698831623649231 : Int) * 32 - (24 : Int) * 257224193286442405000) * (257224193286442405000 : Int) = (-223563843796455452981 : Int) * 257224193286442405000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G035082X - pinnedEdge 4) = N3.frac (-223563843796455452981) (257224193286442405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G035082P04U = N3.frac (-223563843796455452981) (257224193286442405000) := by simp only [q11EdgeS005G035082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-223563843796455452981 : Int) * 257224193286442405000 = (-223563843796455452981 : Int) * 257224193286442405000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G035082X - pinnedEdge 4) = q11EdgeS005G035082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G035082P04LogArgument_exact : q11EdgeS005G035082P04U ^ 2 + q11EdgeS005G035082Y ^ 2 = q11EdgeS005G035082P04LogArgument := by
  have hBridge1 : q11EdgeS005G035082P04U = N3.frac (-223563843796455452981) (257224193286442405000) := by simp only [q11EdgeS005G035082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (66164285611861082016257581382184025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-223563843796455452981 : Int) * (-223563843796455452981 : Int) * (66164285611861082016257581382184025000000 : Int) = (49980792253045933327817620549169901786361 : Int) * 257224193286442405000 * 257224193286442405000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082P04U * q11EdgeS005G035082P04U) = N3.frac (49980792253045933327817620549169901786361) (66164285611861082016257581382184025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P04U ^ 2) = (q11EdgeS005G035082P04U * q11EdgeS005G035082P04U) := pow_two q11EdgeS005G035082P04U
  have hBridge8 : (q11EdgeS005G035082P04U ^ 2) = N3.frac (49980792253045933327817620549169901786361) (66164285611861082016257581382184025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((49980792253045933327817620549169901786361 : Int) * 2646571424474443280650303255287361 + (166565197439179077007562500000000 : Int) * 66164285611861082016257581382184025000000) * (66164285611861082016257581382184025000000 : Int) = (54144922189025410253006683049169901786361 : Int) * 66164285611861082016257581382184025000000 * 2646571424474443280650303255287361 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G035082P04U ^ 2) + (q11EdgeS005G035082Y ^ 2)) = N3.frac (54144922189025410253006683049169901786361) (66164285611861082016257581382184025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G035082P04LogArgument = N3.frac (54144922189025410253006683049169901786361) (66164285611861082016257581382184025000000) := by simp only [q11EdgeS005G035082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (66164285611861082016257581382184025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (66164285611861082016257581382184025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (54144922189025410253006683049169901786361 : Int) * 66164285611861082016257581382184025000000 = (54144922189025410253006683049169901786361 : Int) * 66164285611861082016257581382184025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G035082P04U ^ 2) + (q11EdgeS005G035082Y ^ 2)) = q11EdgeS005G035082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G035082P04AtanArgument_exact : q11EdgeS005G035082P04U / q11EdgeS005G035082Y = q11EdgeS005G035082P04AtanArgument := by
  have hBridge1 : q11EdgeS005G035082P04U = N3.frac (-223563843796455452981) (257224193286442405000) := by simp only [q11EdgeS005G035082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082Y = N3.frac (12906014002750000) (51444838657288481) := by simp only [q11EdgeS005G035082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (64530070013750000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (12906014002750000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-223563843796455452981 : Int) * 51444838657288481 * (64530070013750000000 : Int) = (-223563843796455452981 : Int) * 257224193286442405000 * (12906014002750000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082P04U / q11EdgeS005G035082Y) = N3.frac (-223563843796455452981) (64530070013750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G035082P04AtanArgument = N3.frac (-223563843796455452981) (64530070013750000000) := by simp only [q11EdgeS005G035082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (64530070013750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (64530070013750000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-223563843796455452981 : Int) * 64530070013750000000 = (-223563843796455452981 : Int) * 64530070013750000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G035082P04U / q11EdgeS005G035082Y) = q11EdgeS005G035082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G035082P04LogK : Int := 0
def q11EdgeS005G035082P04LogDown : Rat := ((449887510923 : Rat) / 549755813888)
def q11EdgeS005G035082P04LogUp : Rat := ((899775021847 : Rat) / 1099511627776)
def q11EdgeS005G035082P04LogY : Rat := ((-99868302965 : Rat) / 999643324811)
theorem q11EdgeS005G035082P04LogK_exact : logRed q11EdgeS005G035082P04LogArgument = q11EdgeS005G035082P04LogK := by
  have hBridge1 : q11EdgeS005G035082P04LogArgument = N3.frac (54144922189025410253006683049169901786361) (66164285611861082016257581382184025000000) := by simp only [q11EdgeS005G035082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (66164285611861082016257581382184025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-19972777638151833599528331510614674632759 : Int) * 54144922189025410253006683049169901786361 + (16344535138796599801091156867377156321030 : Int) * 66164285611861082016257581382184025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G035082P04LogArgument.num = (54144922189025410253006683049169901786361 : Int) ∧ q11EdgeS005G035082P04LogArgument.den = (66164285611861082016257581382184025000000 : Nat) := N3.canonical hInt2 (-19972777638151833599528331510614674632759) (16344535138796599801091156867377156321030) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 54144922189025410253006683049169901786361 := by decide +kernel
  have hInt6 : (54144922189025410253006683049169901786361 : Nat) < 2 ^ (135 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 54144922189025410253006683049169901786361 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 66164285611861082016257581382184025000000 := by decide +kernel
  have hInt9 : (66164285611861082016257581382184025000000 : Nat) < 2 ^ (135 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 66164285611861082016257581382184025000000 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (66164285611861082016257581382184025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (66164285611861082016257581382184025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (54144922189025410253006683049169901786361 : Int) * 1 * (66164285611861082016257581382184025000000 : Int) = (54144922189025410253006683049169901786361 : Int) * 66164285611861082016257581382184025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G035082P04LogArgument / pow2z (0 : Int)) = N3.frac (54144922189025410253006683049169901786361) (66164285611861082016257581382184025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (66164285611861082016257581382184025000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (54144922189025410253006683049169901786361 : Int) * 3 ≤ (4 : Int) * 66164285611861082016257581382184025000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G035082P04LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (66164285611861082016257581382184025000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 66164285611861082016257581382184025000000 ≤ (54144922189025410253006683049169901786361 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G035082P04LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 135 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G035082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G035082P04LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 54144922189025410253006683049169901786361 : Int) - (Nat.log2 66164285611861082016257581382184025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G035082P04LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G035082P04LogDown_exact : rdn (q11EdgeS005G035082P04LogArgument / pow2z q11EdgeS005G035082P04LogK) = q11EdgeS005G035082P04LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G035082P04LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G035082P04LogK]
  have hBridge8 : pow2z q11EdgeS005G035082P04LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082P04LogArgument = N3.frac (54144922189025410253006683049169901786361) (66164285611861082016257581382184025000000) := by simp only [q11EdgeS005G035082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (66164285611861082016257581382184025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (66164285611861082016257581382184025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (54144922189025410253006683049169901786361 : Int) * 1 * (66164285611861082016257581382184025000000 : Int) = (54144922189025410253006683049169901786361 : Int) * 66164285611861082016257581382184025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082P04LogArgument / pow2z q11EdgeS005G035082P04LogK) = N3.frac (54144922189025410253006683049169901786361) (66164285611861082016257581382184025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (66164285611861082016257581382184025000000 : Nat) := by decide +kernel
  have hInt17 : (899775021846 : Int) * 66164285611861082016257581382184025000000 ≤ (54144922189025410253006683049169901786361 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (54144922189025410253006683049169901786361 : Int) * 1099511627776 < ((899775021846 : Int)+1) * 66164285611861082016257581382184025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G035082P04LogArgument / pow2z q11EdgeS005G035082P04LogK)) = N3.frac (899775021846) 1099511627776 := root129_rdn_cert (899775021846 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G035082P04LogDown = N3.frac (449887510923) (549755813888) := by simp only [q11EdgeS005G035082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (899775021846 : Int) * 549755813888 = (449887510923 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G035082P04LogArgument / pow2z q11EdgeS005G035082P04LogK)) = q11EdgeS005G035082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G035082P04LogUp_exact : rup (q11EdgeS005G035082P04LogArgument / pow2z q11EdgeS005G035082P04LogK) = q11EdgeS005G035082P04LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G035082P04LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G035082P04LogK]
  have hBridge8 : pow2z q11EdgeS005G035082P04LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082P04LogArgument = N3.frac (54144922189025410253006683049169901786361) (66164285611861082016257581382184025000000) := by simp only [q11EdgeS005G035082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (66164285611861082016257581382184025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (66164285611861082016257581382184025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (54144922189025410253006683049169901786361 : Int) * 1 * (66164285611861082016257581382184025000000 : Int) = (54144922189025410253006683049169901786361 : Int) * 66164285611861082016257581382184025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082P04LogArgument / pow2z q11EdgeS005G035082P04LogK) = N3.frac (54144922189025410253006683049169901786361) (66164285611861082016257581382184025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (66164285611861082016257581382184025000000 : Nat) := by decide +kernel
  have hInt17 : ((899775021847 : Int)-1) * 66164285611861082016257581382184025000000 < (54144922189025410253006683049169901786361 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (54144922189025410253006683049169901786361 : Int) * 1099511627776 ≤ (899775021847 : Int) * 66164285611861082016257581382184025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G035082P04LogArgument / pow2z q11EdgeS005G035082P04LogK)) = N3.frac (899775021847) 1099511627776 := root129_rup_cert (899775021847 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G035082P04LogUp = N3.frac (899775021847) (1099511627776) := by simp only [q11EdgeS005G035082P04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (899775021847 : Int) * 1099511627776 = (899775021847 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G035082P04LogArgument / pow2z q11EdgeS005G035082P04LogK)) = q11EdgeS005G035082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G035082P04LogY_exact : logCoordinate q11EdgeS005G035082P04LogDown = q11EdgeS005G035082P04LogY := by
  have hBridge1 : q11EdgeS005G035082P04LogDown = N3.frac (449887510923) (549755813888) := by simp only [q11EdgeS005G035082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((449887510923 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-99868302965 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G035082P04LogDown - (1 : Rat)) = N3.frac (-99868302965) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((449887510923 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (999643324811 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G035082P04LogDown + (1 : Rat)) = N3.frac (999643324811) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (999643324811 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (999643324811 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-99868302965 : Int) * 549755813888 * (999643324811 : Int) = (-99868302965 : Int) * 549755813888 * (999643324811 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G035082P04LogDown - (1 : Rat)) / (q11EdgeS005G035082P04LogDown + (1 : Rat))) = N3.frac (-99868302965) (999643324811) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G035082P04LogDown = ((q11EdgeS005G035082P04LogDown - (1 : Rat)) / (q11EdgeS005G035082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G035082P04LogDown = N3.frac (-99868302965) (999643324811) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G035082P04LogY = N3.frac (-99868302965) (999643324811) := by simp only [q11EdgeS005G035082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (999643324811 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (999643324811 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-99868302965 : Int) * 999643324811 = (-99868302965 : Int) * 999643324811 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G035082P04LogDown = q11EdgeS005G035082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G035082P04LogH0 : Rat := ((692843414734190273664285268415721084688239309503233801275048883141436605596678609421173796594148212058917007863387387709468 : Rat) / 690532204437265490895493042803195777105484788237063749461514032944899673881316588768135301873066397074288752579234134672493)
def q11EdgeS005G035082P04LogH1 : Rat := ((231730993470871050687679894900945088186441515234990212631741311742659278312841951587502220200045671 : Rat) / 691025059514410967742086857406311198341868443207314885333832085358874766889883874177258707417059733)
def q11EdgeS005G035082P04LogH2 : Rat := ((696486779916065526452245501822242022757933182007417032891304985983480254048 : Rat) / 3457591331790502168460697022577819376358190441016392264963463440969166650865)
def q11EdgeS005G035082P04LogH3 : Rat := ((99632524516933961824896200412438943817597587296959 : Rat) / 692011825219401001996699545203160294717412244859813)
def q11EdgeS005G035082P04LogH4 : Rat := ((11081917646665076180163956 : Rat) / 98929390907079854370386379)
def q11EdgeS005G035082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G035082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G035082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G035082P04LogP1 : Rat := ((9973677937109027791225 : Rat) / 999286776839190448185721)
def q11EdgeS005G035082P04LogP2 : Rat := ((99474251593175392120733136464909402187000625 : Rat) / 998574062365658011539248982977143282420508289841)
def q11EdgeS005G035082P04LogP3 : Rat := ((992124148425285966100843573711823881692783258607894487551444515625 : Rat) / 997861856216595142412899573615532287549261310538641346309801858865560361)
def q11EdgeS005G035082P04LogP4 : Rat := ((9895126730022357037539506459040816245320046230987692457224440022294301519721733750390625 : Rat) / 997150158029453055904887240124547183754499918048073427610147309320165608787711218149002463805281)
def q11EdgeS005G035082P04LogP5 : Rat := ((98690807152121781713310250819075649966325565725170296362940187966307236677792463737258663101573250324697265625 : Rat) / 996438967441941545303741764506776013139227688653771644244608994148484377895117732710151950754785565763764433736268592601)
def q11EdgeS005G035082P04LogP6 : Rat := ((984310325888598857729180778262564801633030653044184112463071779969621405457488676175882312368501337527272143673736772562890869140625 : Rat) / 995728284092028797664354029456071605492140561872684564969007925731038986198226875869413299612696264722052706135137943543128392847096214534450321)
theorem q11EdgeS005G035082P04LogH6_exact : hsum (q11EdgeS005G035082P04LogY ^ 2) 6 0 = q11EdgeS005G035082P04LogH6 := by
  have hBridge1 : q11EdgeS005G035082P04LogY = N3.frac (-99868302965) (999643324811) := by simp only [q11EdgeS005G035082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (999643324811 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (999643324811 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (999286776839190448185721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-99868302965 : Int) * (-99868302965 : Int) * (999286776839190448185721 : Int) = (9973677937109027791225 : Int) * 999643324811 * 999643324811 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082P04LogY * q11EdgeS005G035082P04LogY) = N3.frac (9973677937109027791225) (999286776839190448185721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P04LogY ^ 2) = (q11EdgeS005G035082P04LogY * q11EdgeS005G035082P04LogY) := pow_two q11EdgeS005G035082P04LogY
  have hBridge8 : (q11EdgeS005G035082P04LogY ^ 2) = N3.frac (9973677937109027791225) (999286776839190448185721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082P04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G035082P04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G035082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G035082P04LogH5_exact : hsum (q11EdgeS005G035082P04LogY ^ 2) 5 1 = q11EdgeS005G035082P04LogH5 := by
  have hBridge1 : q11EdgeS005G035082P04LogY = N3.frac (-99868302965) (999643324811) := by simp only [q11EdgeS005G035082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (999643324811 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (999643324811 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (999286776839190448185721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-99868302965 : Int) * (-99868302965 : Int) * (999286776839190448185721 : Int) = (9973677937109027791225 : Int) * 999643324811 * 999643324811 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082P04LogY * q11EdgeS005G035082P04LogY) = N3.frac (9973677937109027791225) (999286776839190448185721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P04LogY ^ 2) = (q11EdgeS005G035082P04LogY * q11EdgeS005G035082P04LogY) := pow_two q11EdgeS005G035082P04LogY
  have hBridge8 : (q11EdgeS005G035082P04LogY ^ 2) = N3.frac (9973677937109027791225) (999286776839190448185721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082P04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G035082P04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G035082P04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G035082P04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (999286776839190448185721 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (9973677937109027791225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 999286776839190448185721 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G035082P04LogY ^ 2) * q11EdgeS005G035082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G035082P04LogY ^ 2) * q11EdgeS005G035082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G035082P04LogY ^ 2) * q11EdgeS005G035082P04LogH6)) = q11EdgeS005G035082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G035082P04LogY ^ 2) 5 0 q11EdgeS005G035082P04LogH6 q11EdgeS005G035082P04LogH5 q11EdgeS005G035082P04LogH6_exact hBridge32
theorem q11EdgeS005G035082P04LogH4_exact : hsum (q11EdgeS005G035082P04LogY ^ 2) 4 2 = q11EdgeS005G035082P04LogH4 := by
  have hBridge1 : q11EdgeS005G035082P04LogY = N3.frac (-99868302965) (999643324811) := by simp only [q11EdgeS005G035082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (999643324811 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (999643324811 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (999286776839190448185721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-99868302965 : Int) * (-99868302965 : Int) * (999286776839190448185721 : Int) = (9973677937109027791225 : Int) * 999643324811 * 999643324811 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082P04LogY * q11EdgeS005G035082P04LogY) = N3.frac (9973677937109027791225) (999286776839190448185721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P04LogY ^ 2) = (q11EdgeS005G035082P04LogY * q11EdgeS005G035082P04LogY) := pow_two q11EdgeS005G035082P04LogY
  have hBridge8 : (q11EdgeS005G035082P04LogY ^ 2) = N3.frac (9973677937109027791225) (999286776839190448185721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082P04LogH4 = N3.frac (11081917646665076180163956) (98929390907079854370386379) := by simp only [q11EdgeS005G035082P04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G035082P04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G035082P04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (999286776839190448185721 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (10992154545231094930042931 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (9973677937109027791225 : Int) * (1 : Int) * (10992154545231094930042931 : Int) = (9973677937109027791225 : Int) * 999286776839190448185721 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G035082P04LogY ^ 2) * q11EdgeS005G035082P04LogH5) = N3.frac (9973677937109027791225) (10992154545231094930042931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (10992154545231094930042931 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (98929390907079854370386379 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 10992154545231094930042931 + (9973677937109027791225 : Int) * 9) * (98929390907079854370386379 : Int) = (11081917646665076180163956 : Int) * 9 * 10992154545231094930042931 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G035082P04LogY ^ 2) * q11EdgeS005G035082P04LogH5)) = N3.frac (11081917646665076180163956) (98929390907079854370386379) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (98929390907079854370386379 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (98929390907079854370386379 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11081917646665076180163956 : Int) * 98929390907079854370386379 = (11081917646665076180163956 : Int) * 98929390907079854370386379 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G035082P04LogY ^ 2) * q11EdgeS005G035082P04LogH5)) = q11EdgeS005G035082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G035082P04LogY ^ 2) 4 1 q11EdgeS005G035082P04LogH5 q11EdgeS005G035082P04LogH4 q11EdgeS005G035082P04LogH5_exact hBridge32
theorem q11EdgeS005G035082P04LogH3_exact : hsum (q11EdgeS005G035082P04LogY ^ 2) 3 3 = q11EdgeS005G035082P04LogH3 := by
  have hBridge1 : q11EdgeS005G035082P04LogY = N3.frac (-99868302965) (999643324811) := by simp only [q11EdgeS005G035082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (999643324811 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (999643324811 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (999286776839190448185721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-99868302965 : Int) * (-99868302965 : Int) * (999286776839190448185721 : Int) = (9973677937109027791225 : Int) * 999643324811 * 999643324811 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082P04LogY * q11EdgeS005G035082P04LogY) = N3.frac (9973677937109027791225) (999286776839190448185721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P04LogY ^ 2) = (q11EdgeS005G035082P04LogY * q11EdgeS005G035082P04LogY) := pow_two q11EdgeS005G035082P04LogY
  have hBridge8 : (q11EdgeS005G035082P04LogY ^ 2) = N3.frac (9973677937109027791225) (999286776839190448185721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082P04LogH3 = N3.frac (99632524516933961824896200412438943817597587296959) (692011825219401001996699545203160294717412244859813) := by simp only [q11EdgeS005G035082P04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G035082P04LogH4 = N3.frac (11081917646665076180163956) (98929390907079854370386379) := by simp only [q11EdgeS005G035082P04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (999286776839190448185721 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (98929390907079854370386379 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (98858832174200143142385649314737184959630320694259 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (9973677937109027791225 : Int) * (11081917646665076180163956 : Int) * (98858832174200143142385649314737184959630320694259 : Int) = (110527477533402668930078728243108408281038086100 : Int) * 999286776839190448185721 * 98929390907079854370386379 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G035082P04LogY ^ 2) * q11EdgeS005G035082P04LogH4) = N3.frac (110527477533402668930078728243108408281038086100) (98858832174200143142385649314737184959630320694259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (98858832174200143142385649314737184959630320694259 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (692011825219401001996699545203160294717412244859813 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 98858832174200143142385649314737184959630320694259 + (110527477533402668930078728243108408281038086100 : Int) * 7) * (692011825219401001996699545203160294717412244859813 : Int) = (99632524516933961824896200412438943817597587296959 : Int) * 7 * 98858832174200143142385649314737184959630320694259 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G035082P04LogY ^ 2) * q11EdgeS005G035082P04LogH4)) = N3.frac (99632524516933961824896200412438943817597587296959) (692011825219401001996699545203160294717412244859813) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (692011825219401001996699545203160294717412244859813 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (692011825219401001996699545203160294717412244859813 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (99632524516933961824896200412438943817597587296959 : Int) * 692011825219401001996699545203160294717412244859813 = (99632524516933961824896200412438943817597587296959 : Int) * 692011825219401001996699545203160294717412244859813 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G035082P04LogY ^ 2) * q11EdgeS005G035082P04LogH4)) = q11EdgeS005G035082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G035082P04LogY ^ 2) 3 2 q11EdgeS005G035082P04LogH4 q11EdgeS005G035082P04LogH3 q11EdgeS005G035082P04LogH4_exact hBridge32
theorem q11EdgeS005G035082P04LogH2_exact : hsum (q11EdgeS005G035082P04LogY ^ 2) 2 4 = q11EdgeS005G035082P04LogH2 := by
  have hBridge1 : q11EdgeS005G035082P04LogY = N3.frac (-99868302965) (999643324811) := by simp only [q11EdgeS005G035082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (999643324811 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (999643324811 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (999286776839190448185721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-99868302965 : Int) * (-99868302965 : Int) * (999286776839190448185721 : Int) = (9973677937109027791225 : Int) * 999643324811 * 999643324811 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082P04LogY * q11EdgeS005G035082P04LogY) = N3.frac (9973677937109027791225) (999286776839190448185721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P04LogY ^ 2) = (q11EdgeS005G035082P04LogY * q11EdgeS005G035082P04LogY) := pow_two q11EdgeS005G035082P04LogY
  have hBridge8 : (q11EdgeS005G035082P04LogY ^ 2) = N3.frac (9973677937109027791225) (999286776839190448185721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082P04LogH2 = N3.frac (696486779916065526452245501822242022757933182007417032891304985983480254048) (3457591331790502168460697022577819376358190441016392264963463440969166650865) := by simp only [q11EdgeS005G035082P04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G035082P04LogH3 = N3.frac (99632524516933961824896200412438943817597587296959) (692011825219401001996699545203160294717412244859813) := by simp only [q11EdgeS005G035082P04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (999286776839190448185721 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (692011825219401001996699545203160294717412244859813 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (691518266358100433692139404515563875271638088203278452992692688193833330173 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (9973677937109027791225 : Int) * (99632524516933961824896200412438943817597587296959 : Int) * (691518266358100433692139404515563875271638088203278452992692688193833330173 : Int) = (993702711593018552021219461335629497259018760827715979722459557929384775 : Int) * 999286776839190448185721 * 692011825219401001996699545203160294717412244859813 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G035082P04LogY ^ 2) * q11EdgeS005G035082P04LogH3) = N3.frac (993702711593018552021219461335629497259018760827715979722459557929384775) (691518266358100433692139404515563875271638088203278452992692688193833330173) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (691518266358100433692139404515563875271638088203278452992692688193833330173 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3457591331790502168460697022577819376358190441016392264963463440969166650865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 691518266358100433692139404515563875271638088203278452992692688193833330173 + (993702711593018552021219461335629497259018760827715979722459557929384775 : Int) * 5) * (3457591331790502168460697022577819376358190441016392264963463440969166650865 : Int) = (696486779916065526452245501822242022757933182007417032891304985983480254048 : Int) * 5 * 691518266358100433692139404515563875271638088203278452992692688193833330173 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G035082P04LogY ^ 2) * q11EdgeS005G035082P04LogH3)) = N3.frac (696486779916065526452245501822242022757933182007417032891304985983480254048) (3457591331790502168460697022577819376358190441016392264963463440969166650865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3457591331790502168460697022577819376358190441016392264963463440969166650865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3457591331790502168460697022577819376358190441016392264963463440969166650865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (696486779916065526452245501822242022757933182007417032891304985983480254048 : Int) * 3457591331790502168460697022577819376358190441016392264963463440969166650865 = (696486779916065526452245501822242022757933182007417032891304985983480254048 : Int) * 3457591331790502168460697022577819376358190441016392264963463440969166650865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G035082P04LogY ^ 2) * q11EdgeS005G035082P04LogH3)) = q11EdgeS005G035082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G035082P04LogY ^ 2) 2 3 q11EdgeS005G035082P04LogH3 q11EdgeS005G035082P04LogH2 q11EdgeS005G035082P04LogH3_exact hBridge32
theorem q11EdgeS005G035082P04LogH1_exact : hsum (q11EdgeS005G035082P04LogY ^ 2) 1 5 = q11EdgeS005G035082P04LogH1 := by
  have hBridge1 : q11EdgeS005G035082P04LogY = N3.frac (-99868302965) (999643324811) := by simp only [q11EdgeS005G035082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (999643324811 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (999643324811 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (999286776839190448185721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-99868302965 : Int) * (-99868302965 : Int) * (999286776839190448185721 : Int) = (9973677937109027791225 : Int) * 999643324811 * 999643324811 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082P04LogY * q11EdgeS005G035082P04LogY) = N3.frac (9973677937109027791225) (999286776839190448185721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P04LogY ^ 2) = (q11EdgeS005G035082P04LogY * q11EdgeS005G035082P04LogY) := pow_two q11EdgeS005G035082P04LogY
  have hBridge8 : (q11EdgeS005G035082P04LogY ^ 2) = N3.frac (9973677937109027791225) (999286776839190448185721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082P04LogH1 = N3.frac (231730993470871050687679894900945088186441515234990212631741311742659278312841951587502220200045671) (691025059514410967742086857406311198341868443207314885333832085358874766889883874177258707417059733) := by simp only [q11EdgeS005G035082P04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G035082P04LogH2 = N3.frac (696486779916065526452245501822242022757933182007417032891304985983480254048) (3457591331790502168460697022577819376358190441016392264963463440969166650865) := by simp only [q11EdgeS005G035082P04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (999286776839190448185721 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3457591331790502168460697022577819376358190441016392264963463440969166650865 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (691025059514410967742086857406311198341868443207314885333832085358874766889883874177258707417059733 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (9973677937109027791225 : Int) * (696486779916065526452245501822242022757933182007417032891304985983480254048 : Int) * (691025059514410967742086857406311198341868443207314885333832085358874766889883874177258707417059733 : Int) = (1389306966067394773650942432174688739152034165885250853797283289701022682880660195082651061025760 : Int) * 999286776839190448185721 * 3457591331790502168460697022577819376358190441016392264963463440969166650865 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G035082P04LogY ^ 2) * q11EdgeS005G035082P04LogH2) = N3.frac (1389306966067394773650942432174688739152034165885250853797283289701022682880660195082651061025760) (691025059514410967742086857406311198341868443207314885333832085358874766889883874177258707417059733) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (691025059514410967742086857406311198341868443207314885333832085358874766889883874177258707417059733 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (691025059514410967742086857406311198341868443207314885333832085358874766889883874177258707417059733 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 691025059514410967742086857406311198341868443207314885333832085358874766889883874177258707417059733 + (1389306966067394773650942432174688739152034165885250853797283289701022682880660195082651061025760 : Int) * 3) * (691025059514410967742086857406311198341868443207314885333832085358874766889883874177258707417059733 : Int) = (231730993470871050687679894900945088186441515234990212631741311742659278312841951587502220200045671 : Int) * 3 * 691025059514410967742086857406311198341868443207314885333832085358874766889883874177258707417059733 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G035082P04LogY ^ 2) * q11EdgeS005G035082P04LogH2)) = N3.frac (231730993470871050687679894900945088186441515234990212631741311742659278312841951587502220200045671) (691025059514410967742086857406311198341868443207314885333832085358874766889883874177258707417059733) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (691025059514410967742086857406311198341868443207314885333832085358874766889883874177258707417059733 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (691025059514410967742086857406311198341868443207314885333832085358874766889883874177258707417059733 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (231730993470871050687679894900945088186441515234990212631741311742659278312841951587502220200045671 : Int) * 691025059514410967742086857406311198341868443207314885333832085358874766889883874177258707417059733 = (231730993470871050687679894900945088186441515234990212631741311742659278312841951587502220200045671 : Int) * 691025059514410967742086857406311198341868443207314885333832085358874766889883874177258707417059733 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G035082P04LogY ^ 2) * q11EdgeS005G035082P04LogH2)) = q11EdgeS005G035082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G035082P04LogY ^ 2) 1 4 q11EdgeS005G035082P04LogH2 q11EdgeS005G035082P04LogH1 q11EdgeS005G035082P04LogH2_exact hBridge32
theorem q11EdgeS005G035082P04LogH0_exact : hsum (q11EdgeS005G035082P04LogY ^ 2) 0 6 = q11EdgeS005G035082P04LogH0 := by
  have hBridge1 : q11EdgeS005G035082P04LogY = N3.frac (-99868302965) (999643324811) := by simp only [q11EdgeS005G035082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (999643324811 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (999643324811 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (999286776839190448185721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-99868302965 : Int) * (-99868302965 : Int) * (999286776839190448185721 : Int) = (9973677937109027791225 : Int) * 999643324811 * 999643324811 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082P04LogY * q11EdgeS005G035082P04LogY) = N3.frac (9973677937109027791225) (999286776839190448185721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P04LogY ^ 2) = (q11EdgeS005G035082P04LogY * q11EdgeS005G035082P04LogY) := pow_two q11EdgeS005G035082P04LogY
  have hBridge8 : (q11EdgeS005G035082P04LogY ^ 2) = N3.frac (9973677937109027791225) (999286776839190448185721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082P04LogH0 = N3.frac (692843414734190273664285268415721084688239309503233801275048883141436605596678609421173796594148212058917007863387387709468) (690532204437265490895493042803195777105484788237063749461514032944899673881316588768135301873066397074288752579234134672493) := by simp only [q11EdgeS005G035082P04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G035082P04LogH1 = N3.frac (231730993470871050687679894900945088186441515234990212631741311742659278312841951587502220200045671) (691025059514410967742086857406311198341868443207314885333832085358874766889883874177258707417059733) := by simp only [q11EdgeS005G035082P04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (999286776839190448185721 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (691025059514410967742086857406311198341868443207314885333832085358874766889883874177258707417059733 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (690532204437265490895493042803195777105484788237063749461514032944899673881316588768135301873066397074288752579234134672493 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (9973677937109027791225 : Int) * (231730993470871050687679894900945088186441515234990212631741311742659278312841951587502220200045671 : Int) * (690532204437265490895493042803195777105484788237063749461514032944899673881316588768135301873066397074288752579234134672493 : Int) = (2311210296924782768792225612525307582754521266170051813534850196536931715362020653038494721081814984628255284153253036975 : Int) * 999286776839190448185721 * 691025059514410967742086857406311198341868443207314885333832085358874766889883874177258707417059733 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G035082P04LogY ^ 2) * q11EdgeS005G035082P04LogH1) = N3.frac (2311210296924782768792225612525307582754521266170051813534850196536931715362020653038494721081814984628255284153253036975) (690532204437265490895493042803195777105484788237063749461514032944899673881316588768135301873066397074288752579234134672493) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (690532204437265490895493042803195777105484788237063749461514032944899673881316588768135301873066397074288752579234134672493 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (690532204437265490895493042803195777105484788237063749461514032944899673881316588768135301873066397074288752579234134672493 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 690532204437265490895493042803195777105484788237063749461514032944899673881316588768135301873066397074288752579234134672493 + (2311210296924782768792225612525307582754521266170051813534850196536931715362020653038494721081814984628255284153253036975 : Int) * 1) * (690532204437265490895493042803195777105484788237063749461514032944899673881316588768135301873066397074288752579234134672493 : Int) = (692843414734190273664285268415721084688239309503233801275048883141436605596678609421173796594148212058917007863387387709468 : Int) * 1 * 690532204437265490895493042803195777105484788237063749461514032944899673881316588768135301873066397074288752579234134672493 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G035082P04LogY ^ 2) * q11EdgeS005G035082P04LogH1)) = N3.frac (692843414734190273664285268415721084688239309503233801275048883141436605596678609421173796594148212058917007863387387709468) (690532204437265490895493042803195777105484788237063749461514032944899673881316588768135301873066397074288752579234134672493) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (690532204437265490895493042803195777105484788237063749461514032944899673881316588768135301873066397074288752579234134672493 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (690532204437265490895493042803195777105484788237063749461514032944899673881316588768135301873066397074288752579234134672493 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (692843414734190273664285268415721084688239309503233801275048883141436605596678609421173796594148212058917007863387387709468 : Int) * 690532204437265490895493042803195777105484788237063749461514032944899673881316588768135301873066397074288752579234134672493 = (692843414734190273664285268415721084688239309503233801275048883141436605596678609421173796594148212058917007863387387709468 : Int) * 690532204437265490895493042803195777105484788237063749461514032944899673881316588768135301873066397074288752579234134672493 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G035082P04LogY ^ 2) * q11EdgeS005G035082P04LogH1)) = q11EdgeS005G035082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G035082P04LogY ^ 2) 0 5 q11EdgeS005G035082P04LogH1 q11EdgeS005G035082P04LogH0 q11EdgeS005G035082P04LogH1_exact hBridge32
theorem q11EdgeS005G035082P04LogP0_exact : (q11EdgeS005G035082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G035082P04LogP0 := by
  have hBridge1 : q11EdgeS005G035082P04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G035082P04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G035082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G035082P04LogP1_exact : (q11EdgeS005G035082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G035082P04LogP1 := by
  have hBridge1 : q11EdgeS005G035082P04LogP1 = N3.frac (9973677937109027791225) (999286776839190448185721) := by simp only [q11EdgeS005G035082P04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082P04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G035082P04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082P04LogY = N3.frac (-99868302965) (999643324811) := by simp only [q11EdgeS005G035082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (999643324811 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (999643324811 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (999286776839190448185721 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-99868302965 : Int) * (-99868302965 : Int) * (999286776839190448185721 : Int) = (9973677937109027791225 : Int) * 999643324811 * 999643324811 := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082P04LogY * q11EdgeS005G035082P04LogY) = N3.frac (9973677937109027791225) (999286776839190448185721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P04LogY ^ 2) = (q11EdgeS005G035082P04LogY * q11EdgeS005G035082P04LogY) := pow_two q11EdgeS005G035082P04LogY
  have hBridge10 : (q11EdgeS005G035082P04LogY ^ 2) = N3.frac (9973677937109027791225) (999286776839190448185721) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (999286776839190448185721 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (999286776839190448185721 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (9973677937109027791225 : Int) * (999286776839190448185721 : Int) = (9973677937109027791225 : Int) * 1 * 999286776839190448185721 := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082P04LogP0 * (q11EdgeS005G035082P04LogY ^ 2)) = N3.frac (9973677937109027791225) (999286776839190448185721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (999286776839190448185721 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (999286776839190448185721 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (9973677937109027791225 : Int) * 999286776839190448185721 = (9973677937109027791225 : Int) * 999286776839190448185721 := by decide +kernel
  have hBridge19 : (q11EdgeS005G035082P04LogP0 * (q11EdgeS005G035082P04LogY ^ 2)) = q11EdgeS005G035082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P04LogY ^ 2) 0 q11EdgeS005G035082P04LogP0 q11EdgeS005G035082P04LogP1 q11EdgeS005G035082P04LogP0_exact hBridge19
theorem q11EdgeS005G035082P04LogP2_exact : (q11EdgeS005G035082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G035082P04LogP2 := by
  have hBridge1 : q11EdgeS005G035082P04LogP2 = N3.frac (99474251593175392120733136464909402187000625) (998574062365658011539248982977143282420508289841) := by simp only [q11EdgeS005G035082P04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082P04LogP1 = N3.frac (9973677937109027791225) (999286776839190448185721) := by simp only [q11EdgeS005G035082P04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082P04LogY = N3.frac (-99868302965) (999643324811) := by simp only [q11EdgeS005G035082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (999643324811 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (999643324811 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (999286776839190448185721 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-99868302965 : Int) * (-99868302965 : Int) * (999286776839190448185721 : Int) = (9973677937109027791225 : Int) * 999643324811 * 999643324811 := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082P04LogY * q11EdgeS005G035082P04LogY) = N3.frac (9973677937109027791225) (999286776839190448185721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P04LogY ^ 2) = (q11EdgeS005G035082P04LogY * q11EdgeS005G035082P04LogY) := pow_two q11EdgeS005G035082P04LogY
  have hBridge10 : (q11EdgeS005G035082P04LogY ^ 2) = N3.frac (9973677937109027791225) (999286776839190448185721) := hBridge9.trans hBridge8
  have hInt11 : (999286776839190448185721 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (999286776839190448185721 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (998574062365658011539248982977143282420508289841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9973677937109027791225 : Int) * (9973677937109027791225 : Int) * (998574062365658011539248982977143282420508289841 : Int) = (99474251593175392120733136464909402187000625 : Int) * 999286776839190448185721 * 999286776839190448185721 := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082P04LogP1 * (q11EdgeS005G035082P04LogY ^ 2)) = N3.frac (99474251593175392120733136464909402187000625) (998574062365658011539248982977143282420508289841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (998574062365658011539248982977143282420508289841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (998574062365658011539248982977143282420508289841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (99474251593175392120733136464909402187000625 : Int) * 998574062365658011539248982977143282420508289841 = (99474251593175392120733136464909402187000625 : Int) * 998574062365658011539248982977143282420508289841 := by decide +kernel
  have hBridge19 : (q11EdgeS005G035082P04LogP1 * (q11EdgeS005G035082P04LogY ^ 2)) = q11EdgeS005G035082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P04LogY ^ 2) 1 q11EdgeS005G035082P04LogP1 q11EdgeS005G035082P04LogP2 q11EdgeS005G035082P04LogP1_exact hBridge19
theorem q11EdgeS005G035082P04LogP3_exact : (q11EdgeS005G035082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G035082P04LogP3 := by
  have hBridge1 : q11EdgeS005G035082P04LogP3 = N3.frac (992124148425285966100843573711823881692783258607894487551444515625) (997861856216595142412899573615532287549261310538641346309801858865560361) := by simp only [q11EdgeS005G035082P04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082P04LogP2 = N3.frac (99474251593175392120733136464909402187000625) (998574062365658011539248982977143282420508289841) := by simp only [q11EdgeS005G035082P04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082P04LogY = N3.frac (-99868302965) (999643324811) := by simp only [q11EdgeS005G035082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (999643324811 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (999643324811 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (999286776839190448185721 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-99868302965 : Int) * (-99868302965 : Int) * (999286776839190448185721 : Int) = (9973677937109027791225 : Int) * 999643324811 * 999643324811 := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082P04LogY * q11EdgeS005G035082P04LogY) = N3.frac (9973677937109027791225) (999286776839190448185721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P04LogY ^ 2) = (q11EdgeS005G035082P04LogY * q11EdgeS005G035082P04LogY) := pow_two q11EdgeS005G035082P04LogY
  have hBridge10 : (q11EdgeS005G035082P04LogY ^ 2) = N3.frac (9973677937109027791225) (999286776839190448185721) := hBridge9.trans hBridge8
  have hInt11 : (998574062365658011539248982977143282420508289841 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (999286776839190448185721 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (997861856216595142412899573615532287549261310538641346309801858865560361 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (99474251593175392120733136464909402187000625 : Int) * (9973677937109027791225 : Int) * (997861856216595142412899573615532287549261310538641346309801858865560361 : Int) = (992124148425285966100843573711823881692783258607894487551444515625 : Int) * 998574062365658011539248982977143282420508289841 * 999286776839190448185721 := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082P04LogP2 * (q11EdgeS005G035082P04LogY ^ 2)) = N3.frac (992124148425285966100843573711823881692783258607894487551444515625) (997861856216595142412899573615532287549261310538641346309801858865560361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (997861856216595142412899573615532287549261310538641346309801858865560361 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (997861856216595142412899573615532287549261310538641346309801858865560361 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (992124148425285966100843573711823881692783258607894487551444515625 : Int) * 997861856216595142412899573615532287549261310538641346309801858865560361 = (992124148425285966100843573711823881692783258607894487551444515625 : Int) * 997861856216595142412899573615532287549261310538641346309801858865560361 := by decide +kernel
  have hBridge19 : (q11EdgeS005G035082P04LogP2 * (q11EdgeS005G035082P04LogY ^ 2)) = q11EdgeS005G035082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P04LogY ^ 2) 2 q11EdgeS005G035082P04LogP2 q11EdgeS005G035082P04LogP3 q11EdgeS005G035082P04LogP2_exact hBridge19
theorem q11EdgeS005G035082P04LogP4_exact : (q11EdgeS005G035082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G035082P04LogP4 := by
  have hBridge1 : q11EdgeS005G035082P04LogP4 = N3.frac (9895126730022357037539506459040816245320046230987692457224440022294301519721733750390625) (997150158029453055904887240124547183754499918048073427610147309320165608787711218149002463805281) := by simp only [q11EdgeS005G035082P04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082P04LogP3 = N3.frac (992124148425285966100843573711823881692783258607894487551444515625) (997861856216595142412899573615532287549261310538641346309801858865560361) := by simp only [q11EdgeS005G035082P04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082P04LogY = N3.frac (-99868302965) (999643324811) := by simp only [q11EdgeS005G035082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (999643324811 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (999643324811 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (999286776839190448185721 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-99868302965 : Int) * (-99868302965 : Int) * (999286776839190448185721 : Int) = (9973677937109027791225 : Int) * 999643324811 * 999643324811 := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082P04LogY * q11EdgeS005G035082P04LogY) = N3.frac (9973677937109027791225) (999286776839190448185721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P04LogY ^ 2) = (q11EdgeS005G035082P04LogY * q11EdgeS005G035082P04LogY) := pow_two q11EdgeS005G035082P04LogY
  have hBridge10 : (q11EdgeS005G035082P04LogY ^ 2) = N3.frac (9973677937109027791225) (999286776839190448185721) := hBridge9.trans hBridge8
  have hInt11 : (997861856216595142412899573615532287549261310538641346309801858865560361 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (999286776839190448185721 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (997150158029453055904887240124547183754499918048073427610147309320165608787711218149002463805281 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (992124148425285966100843573711823881692783258607894487551444515625 : Int) * (9973677937109027791225 : Int) * (997150158029453055904887240124547183754499918048073427610147309320165608787711218149002463805281 : Int) = (9895126730022357037539506459040816245320046230987692457224440022294301519721733750390625 : Int) * 997861856216595142412899573615532287549261310538641346309801858865560361 * 999286776839190448185721 := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082P04LogP3 * (q11EdgeS005G035082P04LogY ^ 2)) = N3.frac (9895126730022357037539506459040816245320046230987692457224440022294301519721733750390625) (997150158029453055904887240124547183754499918048073427610147309320165608787711218149002463805281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (997150158029453055904887240124547183754499918048073427610147309320165608787711218149002463805281 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (997150158029453055904887240124547183754499918048073427610147309320165608787711218149002463805281 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (9895126730022357037539506459040816245320046230987692457224440022294301519721733750390625 : Int) * 997150158029453055904887240124547183754499918048073427610147309320165608787711218149002463805281 = (9895126730022357037539506459040816245320046230987692457224440022294301519721733750390625 : Int) * 997150158029453055904887240124547183754499918048073427610147309320165608787711218149002463805281 := by decide +kernel
  have hBridge19 : (q11EdgeS005G035082P04LogP3 * (q11EdgeS005G035082P04LogY ^ 2)) = q11EdgeS005G035082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P04LogY ^ 2) 3 q11EdgeS005G035082P04LogP3 q11EdgeS005G035082P04LogP4 q11EdgeS005G035082P04LogP3_exact hBridge19
theorem q11EdgeS005G035082P04LogP5_exact : (q11EdgeS005G035082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G035082P04LogP5 := by
  have hBridge1 : q11EdgeS005G035082P04LogP5 = N3.frac (98690807152121781713310250819075649966325565725170296362940187966307236677792463737258663101573250324697265625) (996438967441941545303741764506776013139227688653771644244608994148484377895117732710151950754785565763764433736268592601) := by simp only [q11EdgeS005G035082P04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082P04LogP4 = N3.frac (9895126730022357037539506459040816245320046230987692457224440022294301519721733750390625) (997150158029453055904887240124547183754499918048073427610147309320165608787711218149002463805281) := by simp only [q11EdgeS005G035082P04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082P04LogY = N3.frac (-99868302965) (999643324811) := by simp only [q11EdgeS005G035082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (999643324811 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (999643324811 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (999286776839190448185721 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-99868302965 : Int) * (-99868302965 : Int) * (999286776839190448185721 : Int) = (9973677937109027791225 : Int) * 999643324811 * 999643324811 := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082P04LogY * q11EdgeS005G035082P04LogY) = N3.frac (9973677937109027791225) (999286776839190448185721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P04LogY ^ 2) = (q11EdgeS005G035082P04LogY * q11EdgeS005G035082P04LogY) := pow_two q11EdgeS005G035082P04LogY
  have hBridge10 : (q11EdgeS005G035082P04LogY ^ 2) = N3.frac (9973677937109027791225) (999286776839190448185721) := hBridge9.trans hBridge8
  have hInt11 : (997150158029453055904887240124547183754499918048073427610147309320165608787711218149002463805281 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (999286776839190448185721 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (996438967441941545303741764506776013139227688653771644244608994148484377895117732710151950754785565763764433736268592601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9895126730022357037539506459040816245320046230987692457224440022294301519721733750390625 : Int) * (9973677937109027791225 : Int) * (996438967441941545303741764506776013139227688653771644244608994148484377895117732710151950754785565763764433736268592601 : Int) = (98690807152121781713310250819075649966325565725170296362940187966307236677792463737258663101573250324697265625 : Int) * 997150158029453055904887240124547183754499918048073427610147309320165608787711218149002463805281 * 999286776839190448185721 := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082P04LogP4 * (q11EdgeS005G035082P04LogY ^ 2)) = N3.frac (98690807152121781713310250819075649966325565725170296362940187966307236677792463737258663101573250324697265625) (996438967441941545303741764506776013139227688653771644244608994148484377895117732710151950754785565763764433736268592601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (996438967441941545303741764506776013139227688653771644244608994148484377895117732710151950754785565763764433736268592601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (996438967441941545303741764506776013139227688653771644244608994148484377895117732710151950754785565763764433736268592601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (98690807152121781713310250819075649966325565725170296362940187966307236677792463737258663101573250324697265625 : Int) * 996438967441941545303741764506776013139227688653771644244608994148484377895117732710151950754785565763764433736268592601 = (98690807152121781713310250819075649966325565725170296362940187966307236677792463737258663101573250324697265625 : Int) * 996438967441941545303741764506776013139227688653771644244608994148484377895117732710151950754785565763764433736268592601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G035082P04LogP4 * (q11EdgeS005G035082P04LogY ^ 2)) = q11EdgeS005G035082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P04LogY ^ 2) 4 q11EdgeS005G035082P04LogP4 q11EdgeS005G035082P04LogP5 q11EdgeS005G035082P04LogP4_exact hBridge19
theorem q11EdgeS005G035082P04LogP6_exact : (q11EdgeS005G035082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G035082P04LogP6 := by
  have hBridge1 : q11EdgeS005G035082P04LogP6 = N3.frac (984310325888598857729180778262564801633030653044184112463071779969621405457488676175882312368501337527272143673736772562890869140625) (995728284092028797664354029456071605492140561872684564969007925731038986198226875869413299612696264722052706135137943543128392847096214534450321) := by simp only [q11EdgeS005G035082P04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082P04LogP5 = N3.frac (98690807152121781713310250819075649966325565725170296362940187966307236677792463737258663101573250324697265625) (996438967441941545303741764506776013139227688653771644244608994148484377895117732710151950754785565763764433736268592601) := by simp only [q11EdgeS005G035082P04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082P04LogY = N3.frac (-99868302965) (999643324811) := by simp only [q11EdgeS005G035082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (999643324811 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (999643324811 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (999286776839190448185721 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-99868302965 : Int) * (-99868302965 : Int) * (999286776839190448185721 : Int) = (9973677937109027791225 : Int) * 999643324811 * 999643324811 := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082P04LogY * q11EdgeS005G035082P04LogY) = N3.frac (9973677937109027791225) (999286776839190448185721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P04LogY ^ 2) = (q11EdgeS005G035082P04LogY * q11EdgeS005G035082P04LogY) := pow_two q11EdgeS005G035082P04LogY
  have hBridge10 : (q11EdgeS005G035082P04LogY ^ 2) = N3.frac (9973677937109027791225) (999286776839190448185721) := hBridge9.trans hBridge8
  have hInt11 : (996438967441941545303741764506776013139227688653771644244608994148484377895117732710151950754785565763764433736268592601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (999286776839190448185721 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (995728284092028797664354029456071605492140561872684564969007925731038986198226875869413299612696264722052706135137943543128392847096214534450321 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (98690807152121781713310250819075649966325565725170296362940187966307236677792463737258663101573250324697265625 : Int) * (9973677937109027791225 : Int) * (995728284092028797664354029456071605492140561872684564969007925731038986198226875869413299612696264722052706135137943543128392847096214534450321 : Int) = (984310325888598857729180778262564801633030653044184112463071779969621405457488676175882312368501337527272143673736772562890869140625 : Int) * 996438967441941545303741764506776013139227688653771644244608994148484377895117732710151950754785565763764433736268592601 * 999286776839190448185721 := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082P04LogP5 * (q11EdgeS005G035082P04LogY ^ 2)) = N3.frac (984310325888598857729180778262564801633030653044184112463071779969621405457488676175882312368501337527272143673736772562890869140625) (995728284092028797664354029456071605492140561872684564969007925731038986198226875869413299612696264722052706135137943543128392847096214534450321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (995728284092028797664354029456071605492140561872684564969007925731038986198226875869413299612696264722052706135137943543128392847096214534450321 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (995728284092028797664354029456071605492140561872684564969007925731038986198226875869413299612696264722052706135137943543128392847096214534450321 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (984310325888598857729180778262564801633030653044184112463071779969621405457488676175882312368501337527272143673736772562890869140625 : Int) * 995728284092028797664354029456071605492140561872684564969007925731038986198226875869413299612696264722052706135137943543128392847096214534450321 = (984310325888598857729180778262564801633030653044184112463071779969621405457488676175882312368501337527272143673736772562890869140625 : Int) * 995728284092028797664354029456071605492140561872684564969007925731038986198226875869413299612696264722052706135137943543128392847096214534450321 := by decide +kernel
  have hBridge19 : (q11EdgeS005G035082P04LogP5 * (q11EdgeS005G035082P04LogY ^ 2)) = q11EdgeS005G035082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P04LogY ^ 2) 5 q11EdgeS005G035082P04LogP5 q11EdgeS005G035082P04LogP6 q11EdgeS005G035082P04LogP5_exact hBridge19
def q11EdgeS005G035082P04LogPositive : QI := ⟨((-220426384797 : Rat) / 1099511627776), ((-110213192397 : Rat) / 549755813888)⟩
theorem q11EdgeS005G035082P04LogPositive_exact : logPos q11EdgeS005G035082P04LogArgument q11EdgeS005G035082P04LogK = q11EdgeS005G035082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G035082P04LogArgument q11EdgeS005G035082P04LogK q11EdgeS005G035082P04LogDown q11EdgeS005G035082P04LogUp q11EdgeS005G035082P04LogY q11EdgeS005G035082P04LogH0 q11EdgeS005G035082P04LogP6 q11EdgeS005G035082P04LogPositive
    q11EdgeS005G035082P04LogDown_exact q11EdgeS005G035082P04LogUp_exact q11EdgeS005G035082P04LogY_exact q11EdgeS005G035082P04LogH0_exact q11EdgeS005G035082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082P04LogDown = N3.frac (449887510923) (549755813888) := by simp only [q11EdgeS005G035082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G035082P04LogUp = N3.frac (899775021847) (1099511627776) := by simp only [q11EdgeS005G035082P04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G035082P04LogY = N3.frac (-99868302965) (999643324811) := by simp only [q11EdgeS005G035082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G035082P04LogH0 = N3.frac (692843414734190273664285268415721084688239309503233801275048883141436605596678609421173796594148212058917007863387387709468) (690532204437265490895493042803195777105484788237063749461514032944899673881316588768135301873066397074288752579234134672493) := by simp only [q11EdgeS005G035082P04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G035082P04LogP6 = N3.frac (984310325888598857729180778262564801633030653044184112463071779969621405457488676175882312368501337527272143673736772562890869140625) (995728284092028797664354029456071605492140561872684564969007925731038986198226875869413299612696264722052706135137943543128392847096214534450321) := by simp only [q11EdgeS005G035082P04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (449887510923 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G035082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (999643324811 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-99868302965 : Int) * 1 < (0 : Int) * 999643324811 := by decide +kernel
  have hBridge16 : q11EdgeS005G035082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G035082P04LogY) = N3.frac (99868302965) (999643324811) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-99868302965) (999643324811))
  have hInt18 : (999643324811 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (690532204437265490895493042803195777105484788237063749461514032944899673881316588768135301873066397074288752579234134672493 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (690285908732737242587884715042905762161881687577282669771869798778972899563548931810267591937093249063102731591367362100033437106123823 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-99868302965 : Int) * (692843414734190273664285268415721084688239309503233801275048883141436605596678609421173796594148212058917007863387387709468 : Int) * (690285908732737242587884715042905762161881687577282669771869798778972899563548931810267591937093249063102731591367362100033437106123823 : Int) = (-69193096049979259194261101886327578854583505933891356912965185156753871873070313963408688004183678788012990171092058966929067622972620 : Int) * 999643324811 * 690532204437265490895493042803195777105484788237063749461514032944899673881316588768135301873066397074288752579234134672493 := by decide +kernel
  have hBridge22 : (q11EdgeS005G035082P04LogY * q11EdgeS005G035082P04LogH0) = N3.frac (-69193096049979259194261101886327578854583505933891356912965185156753871873070313963408688004183678788012990171092058966929067622972620) (690285908732737242587884715042905762161881687577282669771869798778972899563548931810267591937093249063102731591367362100033437106123823) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (690285908732737242587884715042905762161881687577282669771869798778972899563548931810267591937093249063102731591367362100033437106123823 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (690285908732737242587884715042905762161881687577282669771869798778972899563548931810267591937093249063102731591367362100033437106123823 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-69193096049979259194261101886327578854583505933891356912965185156753871873070313963408688004183678788012990171092058966929067622972620 : Int) * (690285908732737242587884715042905762161881687577282669771869798778972899563548931810267591937093249063102731591367362100033437106123823 : Int) = (-138386192099958518388522203772655157709167011867782713825930370313507743746140627926817376008367357576025980342184117933858135245945240 : Int) * 1 * 690285908732737242587884715042905762161881687577282669771869798778972899563548931810267591937093249063102731591367362100033437106123823 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G035082P04LogY * q11EdgeS005G035082P04LogH0)) = N3.frac (-138386192099958518388522203772655157709167011867782713825930370313507743746140627926817376008367357576025980342184117933858135245945240) (690285908732737242587884715042905762161881687577282669771869798778972899563548931810267591937093249063102731591367362100033437106123823) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (999643324811 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (995728284092028797664354029456071605492140561872684564969007925731038986198226875869413299612696264722052706135137943543128392847096214534450321 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (995373132518107627599553653224052449585054119199764059007860222049986369904658254906997697084737792655033373953709231757574076197926210244030061384746214331 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (99868302965 : Int) * (984310325888598857729180778262564801633030653044184112463071779969621405457488676175882312368501337527272143673736772562890869140625 : Int) * (995373132518107627599553653224052449585054119199764059007860222049986369904658254906997697084737792655033373953709231757574076197926210244030061384746214331 : Int) = (98301401837420473563050757884780307927432632009348378474701684896547969016577583540389792397802258299181338394413752115972084835568106689453125 : Int) * 999643324811 * 995728284092028797664354029456071605492140561872684564969007925731038986198226875869413299612696264722052706135137943543128392847096214534450321 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G035082P04LogY) * q11EdgeS005G035082P04LogP6) = N3.frac (98301401837420473563050757884780307927432632009348378474701684896547969016577583540389792397802258299181338394413752115972084835568106689453125) (995373132518107627599553653224052449585054119199764059007860222049986369904658254906997697084737792655033373953709231757574076197926210244030061384746214331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (999643324811 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (999643324811 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (999286776839190448185721 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-99868302965 : Int) * (-99868302965 : Int) * (999286776839190448185721 : Int) = (9973677937109027791225 : Int) * 999643324811 * 999643324811 := by decide +kernel
  have hBridge37 : (q11EdgeS005G035082P04LogY * q11EdgeS005G035082P04LogY) = N3.frac (9973677937109027791225) (999286776839190448185721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G035082P04LogY ^ 2) = (q11EdgeS005G035082P04LogY * q11EdgeS005G035082P04LogY) := pow_two q11EdgeS005G035082P04LogY
  have hBridge39 : (q11EdgeS005G035082P04LogY ^ 2) = N3.frac (9973677937109027791225) (999286776839190448185721) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (999286776839190448185721 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (999286776839190448185721 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 999286776839190448185721 - (9973677937109027791225 : Int) * 1) * (999286776839190448185721 : Int) = (989313098902081420394496 : Int) * 1 * 999286776839190448185721 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G035082P04LogY ^ 2)) = N3.frac (989313098902081420394496) (999286776839190448185721) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (995373132518107627599553653224052449585054119199764059007860222049986369904658254906997697084737792655033373953709231757574076197926210244030061384746214331 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (999286776839190448185721 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (985438515868432364375946330213474361155226997473720471291839325532971695176379695703780480838956280899741289493493557225814098865465971103782559527108345856 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (989313098902081420394496 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (98301401837420473563050757884780307927432632009348378474701684896547969016577583540389792397802258299181338394413752115972084835568106689453125 : Int) * 999286776839190448185721 * (985438515868432364375946330213474361155226997473720471291839325532971695176379695703780480838956280899741289493493557225814098865465971103782559527108345856 : Int) = (98301401837420473563050757884780307927432632009348378474701684896547969016577583540389792397802258299181338394413752115972084835568106689453125 : Int) * 995373132518107627599553653224052449585054119199764059007860222049986369904658254906997697084737792655033373953709231757574076197926210244030061384746214331 * (989313098902081420394496 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G035082P04LogY) * q11EdgeS005G035082P04LogP6) / ((1 : Rat) - (q11EdgeS005G035082P04LogY ^ 2))) = N3.frac (98301401837420473563050757884780307927432632009348378474701684896547969016577583540389792397802258299181338394413752115972084835568106689453125) (985438515868432364375946330213474361155226997473720471291839325532971695176379695703780480838956280899741289493493557225814098865465971103782559527108345856) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (985438515868432364375946330213474361155226997473720471291839325532971695176379695703780480838956280899741289493493557225814098865465971103782559527108345856 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (492719257934216182187973165106737180577613498736860235645919662766485847588189847851890240419478140449870644746746778612907049432732985551891279763554172928 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (98301401837420473563050757884780307927432632009348378474701684896547969016577583540389792397802258299181338394413752115972084835568106689453125 : Int) * (492719257934216182187973165106737180577613498736860235645919662766485847588189847851890240419478140449870644746746778612907049432732985551891279763554172928 : Int) = (98301401837420473563050757884780307927432632009348378474701684896547969016577583540389792397802258299181338394413752115972084835568106689453125 : Int) * 1 * 985438515868432364375946330213474361155226997473720471291839325532971695176379695703780480838956280899741289493493557225814098865465971103782559527108345856 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G035082P04LogY) * q11EdgeS005G035082P04LogP6) / ((1 : Rat) - (q11EdgeS005G035082P04LogY ^ 2)))) = N3.frac (98301401837420473563050757884780307927432632009348378474701684896547969016577583540389792397802258299181338394413752115972084835568106689453125) (492719257934216182187973165106737180577613498736860235645919662766485847588189847851890240419478140449870644746746778612907049432732985551891279763554172928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge61 : (q11EdgeS005G035082P04LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G035082P04LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge62 : (q11EdgeS005G035082P04LogK : Rat) = N3.frac (0) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G035082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((899775021847 : Int) * 549755813888 - (449887510923 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeS005G035082P04LogUp - q11EdgeS005G035082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (899775021846 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (449887510923 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (899775021846 : Int) = (1 : Int) * 1099511627776 * (449887510923 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G035082P04LogUp - q11EdgeS005G035082P04LogDown) / q11EdgeS005G035082P04LogDown) = N3.frac (1) (899775021846) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (690285908732737242587884715042905762161881687577282669771869798778972899563548931810267591937093249063102731591367362100033437106123823 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (492719257934216182187973165106737180577613498736860235645919662766485847588189847851890240419478140449870644746746778612907049432732985551891279763554172928 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (113818148582803938085421801139656288713428718208214714434207442099058230792871854853786645536899450443920118936498505859581528418961319662486885625381013946368 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-138386192099958518388522203772655157709167011867782713825930370313507743746140627926817376008367357576025980342184117933858135245945240 : Int) * 492719257934216182187973165106737180577613498736860235645919662766485847588189847851890240419478140449870644746746778612907049432732985551891279763554172928 - (98301401837420473563050757884780307927432632009348378474701684896547969016577583540389792397802258299181338394413752115972084835568106689453125 : Int) * 690285908732737242587884715042905762161881687577282669771869798778972899563548931810267591937093249063102731591367362100033437106123823) * (113818148582803938085421801139656288713428718208214714434207442099058230792871854853786645536899450443920118936498505859581528418961319662486885625381013946368 : Int) = (-22817878758634157662316949213358434510054580358868833135404232748841870749126710611619033351108055413799182073407016422139781413565715523664207943216132571715 : Int) * 690285908732737242587884715042905762161881687577282669771869798778972899563548931810267591937093249063102731591367362100033437106123823 * 492719257934216182187973165106737180577613498736860235645919662766485847588189847851890240419478140449870644746746778612907049432732985551891279763554172928 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G035082P04LogY * q11EdgeS005G035082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G035082P04LogY) * q11EdgeS005G035082P04LogP6) / ((1 : Rat) - (q11EdgeS005G035082P04LogY ^ 2))))) = N3.frac (-22817878758634157662316949213358434510054580358868833135404232748841870749126710611619033351108055413799182073407016422139781413565715523664207943216132571715) (113818148582803938085421801139656288713428718208214714434207442099058230792871854853786645536899450443920118936498505859581528418961319662486885625381013946368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G035082P04LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (113818148582803938085421801139656288713428718208214714434207442099058230792871854853786645536899450443920118936498505859581528418961319662486885625381013946368 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (113818148582803938085421801139656288713428718208214714434207442099058230792871854853786645536899450443920118936498505859581528418961319662486885625381013946368 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-22817878758634157662316949213358434510054580358868833135404232748841870749126710611619033351108055413799182073407016422139781413565715523664207943216132571715 : Int) * 1 + (0 : Int) * 113818148582803938085421801139656288713428718208214714434207442099058230792871854853786645536899450443920118936498505859581528418961319662486885625381013946368) * (113818148582803938085421801139656288713428718208214714434207442099058230792871854853786645536899450443920118936498505859581528418961319662486885625381013946368 : Int) = (-22817878758634157662316949213358434510054580358868833135404232748841870749126710611619033351108055413799182073407016422139781413565715523664207943216132571715 : Int) * 113818148582803938085421801139656288713428718208214714434207442099058230792871854853786645536899450443920118936498505859581528418961319662486885625381013946368 * 1 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G035082P04LogY * q11EdgeS005G035082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G035082P04LogY) * q11EdgeS005G035082P04LogP6) / ((1 : Rat) - (q11EdgeS005G035082P04LogY ^ 2))))) + ((q11EdgeS005G035082P04LogK : Rat) * L2.lo)) = N3.frac (-22817878758634157662316949213358434510054580358868833135404232748841870749126710611619033351108055413799182073407016422139781413565715523664207943216132571715) (113818148582803938085421801139656288713428718208214714434207442099058230792871854853786645536899450443920118936498505859581528418961319662486885625381013946368) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (690285908732737242587884715042905762161881687577282669771869798778972899563548931810267591937093249063102731591367362100033437106123823 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (492719257934216182187973165106737180577613498736860235645919662766485847588189847851890240419478140449870644746746778612907049432732985551891279763554172928 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (113818148582803938085421801139656288713428718208214714434207442099058230792871854853786645536899450443920118936498505859581528418961319662486885625381013946368 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-138386192099958518388522203772655157709167011867782713825930370313507743746140627926817376008367357576025980342184117933858135245945240 : Int) * 492719257934216182187973165106737180577613498736860235645919662766485847588189847851890240419478140449870644746746778612907049432732985551891279763554172928 + (98301401837420473563050757884780307927432632009348378474701684896547969016577583540389792397802258299181338394413752115972084835568106689453125 : Int) * 690285908732737242587884715042905762161881687577282669771869798778972899563548931810267591937093249063102731591367362100033437106123823) * (113818148582803938085421801139656288713428718208214714434207442099058230792871854853786645536899450443920118936498505859581528418961319662486885625381013946368 : Int) = (-22817878758588742414668060954572305059911811856606359259415913797986558570704505449933374507512395329711397430072794643801562260088136420470175477925605227965 : Int) * 690285908732737242587884715042905762161881687577282669771869798778972899563548931810267591937093249063102731591367362100033437106123823 * 492719257934216182187973165106737180577613498736860235645919662766485847588189847851890240419478140449870644746746778612907049432732985551891279763554172928 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G035082P04LogY * q11EdgeS005G035082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G035082P04LogY) * q11EdgeS005G035082P04LogP6) / ((1 : Rat) - (q11EdgeS005G035082P04LogY ^ 2))))) = N3.frac (-22817878758588742414668060954572305059911811856606359259415913797986558570704505449933374507512395329711397430072794643801562260088136420470175477925605227965) (113818148582803938085421801139656288713428718208214714434207442099058230792871854853786645536899450443920118936498505859581528418961319662486885625381013946368) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (113818148582803938085421801139656288713428718208214714434207442099058230792871854853786645536899450443920118936498505859581528418961319662486885625381013946368 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (899775021846 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (113818148582803938085421801139656288713428718208214714434207442099058230792871854853786645536899450443920118936498505859581528418961319662486885625381013946368 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-22817878758588742414668060954572305059911811856606359259415913797986558570704505449933374507512395329711397430072794643801562260088136420470175477925605227965 : Int) * 899775021846 + (1 : Int) * 113818148582803938085421801139656288713428718208214714434207442099058230792871854853786645536899450443920118936498505859581528418961319662486885625381013946368) * (113818148582803938085421801139656288713428718208214714434207442099058230792871854853786645536899450443920118936498505859581528418961319662486885625381013946368 : Int) = (-22817878758462246184144466404749321240949569318567095852228043140313267965199405104926623133184039771977915241527582531909372868892768591440745090678181543357 : Int) * 113818148582803938085421801139656288713428718208214714434207442099058230792871854853786645536899450443920118936498505859581528418961319662486885625381013946368 * 899775021846 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G035082P04LogY * q11EdgeS005G035082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G035082P04LogY) * q11EdgeS005G035082P04LogP6) / ((1 : Rat) - (q11EdgeS005G035082P04LogY ^ 2))))) + ((q11EdgeS005G035082P04LogUp - q11EdgeS005G035082P04LogDown) / q11EdgeS005G035082P04LogDown)) = N3.frac (-22817878758462246184144466404749321240949569318567095852228043140313267965199405104926623133184039771977915241527582531909372868892768591440745090678181543357) (113818148582803938085421801139656288713428718208214714434207442099058230792871854853786645536899450443920118936498505859581528418961319662486885625381013946368) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G035082P04LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (113818148582803938085421801139656288713428718208214714434207442099058230792871854853786645536899450443920118936498505859581528418961319662486885625381013946368 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (113818148582803938085421801139656288713428718208214714434207442099058230792871854853786645536899450443920118936498505859581528418961319662486885625381013946368 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-22817878758462246184144466404749321240949569318567095852228043140313267965199405104926623133184039771977915241527582531909372868892768591440745090678181543357 : Int) * 1 + (0 : Int) * 113818148582803938085421801139656288713428718208214714434207442099058230792871854853786645536899450443920118936498505859581528418961319662486885625381013946368) * (113818148582803938085421801139656288713428718208214714434207442099058230792871854853786645536899450443920118936498505859581528418961319662486885625381013946368 : Int) = (-22817878758462246184144466404749321240949569318567095852228043140313267965199405104926623133184039771977915241527582531909372868892768591440745090678181543357 : Int) * 113818148582803938085421801139656288713428718208214714434207442099058230792871854853786645536899450443920118936498505859581528418961319662486885625381013946368 * 1 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G035082P04LogY * q11EdgeS005G035082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G035082P04LogY) * q11EdgeS005G035082P04LogP6) / ((1 : Rat) - (q11EdgeS005G035082P04LogY ^ 2))))) + ((q11EdgeS005G035082P04LogUp - q11EdgeS005G035082P04LogDown) / q11EdgeS005G035082P04LogDown)) + ((q11EdgeS005G035082P04LogK : Rat) * L2.hi)) = N3.frac (-22817878758462246184144466404749321240949569318567095852228043140313267965199405104926623133184039771977915241527582531909372868892768591440745090678181543357) (113818148582803938085421801139656288713428718208214714434207442099058230792871854853786645536899450443920118936498505859581528418961319662486885625381013946368) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (113818148582803938085421801139656288713428718208214714434207442099058230792871854853786645536899450443920118936498505859581528418961319662486885625381013946368 : Nat) := by decide +kernel
  have hInt114 : (-220426384797 : Int) * 113818148582803938085421801139656288713428718208214714434207442099058230792871854853786645536899450443920118936498505859581528418961319662486885625381013946368 ≤ (-22817878758634157662316949213358434510054580358868833135404232748841870749126710611619033351108055413799182073407016422139781413565715523664207943216132571715 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (-22817878758634157662316949213358434510054580358868833135404232748841870749126710611619033351108055413799182073407016422139781413565715523664207943216132571715 : Int) * 1099511627776 < ((-220426384797 : Int)+1) * 113818148582803938085421801139656288713428718208214714434207442099058230792871854853786645536899450443920118936498505859581528418961319662486885625381013946368 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G035082P04LogY * q11EdgeS005G035082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G035082P04LogY) * q11EdgeS005G035082P04LogP6) / ((1 : Rat) - (q11EdgeS005G035082P04LogY ^ 2))))) + ((q11EdgeS005G035082P04LogK : Rat) * L2.lo))) = N3.frac (-220426384797) 1099511627776 := root129_rdn_cert (-220426384797 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (113818148582803938085421801139656288713428718208214714434207442099058230792871854853786645536899450443920118936498505859581528418961319662486885625381013946368 : Nat) := by decide +kernel
  have hInt118 : ((-220426384794 : Int)-1) * 113818148582803938085421801139656288713428718208214714434207442099058230792871854853786645536899450443920118936498505859581528418961319662486885625381013946368 < (-22817878758462246184144466404749321240949569318567095852228043140313267965199405104926623133184039771977915241527582531909372868892768591440745090678181543357 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (-22817878758462246184144466404749321240949569318567095852228043140313267965199405104926623133184039771977915241527582531909372868892768591440745090678181543357 : Int) * 1099511627776 ≤ (-220426384794 : Int) * 113818148582803938085421801139656288713428718208214714434207442099058230792871854853786645536899450443920118936498505859581528418961319662486885625381013946368 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G035082P04LogY * q11EdgeS005G035082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G035082P04LogY) * q11EdgeS005G035082P04LogP6) / ((1 : Rat) - (q11EdgeS005G035082P04LogY ^ 2))))) + ((q11EdgeS005G035082P04LogUp - q11EdgeS005G035082P04LogDown) / q11EdgeS005G035082P04LogDown)) + ((q11EdgeS005G035082P04LogK : Rat) * L2.hi))) = N3.frac (-220426384794) 1099511627776 := root129_rup_cert (-220426384794 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G035082P04LogPositive.lo = N3.frac (-220426384797) (1099511627776) := by simp only [q11EdgeS005G035082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G035082P04LogPositive.hi = N3.frac (-110213192397) (549755813888) := by simp only [q11EdgeS005G035082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (-220426384797 : Int) * 1099511627776 = (-220426384797 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G035082P04LogY * q11EdgeS005G035082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G035082P04LogY) * q11EdgeS005G035082P04LogP6) / ((1 : Rat) - (q11EdgeS005G035082P04LogY ^ 2))))) + ((q11EdgeS005G035082P04LogK : Rat) * L2.lo))) = q11EdgeS005G035082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (-220426384794 : Int) * 549755813888 = (-110213192397 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G035082P04LogY * q11EdgeS005G035082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G035082P04LogY) * q11EdgeS005G035082P04LogP6) / ((1 : Rat) - (q11EdgeS005G035082P04LogY ^ 2))))) + ((q11EdgeS005G035082P04LogUp - q11EdgeS005G035082P04LogDown) / q11EdgeS005G035082P04LogDown)) + ((q11EdgeS005G035082P04LogK : Rat) * L2.hi))) = q11EdgeS005G035082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G035082P04LogValue : QI := ⟨((-220426384797 : Rat) / 1099511627776), ((-110213192397 : Rat) / 549755813888)⟩
theorem q11EdgeS005G035082P04LogValue_exact : logI q11EdgeS005G035082P04LogArgument = q11EdgeS005G035082P04LogValue := by
  refine q11LogI082_exact q11EdgeS005G035082P04LogArgument q11EdgeS005G035082P04LogK q11EdgeS005G035082P04LogPositive q11EdgeS005G035082P04LogValue q11EdgeS005G035082P04LogK_exact q11EdgeS005G035082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082P04LogArgument = N3.frac (54144922189025410253006683049169901786361) (66164285611861082016257581382184025000000) := by simp only [q11EdgeS005G035082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (66164285611861082016257581382184025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 66164285611861082016257581382184025000000 < (54144922189025410253006683049169901786361 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G035082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G035082P04LogPositive.lo = N3.frac (-220426384797) (1099511627776) := by simp only [q11EdgeS005G035082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G035082P04LogPositive.hi = N3.frac (-110213192397) (549755813888) := by simp only [q11EdgeS005G035082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G035082P04LogValue.lo = N3.frac (-220426384797) (1099511627776) := by simp only [q11EdgeS005G035082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G035082P04LogValue.hi = N3.frac (-110213192397) (549755813888) := by simp only [q11EdgeS005G035082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-220426384797 : Int) * 1099511627776 = (-220426384797 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G035082P04LogPositive.lo = q11EdgeS005G035082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-110213192397 : Int) * 549755813888 = (-110213192397 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G035082P04LogPositive.hi = q11EdgeS005G035082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G035082P04AtanMagnitude : Rat := ((223563843796455452981 : Rat) / 64530070013750000000)
def q11EdgeS005G035082P04AtanReduced : Rat := ((64530070013750000000 : Rat) / 223563843796455452981)
def q11EdgeS005G035082P04AtanRatio : Rat := ((34556436258544547019 : Rat) / 958785445199571811924)
def q11EdgeS005G035082P04AtanDown : Rat := ((4953559171 : Rat) / 137438953472)
def q11EdgeS005G035082P04AtanUp : Rat := ((39628473369 : Rat) / 1099511627776)
def q11EdgeS005G035082P04AtanIndex : Nat := 1
theorem q11EdgeS005G035082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G035082P04AtanArgument = q11EdgeS005G035082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS005G035082P04AtanArgument = N3.frac (-223563843796455452981) (64530070013750000000) := by simp only [q11EdgeS005G035082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (64530070013750000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-223563843796455452981 : Int) * 1 < (0 : Int) * 64530070013750000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G035082P04AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G035082P04AtanArgument) = N3.frac (223563843796455452981) (64530070013750000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-223563843796455452981) (64530070013750000000))
  have hBridge8 : q11EdgeS005G035082P04AtanMagnitude = N3.frac (223563843796455452981) (64530070013750000000) := by simp only [q11EdgeS005G035082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (64530070013750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (64530070013750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (223563843796455452981 : Int) * 64530070013750000000 = (223563843796455452981 : Int) * 64530070013750000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G035082P04AtanArgument) = q11EdgeS005G035082P04AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G035082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS005G035082P04AtanMagnitude = q11EdgeS005G035082P04AtanReduced := by
  have hBridge1 : q11EdgeS005G035082P04AtanMagnitude = N3.frac (223563843796455452981) (64530070013750000000) := by simp only [q11EdgeS005G035082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (64530070013750000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 64530070013750000000 < (223563843796455452981 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G035082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (64530070013750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (223563843796455452981 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (223563843796455452981 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 64530070013750000000 * (223563843796455452981 : Int) = (64530070013750000000 : Int) * 1 * (223563843796455452981 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G035082P04AtanMagnitude) = N3.frac (64530070013750000000) (223563843796455452981) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G035082P04AtanReduced = N3.frac (64530070013750000000) (223563843796455452981) := by simp only [q11EdgeS005G035082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (223563843796455452981 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (223563843796455452981 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (64530070013750000000 : Int) * 223563843796455452981 = (64530070013750000000 : Int) * 223563843796455452981 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G035082P04AtanMagnitude) = q11EdgeS005G035082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G035082P04AtanIndex_exact : atIdx q11EdgeS005G035082P04AtanReduced = q11EdgeS005G035082P04AtanIndex := by
  have hBridge1 : q11EdgeS005G035082P04AtanReduced = N3.frac (64530070013750000000) (223563843796455452981) := by simp only [q11EdgeS005G035082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (223563843796455452981 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 223563843796455452981 ≤ (64530070013750000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G035082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (223563843796455452981 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (64530070013750000000 : Int) * 8 < (3 : Int) * 223563843796455452981 := by decide +kernel
  have hBridge25 : q11EdgeS005G035082P04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G035082P04AtanIndex]
theorem q11EdgeS005G035082P04AtanRatio_exact : (q11EdgeS005G035082P04AtanReduced - (q11EdgeS005G035082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS005G035082P04AtanReduced * ((q11EdgeS005G035082P04AtanIndex : Rat) / 4)) = q11EdgeS005G035082P04AtanRatio := by
  have hBridge1 : q11EdgeS005G035082P04AtanReduced = N3.frac (64530070013750000000) (223563843796455452981) := by simp only [q11EdgeS005G035082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G035082P04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G035082P04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G035082P04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G035082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (223563843796455452981 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (894255375185821811924 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((64530070013750000000 : Int) * 4 - (1 : Int) * 223563843796455452981) * (894255375185821811924 : Int) = (34556436258544547019 : Int) * 223563843796455452981 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G035082P04AtanReduced - ((q11EdgeS005G035082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (34556436258544547019) (894255375185821811924) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (223563843796455452981 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (223563843796455452981 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (64530070013750000000 : Int) * (1 : Int) * (223563843796455452981 : Int) = (16132517503437500000 : Int) * 223563843796455452981 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G035082P04AtanReduced * ((q11EdgeS005G035082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (16132517503437500000) (223563843796455452981) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (223563843796455452981 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (223563843796455452981 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 223563843796455452981 + (16132517503437500000 : Int) * 1) * (223563843796455452981 : Int) = (239696361299892952981 : Int) * 1 * 223563843796455452981 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G035082P04AtanReduced * ((q11EdgeS005G035082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (239696361299892952981) (223563843796455452981) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (894255375185821811924 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (223563843796455452981 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (958785445199571811924 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (239696361299892952981 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (34556436258544547019 : Int) * 223563843796455452981 * (958785445199571811924 : Int) = (34556436258544547019 : Int) * 894255375185821811924 * (239696361299892952981 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G035082P04AtanReduced - ((q11EdgeS005G035082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G035082P04AtanReduced * ((q11EdgeS005G035082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (34556436258544547019) (958785445199571811924) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G035082P04AtanRatio = N3.frac (34556436258544547019) (958785445199571811924) := by simp only [q11EdgeS005G035082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (958785445199571811924 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (958785445199571811924 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (34556436258544547019 : Int) * 958785445199571811924 = (34556436258544547019 : Int) * 958785445199571811924 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G035082P04AtanReduced - ((q11EdgeS005G035082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G035082P04AtanReduced * ((q11EdgeS005G035082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G035082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G035082P04AtanDown_exact : rdn q11EdgeS005G035082P04AtanRatio = q11EdgeS005G035082P04AtanDown := by
  have hBridge1 : q11EdgeS005G035082P04AtanRatio = N3.frac (34556436258544547019) (958785445199571811924) := by simp only [q11EdgeS005G035082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (958785445199571811924 : Nat) := by decide +kernel
  have hInt3 : (39628473368 : Int) * 958785445199571811924 ≤ (34556436258544547019 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (34556436258544547019 : Int) * 1099511627776 < ((39628473368 : Int)+1) * 958785445199571811924 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G035082P04AtanRatio) = N3.frac (39628473368) 1099511627776 := root129_rdn_cert (39628473368 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G035082P04AtanDown = N3.frac (4953559171) (137438953472) := by simp only [q11EdgeS005G035082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (39628473368 : Int) * 137438953472 = (4953559171 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G035082P04AtanRatio) = q11EdgeS005G035082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G035082P04AtanUp_exact : rup q11EdgeS005G035082P04AtanRatio = q11EdgeS005G035082P04AtanUp := by
  have hBridge1 : q11EdgeS005G035082P04AtanRatio = N3.frac (34556436258544547019) (958785445199571811924) := by simp only [q11EdgeS005G035082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (958785445199571811924 : Nat) := by decide +kernel
  have hInt3 : ((39628473369 : Int)-1) * 958785445199571811924 < (34556436258544547019 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (34556436258544547019 : Int) * 1099511627776 ≤ (39628473369 : Int) * 958785445199571811924 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G035082P04AtanRatio) = N3.frac (39628473369) 1099511627776 := root129_rup_cert (39628473369 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G035082P04AtanUp = N3.frac (39628473369) (1099511627776) := by simp only [q11EdgeS005G035082P04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (39628473369 : Int) * 1099511627776 = (39628473369 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G035082P04AtanRatio) = q11EdgeS005G035082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G035082P04AtanH0 : Rat := ((757218129112381935744080841706237545185185010636416517483735077280992350325412749830634010099821089591894615384647 : Rat) / (315 * 2 ^ 370))
def q11EdgeS005G035082P04AtanH1 : Rat := ((13357639054456246045688719821068609816785483206511574624352448600591503735155476387962380593 : Rat) / (315 * 2 ^ 296))
def q11EdgeS005G035082P04AtanH2 : Rat := ((424225566397591176640444043051794387608178610386718722263258759754007 : Rat) / (315 * 2 ^ 222))
def q11EdgeS005G035082P04AtanH3 : Rat := ((3208066222240544423142933499419075450248090669 : Rat) / (63 * 2 ^ 148))
def q11EdgeS005G035082P04AtanH4 : Rat := ((18869389591829000503405 : Rat) / (9 * 2 ^ 74))
def q11EdgeS005G035082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G035082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G035082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G035082P04AtanP1 : Rat := ((24537748460598207241 : Rat) / (1 * 2 ^ 74))
def q11EdgeS005G035082P04AtanP2 : Rat := ((602101099515589689213575049623184832081 : Rat) / (1 * 2 ^ 148))
def q11EdgeS005G035082P04AtanP3 : Rat := ((14774205327763148880036567129458227383872439833292223298521 : Rat) / (1 * 2 ^ 222))
def q11EdgeS005G035082P04AtanP4 : Rat := ((362525734037882038282956693817549154424570285383865889101872028873824166790561 : Rat) / (1 * 2 ^ 296))
def q11EdgeS005G035082P04AtanP5 : Rat := ((8895565272315275085689582861572962186086879543389920862186056199049397317303554012220965320652201 : Rat) / (1 * 2 ^ 370))
def q11EdgeS005G035082P04AtanP6 : Rat := ((218277143066905013427043064290770750005354008571557894613578397077874464394097700607798773581692135230184493480787441 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS005G035082P04AtanH6_exact : hsum (-q11EdgeS005G035082P04AtanDown ^ 2) 6 0 = q11EdgeS005G035082P04AtanH6 := by
  have hBridge1 : q11EdgeS005G035082P04AtanDown = N3.frac (4953559171) (137438953472) := by simp only [q11EdgeS005G035082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4953559171 : Int) * (4953559171 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (24537748460598207241 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G035082P04AtanDown * q11EdgeS005G035082P04AtanDown) = N3.frac (24537748460598207241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P04AtanDown ^ 2) = (q11EdgeS005G035082P04AtanDown * q11EdgeS005G035082P04AtanDown) := pow_two q11EdgeS005G035082P04AtanDown
  have hBridge8 : (q11EdgeS005G035082P04AtanDown ^ 2) = N3.frac (24537748460598207241) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082P04AtanDown ^ 2)) = N3.frac (-24537748460598207241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (24537748460598207241) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082P04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G035082P04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G035082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G035082P04AtanH5_exact : hsum (-q11EdgeS005G035082P04AtanDown ^ 2) 5 1 = q11EdgeS005G035082P04AtanH5 := by
  have hBridge1 : q11EdgeS005G035082P04AtanDown = N3.frac (4953559171) (137438953472) := by simp only [q11EdgeS005G035082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4953559171 : Int) * (4953559171 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (24537748460598207241 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G035082P04AtanDown * q11EdgeS005G035082P04AtanDown) = N3.frac (24537748460598207241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P04AtanDown ^ 2) = (q11EdgeS005G035082P04AtanDown * q11EdgeS005G035082P04AtanDown) := pow_two q11EdgeS005G035082P04AtanDown
  have hBridge8 : (q11EdgeS005G035082P04AtanDown ^ 2) = N3.frac (24537748460598207241) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082P04AtanDown ^ 2)) = N3.frac (-24537748460598207241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (24537748460598207241) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082P04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G035082P04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G035082P04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G035082P04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-24537748460598207241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G035082P04AtanDown ^ 2)) * q11EdgeS005G035082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G035082P04AtanDown ^ 2)) * q11EdgeS005G035082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G035082P04AtanDown ^ 2)) * q11EdgeS005G035082P04AtanH6)) = q11EdgeS005G035082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G035082P04AtanDown ^ 2) 5 0 q11EdgeS005G035082P04AtanH6 q11EdgeS005G035082P04AtanH5 q11EdgeS005G035082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3fedd6043b4c435c : q11EdgeS005G035082P04AtanH4 = N3.frac (18869389591829000503405) (((9 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G035082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P04AtanH4_exact : hsum (-q11EdgeS005G035082P04AtanDown ^ 2) 4 2 = q11EdgeS005G035082P04AtanH4 := by
  have hBridge1 : q11EdgeS005G035082P04AtanDown = N3.frac (4953559171) (137438953472) := by simp only [q11EdgeS005G035082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4953559171 : Int) * (4953559171 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (24537748460598207241 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G035082P04AtanDown * q11EdgeS005G035082P04AtanDown) = N3.frac (24537748460598207241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P04AtanDown ^ 2) = (q11EdgeS005G035082P04AtanDown * q11EdgeS005G035082P04AtanDown) := pow_two q11EdgeS005G035082P04AtanDown
  have hBridge8 : (q11EdgeS005G035082P04AtanDown ^ 2) = N3.frac (24537748460598207241) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082P04AtanDown ^ 2)) = N3.frac (-24537748460598207241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (24537748460598207241) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082P04AtanH4 = N3.frac (18869389591829000503405) (((9 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_3fedd6043b4c435c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G035082P04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G035082P04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-24537748460598207241 : Int) * (1 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (-2230704405508927931 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G035082P04AtanDown ^ 2)) * q11EdgeS005G035082P04AtanH5) = N3.frac (-2230704405508927931) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 74 : Nat) : Int) + (-2230704405508927931 : Int) * 9) * (((9 * 2 ^ 74 : Nat) : Int) : Int) = (18869389591829000503405 : Int) * 9 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G035082P04AtanDown ^ 2)) * q11EdgeS005G035082P04AtanH5)) = N3.frac (18869389591829000503405) (((9 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (18869389591829000503405 : Int) * ((9 * 2 ^ 74 : Nat) : Int) = (18869389591829000503405 : Int) * ((9 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G035082P04AtanDown ^ 2)) * q11EdgeS005G035082P04AtanH5)) = q11EdgeS005G035082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G035082P04AtanDown ^ 2) 4 1 q11EdgeS005G035082P04AtanH5 q11EdgeS005G035082P04AtanH4 q11EdgeS005G035082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_efa7efd3dc597f54 : q11EdgeS005G035082P04AtanH3 = N3.frac (3208066222240544423142933499419075450248090669) (((63 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G035082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P04AtanH3_exact : hsum (-q11EdgeS005G035082P04AtanDown ^ 2) 3 3 = q11EdgeS005G035082P04AtanH3 := by
  have hBridge1 : q11EdgeS005G035082P04AtanDown = N3.frac (4953559171) (137438953472) := by simp only [q11EdgeS005G035082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4953559171 : Int) * (4953559171 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (24537748460598207241 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G035082P04AtanDown * q11EdgeS005G035082P04AtanDown) = N3.frac (24537748460598207241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P04AtanDown ^ 2) = (q11EdgeS005G035082P04AtanDown * q11EdgeS005G035082P04AtanDown) := pow_two q11EdgeS005G035082P04AtanDown
  have hBridge8 : (q11EdgeS005G035082P04AtanDown ^ 2) = N3.frac (24537748460598207241) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082P04AtanDown ^ 2)) = N3.frac (-24537748460598207241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (24537748460598207241) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082P04AtanH3 = N3.frac (3208066222240544423142933499419075450248090669) (((63 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_efa7efd3dc597f54
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G035082P04AtanH4 = N3.frac (18869389591829000503405) (((9 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_3fedd6043b4c435c
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-24537748460598207241 : Int) * (18869389591829000503405 : Int) * (((9 * 2 ^ 148 : Nat) : Int) : Int) = (-463012335409329891172847406041229516155605 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((9 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G035082P04AtanDown ^ 2)) * q11EdgeS005G035082P04AtanH4) = N3.frac (-463012335409329891172847406041229516155605) (((9 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((9 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 148 : Nat) : Int) + (-463012335409329891172847406041229516155605 : Int) * 7) * (((63 * 2 ^ 148 : Nat) : Int) : Int) = (3208066222240544423142933499419075450248090669 : Int) * 7 * ((9 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G035082P04AtanDown ^ 2)) * q11EdgeS005G035082P04AtanH4)) = N3.frac (3208066222240544423142933499419075450248090669) (((63 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (3208066222240544423142933499419075450248090669 : Int) * ((63 * 2 ^ 148 : Nat) : Int) = (3208066222240544423142933499419075450248090669 : Int) * ((63 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G035082P04AtanDown ^ 2)) * q11EdgeS005G035082P04AtanH4)) = q11EdgeS005G035082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G035082P04AtanDown ^ 2) 3 2 q11EdgeS005G035082P04AtanH4 q11EdgeS005G035082P04AtanH3 q11EdgeS005G035082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b1d7e020198f1e04 : q11EdgeS005G035082P04AtanH2 = N3.frac (424225566397591176640444043051794387608178610386718722263258759754007) (((315 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G035082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P04AtanH2_exact : hsum (-q11EdgeS005G035082P04AtanDown ^ 2) 2 4 = q11EdgeS005G035082P04AtanH2 := by
  have hBridge1 : q11EdgeS005G035082P04AtanDown = N3.frac (4953559171) (137438953472) := by simp only [q11EdgeS005G035082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4953559171 : Int) * (4953559171 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (24537748460598207241 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G035082P04AtanDown * q11EdgeS005G035082P04AtanDown) = N3.frac (24537748460598207241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P04AtanDown ^ 2) = (q11EdgeS005G035082P04AtanDown * q11EdgeS005G035082P04AtanDown) := pow_two q11EdgeS005G035082P04AtanDown
  have hBridge8 : (q11EdgeS005G035082P04AtanDown ^ 2) = N3.frac (24537748460598207241) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082P04AtanDown ^ 2)) = N3.frac (-24537748460598207241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (24537748460598207241) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082P04AtanH2 = N3.frac (424225566397591176640444043051794387608178610386718722263258759754007) (((315 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_b1d7e020198f1e04
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G035082P04AtanH3 = N3.frac (3208066222240544423142933499419075450248090669) (((63 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_efa7efd3dc597f54
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-24537748460598207241 : Int) * (3208066222240544423142933499419075450248090669 : Int) * (((63 * 2 ^ 222 : Nat) : Int) : Int) = (-78718722006280025112288913752959100321282853659058862824620334229 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((63 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G035082P04AtanDown ^ 2)) * q11EdgeS005G035082P04AtanH3) = N3.frac (-78718722006280025112288913752959100321282853659058862824620334229) (((63 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((63 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 222 : Nat) : Int) + (-78718722006280025112288913752959100321282853659058862824620334229 : Int) * 5) * (((315 * 2 ^ 222 : Nat) : Int) : Int) = (424225566397591176640444043051794387608178610386718722263258759754007 : Int) * 5 * ((63 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G035082P04AtanDown ^ 2)) * q11EdgeS005G035082P04AtanH3)) = N3.frac (424225566397591176640444043051794387608178610386718722263258759754007) (((315 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (424225566397591176640444043051794387608178610386718722263258759754007 : Int) * ((315 * 2 ^ 222 : Nat) : Int) = (424225566397591176640444043051794387608178610386718722263258759754007 : Int) * ((315 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G035082P04AtanDown ^ 2)) * q11EdgeS005G035082P04AtanH3)) = q11EdgeS005G035082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G035082P04AtanDown ^ 2) 2 3 q11EdgeS005G035082P04AtanH3 q11EdgeS005G035082P04AtanH2 q11EdgeS005G035082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_238bbe81b454495b : q11EdgeS005G035082P04AtanH1 = N3.frac (13357639054456246045688719821068609816785483206511574624352448600591503735155476387962380593) (((315 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G035082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P04AtanH1_exact : hsum (-q11EdgeS005G035082P04AtanDown ^ 2) 1 5 = q11EdgeS005G035082P04AtanH1 := by
  have hBridge1 : q11EdgeS005G035082P04AtanDown = N3.frac (4953559171) (137438953472) := by simp only [q11EdgeS005G035082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4953559171 : Int) * (4953559171 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (24537748460598207241 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G035082P04AtanDown * q11EdgeS005G035082P04AtanDown) = N3.frac (24537748460598207241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P04AtanDown ^ 2) = (q11EdgeS005G035082P04AtanDown * q11EdgeS005G035082P04AtanDown) := pow_two q11EdgeS005G035082P04AtanDown
  have hBridge8 : (q11EdgeS005G035082P04AtanDown ^ 2) = N3.frac (24537748460598207241) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082P04AtanDown ^ 2)) = N3.frac (-24537748460598207241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (24537748460598207241) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082P04AtanH1 = N3.frac (13357639054456246045688719821068609816785483206511574624352448600591503735155476387962380593) (((315 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_238bbe81b454495b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G035082P04AtanH2 = N3.frac (424225566397591176640444043051794387608178610386718722263258759754007) (((315 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_b1d7e020198f1e04
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-24537748460598207241 : Int) * (424225566397591176640444043051794387608178610386718722263258759754007 : Int) * (((315 * 2 ^ 296 : Nat) : Int) : Int) = (-10409540238818895447955009117934365114778126921132020447223098296623544541420746366164687 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((315 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G035082P04AtanDown ^ 2)) * q11EdgeS005G035082P04AtanH2) = N3.frac (-10409540238818895447955009117934365114778126921132020447223098296623544541420746366164687) (((315 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((315 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 296 : Nat) : Int) + (-10409540238818895447955009117934365114778126921132020447223098296623544541420746366164687 : Int) * 3) * (((315 * 2 ^ 296 : Nat) : Int) : Int) = (13357639054456246045688719821068609816785483206511574624352448600591503735155476387962380593 : Int) * 3 * ((315 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G035082P04AtanDown ^ 2)) * q11EdgeS005G035082P04AtanH2)) = N3.frac (13357639054456246045688719821068609816785483206511574624352448600591503735155476387962380593) (((315 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (13357639054456246045688719821068609816785483206511574624352448600591503735155476387962380593 : Int) * ((315 * 2 ^ 296 : Nat) : Int) = (13357639054456246045688719821068609816785483206511574624352448600591503735155476387962380593 : Int) * ((315 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G035082P04AtanDown ^ 2)) * q11EdgeS005G035082P04AtanH2)) = q11EdgeS005G035082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G035082P04AtanDown ^ 2) 1 4 q11EdgeS005G035082P04AtanH2 q11EdgeS005G035082P04AtanH1 q11EdgeS005G035082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a9bb264359ad3ea2 : q11EdgeS005G035082P04AtanH0 = N3.frac (757218129112381935744080841706237545185185010636416517483735077280992350325412749830634010099821089591894615384647) (((315 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G035082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P04AtanH0_exact : hsum (-q11EdgeS005G035082P04AtanDown ^ 2) 0 6 = q11EdgeS005G035082P04AtanH0 := by
  have hBridge1 : q11EdgeS005G035082P04AtanDown = N3.frac (4953559171) (137438953472) := by simp only [q11EdgeS005G035082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4953559171 : Int) * (4953559171 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (24537748460598207241 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G035082P04AtanDown * q11EdgeS005G035082P04AtanDown) = N3.frac (24537748460598207241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P04AtanDown ^ 2) = (q11EdgeS005G035082P04AtanDown * q11EdgeS005G035082P04AtanDown) := pow_two q11EdgeS005G035082P04AtanDown
  have hBridge8 : (q11EdgeS005G035082P04AtanDown ^ 2) = N3.frac (24537748460598207241) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082P04AtanDown ^ 2)) = N3.frac (-24537748460598207241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (24537748460598207241) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082P04AtanH0 = N3.frac (757218129112381935744080841706237545185185010636416517483735077280992350325412749830634010099821089591894615384647) (((315 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_a9bb264359ad3ea2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G035082P04AtanH1 = N3.frac (13357639054456246045688719821068609816785483206511574624352448600591503735155476387962380593) (((315 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_238bbe81b454495b
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-24537748460598207241 : Int) * (13357639054456246045688719821068609816785483206511574624352448600591503735155476387962380593 : Int) * (((315 * 2 ^ 370 : Nat) : Int) : Int) = (-327766387145710243950019594131006365115152339451140011608698496436992815555349693016738819169903258086330473913 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((315 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G035082P04AtanDown ^ 2)) * q11EdgeS005G035082P04AtanH1) = N3.frac (-327766387145710243950019594131006365115152339451140011608698496436992815555349693016738819169903258086330473913) (((315 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((315 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 370 : Nat) : Int) + (-327766387145710243950019594131006365115152339451140011608698496436992815555349693016738819169903258086330473913 : Int) * 1) * (((315 * 2 ^ 370 : Nat) : Int) : Int) = (757218129112381935744080841706237545185185010636416517483735077280992350325412749830634010099821089591894615384647 : Int) * 1 * ((315 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G035082P04AtanDown ^ 2)) * q11EdgeS005G035082P04AtanH1)) = N3.frac (757218129112381935744080841706237545185185010636416517483735077280992350325412749830634010099821089591894615384647) (((315 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (757218129112381935744080841706237545185185010636416517483735077280992350325412749830634010099821089591894615384647 : Int) * ((315 * 2 ^ 370 : Nat) : Int) = (757218129112381935744080841706237545185185010636416517483735077280992350325412749830634010099821089591894615384647 : Int) * ((315 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G035082P04AtanDown ^ 2)) * q11EdgeS005G035082P04AtanH1)) = q11EdgeS005G035082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G035082P04AtanDown ^ 2) 0 5 q11EdgeS005G035082P04AtanH1 q11EdgeS005G035082P04AtanH0 q11EdgeS005G035082P04AtanH1_exact hBridge33
theorem q11EdgeS005G035082P04AtanP0_exact : (q11EdgeS005G035082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G035082P04AtanP0 := by
  have hBridge1 : q11EdgeS005G035082P04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G035082P04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G035082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8bdbcec6532b13fb : q11EdgeS005G035082P04AtanP1 = N3.frac (24537748460598207241) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G035082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P04AtanP1_exact : (q11EdgeS005G035082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G035082P04AtanP1 := by
  have hBridge1 : q11EdgeS005G035082P04AtanP1 = N3.frac (24537748460598207241) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_8bdbcec6532b13fb
  have hBridge2 : q11EdgeS005G035082P04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G035082P04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082P04AtanDown = N3.frac (4953559171) (137438953472) := by simp only [q11EdgeS005G035082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4953559171 : Int) * (4953559171 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (24537748460598207241 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G035082P04AtanDown * q11EdgeS005G035082P04AtanDown) = N3.frac (24537748460598207241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P04AtanDown ^ 2) = (q11EdgeS005G035082P04AtanDown * q11EdgeS005G035082P04AtanDown) := pow_two q11EdgeS005G035082P04AtanDown
  have hBridge10 : (q11EdgeS005G035082P04AtanDown ^ 2) = N3.frac (24537748460598207241) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (24537748460598207241 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (24537748460598207241 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G035082P04AtanP0 * (q11EdgeS005G035082P04AtanDown ^ 2)) = N3.frac (24537748460598207241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24537748460598207241 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (24537748460598207241 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082P04AtanP0 * (q11EdgeS005G035082P04AtanDown ^ 2)) = q11EdgeS005G035082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P04AtanDown ^ 2) 0 q11EdgeS005G035082P04AtanP0 q11EdgeS005G035082P04AtanP1 q11EdgeS005G035082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_623c5524f149192d : q11EdgeS005G035082P04AtanP2 = N3.frac (602101099515589689213575049623184832081) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G035082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P04AtanP2_exact : (q11EdgeS005G035082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G035082P04AtanP2 := by
  have hBridge1 : q11EdgeS005G035082P04AtanP2 = N3.frac (602101099515589689213575049623184832081) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_623c5524f149192d
  have hBridge2 : q11EdgeS005G035082P04AtanP1 = N3.frac (24537748460598207241) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_8bdbcec6532b13fb
  have hBridge3 : q11EdgeS005G035082P04AtanDown = N3.frac (4953559171) (137438953472) := by simp only [q11EdgeS005G035082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4953559171 : Int) * (4953559171 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (24537748460598207241 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G035082P04AtanDown * q11EdgeS005G035082P04AtanDown) = N3.frac (24537748460598207241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P04AtanDown ^ 2) = (q11EdgeS005G035082P04AtanDown * q11EdgeS005G035082P04AtanDown) := pow_two q11EdgeS005G035082P04AtanDown
  have hBridge10 : (q11EdgeS005G035082P04AtanDown ^ 2) = N3.frac (24537748460598207241) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (24537748460598207241 : Int) * (24537748460598207241 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (602101099515589689213575049623184832081 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G035082P04AtanP1 * (q11EdgeS005G035082P04AtanDown ^ 2)) = N3.frac (602101099515589689213575049623184832081) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (602101099515589689213575049623184832081 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (602101099515589689213575049623184832081 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082P04AtanP1 * (q11EdgeS005G035082P04AtanDown ^ 2)) = q11EdgeS005G035082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P04AtanDown ^ 2) 1 q11EdgeS005G035082P04AtanP1 q11EdgeS005G035082P04AtanP2 q11EdgeS005G035082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a6d657f49b541479 : q11EdgeS005G035082P04AtanP3 = N3.frac (14774205327763148880036567129458227383872439833292223298521) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G035082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P04AtanP3_exact : (q11EdgeS005G035082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G035082P04AtanP3 := by
  have hBridge1 : q11EdgeS005G035082P04AtanP3 = N3.frac (14774205327763148880036567129458227383872439833292223298521) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_a6d657f49b541479
  have hBridge2 : q11EdgeS005G035082P04AtanP2 = N3.frac (602101099515589689213575049623184832081) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_623c5524f149192d
  have hBridge3 : q11EdgeS005G035082P04AtanDown = N3.frac (4953559171) (137438953472) := by simp only [q11EdgeS005G035082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4953559171 : Int) * (4953559171 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (24537748460598207241 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G035082P04AtanDown * q11EdgeS005G035082P04AtanDown) = N3.frac (24537748460598207241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P04AtanDown ^ 2) = (q11EdgeS005G035082P04AtanDown * q11EdgeS005G035082P04AtanDown) := pow_two q11EdgeS005G035082P04AtanDown
  have hBridge10 : (q11EdgeS005G035082P04AtanDown ^ 2) = N3.frac (24537748460598207241) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (602101099515589689213575049623184832081 : Int) * (24537748460598207241 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (14774205327763148880036567129458227383872439833292223298521 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G035082P04AtanP2 * (q11EdgeS005G035082P04AtanDown ^ 2)) = N3.frac (14774205327763148880036567129458227383872439833292223298521) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14774205327763148880036567129458227383872439833292223298521 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (14774205327763148880036567129458227383872439833292223298521 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082P04AtanP2 * (q11EdgeS005G035082P04AtanDown ^ 2)) = q11EdgeS005G035082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P04AtanDown ^ 2) 2 q11EdgeS005G035082P04AtanP2 q11EdgeS005G035082P04AtanP3 q11EdgeS005G035082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0a6409f982f0aee4 : q11EdgeS005G035082P04AtanP4 = N3.frac (362525734037882038282956693817549154424570285383865889101872028873824166790561) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G035082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P04AtanP4_exact : (q11EdgeS005G035082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G035082P04AtanP4 := by
  have hBridge1 : q11EdgeS005G035082P04AtanP4 = N3.frac (362525734037882038282956693817549154424570285383865889101872028873824166790561) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_0a6409f982f0aee4
  have hBridge2 : q11EdgeS005G035082P04AtanP3 = N3.frac (14774205327763148880036567129458227383872439833292223298521) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_a6d657f49b541479
  have hBridge3 : q11EdgeS005G035082P04AtanDown = N3.frac (4953559171) (137438953472) := by simp only [q11EdgeS005G035082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4953559171 : Int) * (4953559171 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (24537748460598207241 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G035082P04AtanDown * q11EdgeS005G035082P04AtanDown) = N3.frac (24537748460598207241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P04AtanDown ^ 2) = (q11EdgeS005G035082P04AtanDown * q11EdgeS005G035082P04AtanDown) := pow_two q11EdgeS005G035082P04AtanDown
  have hBridge10 : (q11EdgeS005G035082P04AtanDown ^ 2) = N3.frac (24537748460598207241) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14774205327763148880036567129458227383872439833292223298521 : Int) * (24537748460598207241 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (362525734037882038282956693817549154424570285383865889101872028873824166790561 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G035082P04AtanP3 * (q11EdgeS005G035082P04AtanDown ^ 2)) = N3.frac (362525734037882038282956693817549154424570285383865889101872028873824166790561) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (362525734037882038282956693817549154424570285383865889101872028873824166790561 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (362525734037882038282956693817549154424570285383865889101872028873824166790561 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082P04AtanP3 * (q11EdgeS005G035082P04AtanDown ^ 2)) = q11EdgeS005G035082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P04AtanDown ^ 2) 3 q11EdgeS005G035082P04AtanP3 q11EdgeS005G035082P04AtanP4 q11EdgeS005G035082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_167670f0688821c1 : q11EdgeS005G035082P04AtanP5 = N3.frac (8895565272315275085689582861572962186086879543389920862186056199049397317303554012220965320652201) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G035082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P04AtanP5_exact : (q11EdgeS005G035082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G035082P04AtanP5 := by
  have hBridge1 : q11EdgeS005G035082P04AtanP5 = N3.frac (8895565272315275085689582861572962186086879543389920862186056199049397317303554012220965320652201) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_167670f0688821c1
  have hBridge2 : q11EdgeS005G035082P04AtanP4 = N3.frac (362525734037882038282956693817549154424570285383865889101872028873824166790561) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_0a6409f982f0aee4
  have hBridge3 : q11EdgeS005G035082P04AtanDown = N3.frac (4953559171) (137438953472) := by simp only [q11EdgeS005G035082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4953559171 : Int) * (4953559171 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (24537748460598207241 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G035082P04AtanDown * q11EdgeS005G035082P04AtanDown) = N3.frac (24537748460598207241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P04AtanDown ^ 2) = (q11EdgeS005G035082P04AtanDown * q11EdgeS005G035082P04AtanDown) := pow_two q11EdgeS005G035082P04AtanDown
  have hBridge10 : (q11EdgeS005G035082P04AtanDown ^ 2) = N3.frac (24537748460598207241) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (362525734037882038282956693817549154424570285383865889101872028873824166790561 : Int) * (24537748460598207241 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (8895565272315275085689582861572962186086879543389920862186056199049397317303554012220965320652201 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G035082P04AtanP4 * (q11EdgeS005G035082P04AtanDown ^ 2)) = N3.frac (8895565272315275085689582861572962186086879543389920862186056199049397317303554012220965320652201) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8895565272315275085689582861572962186086879543389920862186056199049397317303554012220965320652201 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (8895565272315275085689582861572962186086879543389920862186056199049397317303554012220965320652201 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082P04AtanP4 * (q11EdgeS005G035082P04AtanDown ^ 2)) = q11EdgeS005G035082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P04AtanDown ^ 2) 4 q11EdgeS005G035082P04AtanP4 q11EdgeS005G035082P04AtanP5 q11EdgeS005G035082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_44441469aad67541 : q11EdgeS005G035082P04AtanP6 = N3.frac (218277143066905013427043064290770750005354008571557894613578397077874464394097700607798773581692135230184493480787441) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS005G035082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P04AtanP6_exact : (q11EdgeS005G035082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G035082P04AtanP6 := by
  have hBridge1 : q11EdgeS005G035082P04AtanP6 = N3.frac (218277143066905013427043064290770750005354008571557894613578397077874464394097700607798773581692135230184493480787441) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_44441469aad67541
  have hBridge2 : q11EdgeS005G035082P04AtanP5 = N3.frac (8895565272315275085689582861572962186086879543389920862186056199049397317303554012220965320652201) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_167670f0688821c1
  have hBridge3 : q11EdgeS005G035082P04AtanDown = N3.frac (4953559171) (137438953472) := by simp only [q11EdgeS005G035082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4953559171 : Int) * (4953559171 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (24537748460598207241 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G035082P04AtanDown * q11EdgeS005G035082P04AtanDown) = N3.frac (24537748460598207241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P04AtanDown ^ 2) = (q11EdgeS005G035082P04AtanDown * q11EdgeS005G035082P04AtanDown) := pow_two q11EdgeS005G035082P04AtanDown
  have hBridge10 : (q11EdgeS005G035082P04AtanDown ^ 2) = N3.frac (24537748460598207241) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8895565272315275085689582861572962186086879543389920862186056199049397317303554012220965320652201 : Int) * (24537748460598207241 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (218277143066905013427043064290770750005354008571557894613578397077874464394097700607798773581692135230184493480787441 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G035082P04AtanP5 * (q11EdgeS005G035082P04AtanDown ^ 2)) = N3.frac (218277143066905013427043064290770750005354008571557894613578397077874464394097700607798773581692135230184493480787441) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (218277143066905013427043064290770750005354008571557894613578397077874464394097700607798773581692135230184493480787441 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (218277143066905013427043064290770750005354008571557894613578397077874464394097700607798773581692135230184493480787441 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082P04AtanP5 * (q11EdgeS005G035082P04AtanDown ^ 2)) = q11EdgeS005G035082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P04AtanDown ^ 2) 5 q11EdgeS005G035082P04AtanP5 q11EdgeS005G035082P04AtanP6 q11EdgeS005G035082P04AtanP5_exact hBridge19
def q11EdgeS005G035082P04AtanSeries : QI := ⟨((921088562817715288218476828268411487545246707882475297159330249953005846660414479057231447978304317464234922652665477645157123096957037214137295839 : Rat) / (4095 * 2 ^ 481)), ((921088562840968449649589397968167662189280333579945920267162936614257111622955782615150127803706687782429205541584399205230725869673973347495730209 : Rat) / (4095 * 2 ^ 481))⟩
def q11EdgeS005G035082P04AtanShifted : QI := ⟨((685166129498004956904823055543896427427449745004963987308590795134744026673212831833399432998739934520632050284575767735492098914378763486898316487820042075162543 : Rat) / (390529632568359375 * 2 ^ 481)), ((685166129500222551192909642587079957032749140406106363940899251959819509271862266357609625574887980172617685742291652902391929532711204494167782145209372186982481 : Rat) / (390529632568359375 * 2 ^ 481))⟩
def q11EdgeS005G035082P04AtanPositive : QI := ⟨((3144860417717320776001936707037295632259941903486158853808212682925432366632864733983479265759380071227859522774612315881209760250026570859547003871404237967902639 : Rat) / (390529632568359375 * 2 ^ 481)), ((3144860417719538370302214647223736291713251973035863677055778888730279517534782837397370222791768713855546159868876242984888127934763507221236997426062517138569297 : Rat) / (390529632568359375 * 2 ^ 481))⟩
def q11EdgeS005G035082P04AtanValue : QI := ⟨((-709070305073 : Rat) / 549755813888), ((-44316894067 : Rat) / 34359738368)⟩
private theorem root158SharedFracBridge_2aeaa79e0594f089 : q11EdgeS005G035082P04AtanSeries.lo = N3.frac (921088562817715288218476828268411487545246707882475297159330249953005846660414479057231447978304317464234922652665477645157123096957037214137295839) (((4095 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G035082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ac7d02316329e37d : q11EdgeS005G035082P04AtanSeries.hi = N3.frac (921088562840968449649589397968167662189280333579945920267162936614257111622955782615150127803706687782429205541584399205230725869673973347495730209) (((4095 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G035082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P04AtanSeries_exact : atser q11EdgeS005G035082P04AtanRatio = q11EdgeS005G035082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G035082P04AtanRatio q11EdgeS005G035082P04AtanDown q11EdgeS005G035082P04AtanUp q11EdgeS005G035082P04AtanH0 q11EdgeS005G035082P04AtanP6 q11EdgeS005G035082P04AtanSeries
    q11EdgeS005G035082P04AtanDown_exact q11EdgeS005G035082P04AtanUp_exact q11EdgeS005G035082P04AtanH0_exact q11EdgeS005G035082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082P04AtanDown = N3.frac (4953559171) (137438953472) := by simp only [q11EdgeS005G035082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G035082P04AtanUp = N3.frac (39628473369) (1099511627776) := by simp only [q11EdgeS005G035082P04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G035082P04AtanH0 = N3.frac (757218129112381935744080841706237545185185010636416517483735077280992350325412749830634010099821089591894615384647) (((315 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_a9bb264359ad3ea2
  have hBridge7 : q11EdgeS005G035082P04AtanP6 = N3.frac (218277143066905013427043064290770750005354008571557894613578397077874464394097700607798773581692135230184493480787441) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_44441469aad67541
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (137438953472 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 137438953472 ≤ (4953559171 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G035082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((315 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (4953559171 : Int) * (757218129112381935744080841706237545185185010636416517483735077280992350325412749830634010099821089591894615384647 : Int) * (((315 * 2 ^ 407 : Nat) : Int) : Int) = (3750924807912101627459824362399332279856600102769753586757437735399653400935293161283865797474475383807142219304135839447637 : Int) * 137438953472 * ((315 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G035082P04AtanDown * q11EdgeS005G035082P04AtanH0) = N3.frac (3750924807912101627459824362399332279856600102769753586757437735399653400935293161283865797474475383807142219304135839447637) (((315 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (4953559171 : Int) * (218277143066905013427043064290770750005354008571557894613578397077874464394097700607798773581692135230184493480787441 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (1081248743858746395847407310529490059347569648261253218620542769972584654286095623115773888998143594168052593703744340667171411 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G035082P04AtanDown * q11EdgeS005G035082P04AtanP6) = N3.frac (1081248743858746395847407310529490059347569648261253218620542769972584654286095623115773888998143594168052593703744340667171411) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1081248743858746395847407310529490059347569648261253218620542769972584654286095623115773888998143594168052593703744340667171411 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (1081248743858746395847407310529490059347569648261253218620542769972584654286095623115773888998143594168052593703744340667171411 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G035082P04AtanDown * q11EdgeS005G035082P04AtanP6) / (13 : Rat)) = N3.frac (1081248743858746395847407310529490059347569648261253218620542769972584654286095623115773888998143594168052593703744340667171411) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : ((3750924807912101627459824362399332279856600102769753586757437735399653400935293161283865797474475383807142219304135839447637 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (1081248743858746395847407310529490059347569648261253218620542769972584654286095623115773888998143594168052593703744340667171411 : Int) * ((315 * 2 ^ 407 : Nat) : Int)) * (((4095 * 2 ^ 481 : Nat) : Int) : Int) = (921088562817715288218476828268411487545246707882475297159330249953005846660414479057231447978304317464234922652665477645157123096957037214137295839 : Int) * ((315 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G035082P04AtanDown * q11EdgeS005G035082P04AtanH0) - ((q11EdgeS005G035082P04AtanDown * q11EdgeS005G035082P04AtanP6) / (13 : Rat))) = N3.frac (921088562817715288218476828268411487545246707882475297159330249953005846660414479057231447978304317464234922652665477645157123096957037214137295839) (((4095 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt37 : ((3750924807912101627459824362399332279856600102769753586757437735399653400935293161283865797474475383807142219304135839447637 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (1081248743858746395847407310529490059347569648261253218620542769972584654286095623115773888998143594168052593703744340667171411 : Int) * ((315 * 2 ^ 407 : Nat) : Int)) * (((4095 * 2 ^ 481 : Nat) : Int) : Int) = (921088562817715288899663536899421716929113313516054034548299128357595374391356424139959780178544560027172472721495941971030257130315971834455284769 : Int) * ((315 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G035082P04AtanDown * q11EdgeS005G035082P04AtanH0) + ((q11EdgeS005G035082P04AtanDown * q11EdgeS005G035082P04AtanP6) / (13 : Rat))) = N3.frac (921088562817715288899663536899421716929113313516054034548299128357595374391356424139959780178544560027172472721495941971030257130315971834455284769) (((4095 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((39628473369 : Int) * 137438953472 - (4953559171 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := by decide +kernel
  have hBridge43 : (q11EdgeS005G035082P04AtanUp - q11EdgeS005G035082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt47 : ((921088562817715288899663536899421716929113313516054034548299128357595374391356424139959780178544560027172472721495941971030257130315971834455284769 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 481 : Nat) : Int)) * (((4095 * 2 ^ 481 : Nat) : Int) : Int) = (921088562840968449649589397968167662189280333579945920267162936614257111622955782615150127803706687782429205541584399205230725869673973347495730209 : Int) * ((4095 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G035082P04AtanDown * q11EdgeS005G035082P04AtanH0) + ((q11EdgeS005G035082P04AtanDown * q11EdgeS005G035082P04AtanP6) / (13 : Rat))) + (q11EdgeS005G035082P04AtanUp - q11EdgeS005G035082P04AtanDown)) = N3.frac (921088562840968449649589397968167662189280333579945920267162936614257111622955782615150127803706687782429205541584399205230725869673973347495730209) (((4095 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G035082P04AtanSeries.lo = N3.frac (921088562817715288218476828268411487545246707882475297159330249953005846660414479057231447978304317464234922652665477645157123096957037214137295839) (((4095 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_2aeaa79e0594f089
  have hBridge52 : q11EdgeS005G035082P04AtanSeries.hi = N3.frac (921088562840968449649589397968167662189280333579945920267162936614257111622955782615150127803706687782429205541584399205230725869673973347495730209) (((4095 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ac7d02316329e37d
  have hInt53 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt54 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (921088562817715288218476828268411487545246707882475297159330249953005846660414479057231447978304317464234922652665477645157123096957037214137295839 : Int) * ((4095 * 2 ^ 481 : Nat) : Int) = (921088562817715288218476828268411487545246707882475297159330249953005846660414479057231447978304317464234922652665477645157123096957037214137295839 : Int) * ((4095 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G035082P04AtanDown * q11EdgeS005G035082P04AtanH0) - ((q11EdgeS005G035082P04AtanDown * q11EdgeS005G035082P04AtanP6) / (13 : Rat))) = q11EdgeS005G035082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt58 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (921088562840968449649589397968167662189280333579945920267162936614257111622955782615150127803706687782429205541584399205230725869673973347495730209 : Int) * ((4095 * 2 ^ 481 : Nat) : Int) = (921088562840968449649589397968167662189280333579945920267162936614257111622955782615150127803706687782429205541584399205230725869673973347495730209 : Int) * ((4095 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G035082P04AtanDown * q11EdgeS005G035082P04AtanH0) + ((q11EdgeS005G035082P04AtanDown * q11EdgeS005G035082P04AtanP6) / (13 : Rat))) + (q11EdgeS005G035082P04AtanUp - q11EdgeS005G035082P04AtanDown)) = q11EdgeS005G035082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ab8ba0f0988cad10 : q11EdgeS005G035082P04AtanShifted.lo = N3.frac (685166129498004956904823055543896427427449745004963987308590795134744026673212831833399432998739934520632050284575767735492098914378763486898316487820042075162543) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G035082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3c158782db11f988 : q11EdgeS005G035082P04AtanShifted.hi = N3.frac (685166129500222551192909642587079957032749140406106363940899251959819509271862266357609625574887980172617685742291652902391929532711204494167782145209372186982481) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G035082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P04AtanShifted_exact : atanS q11EdgeS005G035082P04AtanReduced = q11EdgeS005G035082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G035082P04AtanReduced q11EdgeS005G035082P04AtanRatio q11EdgeS005G035082P04AtanIndex q11EdgeS005G035082P04AtanSeries q11EdgeS005G035082P04AtanShifted
    q11EdgeS005G035082P04AtanIndex_exact q11EdgeS005G035082P04AtanRatio_exact q11EdgeS005G035082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G035082P04AtanSeries.lo = N3.frac (921088562817715288218476828268411487545246707882475297159330249953005846660414479057231447978304317464234922652665477645157123096957037214137295839) (((4095 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_2aeaa79e0594f089
  have hBridge9 : q11EdgeS005G035082P04AtanSeries.hi = N3.frac (921088562840968449649589397968167662189280333579945920267162936614257111622955782615150127803706687782429205541584399205230725869673973347495730209) (((4095 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ac7d02316329e37d
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt12 : (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt13 : ((244978663126864154172 : Int) * ((4095 * 2 ^ 481 : Nat) : Int) + (921088562817715288218476828268411487545246707882475297159330249953005846660414479057231447978304317464234922652665477645157123096957037214137295839 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) = (685166129498004956904823055543896427427449745004963987308590795134744026673212831833399432998739934520632050284575767735492098914378763486898316487820042075162543 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G035082P04AtanSeries.lo) = N3.frac (685166129498004956904823055543896427427449745004963987308590795134744026673212831833399432998739934520632050284575767735492098914378763486898316487820042075162543) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt17 : (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt18 : ((244978663126864154174 : Int) * ((4095 * 2 ^ 481 : Nat) : Int) + (921088562840968449649589397968167662189280333579945920267162936614257111622955782615150127803706687782429205541584399205230725869673973347495730209 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) = (685166129500222551192909642587079957032749140406106363940899251959819509271862266357609625574887980172617685742291652902391929532711204494167782145209372186982481 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G035082P04AtanSeries.hi) = N3.frac (685166129500222551192909642587079957032749140406106363940899251959819509271862266357609625574887980172617685742291652902391929532711204494167782145209372186982481) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G035082P04AtanShifted.lo = N3.frac (685166129498004956904823055543896427427449745004963987308590795134744026673212831833399432998739934520632050284575767735492098914378763486898316487820042075162543) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ab8ba0f0988cad10
  have hBridge21 : q11EdgeS005G035082P04AtanShifted.hi = N3.frac (685166129500222551192909642587079957032749140406106363940899251959819509271862266357609625574887980172617685742291652902391929532711204494167782145209372186982481) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3c158782db11f988
  have hInt22 : (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt23 : (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt24 : (685166129498004956904823055543896427427449745004963987308590795134744026673212831833399432998739934520632050284575767735492098914378763486898316487820042075162543 : Int) * ((390529632568359375 * 2 ^ 481 : Nat) : Int) = (685166129498004956904823055543896427427449745004963987308590795134744026673212831833399432998739934520632050284575767735492098914378763486898316487820042075162543 : Int) * ((390529632568359375 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G035082P04AtanSeries.lo) = q11EdgeS005G035082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt27 : (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt28 : (685166129500222551192909642587079957032749140406106363940899251959819509271862266357609625574887980172617685742291652902391929532711204494167782145209372186982481 : Int) * ((390529632568359375 * 2 ^ 481 : Nat) : Int) = (685166129500222551192909642587079957032749140406106363940899251959819509271862266357609625574887980172617685742291652902391929532711204494167782145209372186982481 : Int) * ((390529632568359375 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G035082P04AtanSeries.hi) = q11EdgeS005G035082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G035082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_74224af9dfed9738 : q11EdgeS005G035082P04AtanPositive.lo = N3.frac (3144860417717320776001936707037295632259941903486158853808212682925432366632864733983479265759380071227859522774612315881209760250026570859547003871404237967902639) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G035082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f6c6bba50e404803 : q11EdgeS005G035082P04AtanPositive.hi = N3.frac (3144860417719538370302214647223736291713251973035863677055778888730279517534782837397370222791768713855546159868876242984888127934763507221236997426062517138569297) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G035082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P04AtanPositive_exact : atanP q11EdgeS005G035082P04AtanMagnitude = q11EdgeS005G035082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G035082P04AtanMagnitude q11EdgeS005G035082P04AtanReduced q11EdgeS005G035082P04AtanShifted q11EdgeS005G035082P04AtanPositive
    q11EdgeS005G035082P04AtanReduced_exact q11EdgeS005G035082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082P04AtanMagnitude = N3.frac (223563843796455452981) (64530070013750000000) := by simp only [q11EdgeS005G035082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (64530070013750000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 64530070013750000000 < (223563843796455452981 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G035082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G035082P04AtanShifted.lo = N3.frac (685166129498004956904823055543896427427449745004963987308590795134744026673212831833399432998739934520632050284575767735492098914378763486898316487820042075162543) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ab8ba0f0988cad10
  have hBridge24 : q11EdgeS005G035082P04AtanShifted.hi = N3.frac (685166129500222551192909642587079957032749140406106363940899251959819509271862266357609625574887980172617685742291652902391929532711204494167782145209372186982481) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3c158782db11f988
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt32 : (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt33 : ((157079632679489661923 : Int) * ((390529632568359375 * 2 ^ 481 : Nat) : Int) - (685166129500222551192909642587079957032749140406106363940899251959819509271862266357609625574887980172617685742291652902391929532711204494167782145209372186982481 : Int) * 100000000000000000000) * (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) = (3144860417717320776001936707037295632259941903486158853808212682925432366632864733983479265759380071227859522774612315881209760250026570859547003871404237967902639 : Int) * 100000000000000000000 * ((390529632568359375 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G035082P04AtanShifted.hi) = N3.frac (3144860417717320776001936707037295632259941903486158853808212682925432366632864733983479265759380071227859522774612315881209760250026570859547003871404237967902639) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt42 : (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt43 : ((314159265358979323847 : Int) * ((390529632568359375 * 2 ^ 481 : Nat) : Int) - (685166129498004956904823055543896427427449745004963987308590795134744026673212831833399432998739934520632050284575767735492098914378763486898316487820042075162543 : Int) * 200000000000000000000) * (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) = (3144860417719538370302214647223736291713251973035863677055778888730279517534782837397370222791768713855546159868876242984888127934763507221236997426062517138569297 : Int) * 200000000000000000000 * ((390529632568359375 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G035082P04AtanShifted.lo) = N3.frac (3144860417719538370302214647223736291713251973035863677055778888730279517534782837397370222791768713855546159868876242984888127934763507221236997426062517138569297) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G035082P04AtanPositive.lo = N3.frac (3144860417717320776001936707037295632259941903486158853808212682925432366632864733983479265759380071227859522774612315881209760250026570859547003871404237967902639) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_74224af9dfed9738
  have hBridge46 : q11EdgeS005G035082P04AtanPositive.hi = N3.frac (3144860417719538370302214647223736291713251973035863677055778888730279517534782837397370222791768713855546159868876242984888127934763507221236997426062517138569297) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f6c6bba50e404803
  have hInt47 : (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt48 : (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt49 : (3144860417717320776001936707037295632259941903486158853808212682925432366632864733983479265759380071227859522774612315881209760250026570859547003871404237967902639 : Int) * ((390529632568359375 * 2 ^ 481 : Nat) : Int) = (3144860417717320776001936707037295632259941903486158853808212682925432366632864733983479265759380071227859522774612315881209760250026570859547003871404237967902639 : Int) * ((390529632568359375 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G035082P04AtanShifted.hi) = q11EdgeS005G035082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt52 : (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt53 : (3144860417719538370302214647223736291713251973035863677055778888730279517534782837397370222791768713855546159868876242984888127934763507221236997426062517138569297 : Int) * ((390529632568359375 * 2 ^ 481 : Nat) : Int) = (3144860417719538370302214647223736291713251973035863677055778888730279517534782837397370222791768713855546159868876242984888127934763507221236997426062517138569297 : Int) * ((390529632568359375 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G035082P04AtanShifted.lo) = q11EdgeS005G035082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G035082P04AtanValue_exact : atanI q11EdgeS005G035082P04AtanArgument = q11EdgeS005G035082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G035082P04AtanArgument q11EdgeS005G035082P04AtanMagnitude q11EdgeS005G035082P04AtanPositive q11EdgeS005G035082P04AtanValue
    q11EdgeS005G035082P04AtanMagnitude_exact q11EdgeS005G035082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082P04AtanArgument = N3.frac (-223563843796455452981) (64530070013750000000) := by simp only [q11EdgeS005G035082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (64530070013750000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-223563843796455452981 : Int) * 1 < (0 : Int) * 64530070013750000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G035082P04AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G035082P04AtanPositive.lo = N3.frac (3144860417717320776001936707037295632259941903486158853808212682925432366632864733983479265759380071227859522774612315881209760250026570859547003871404237967902639) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_74224af9dfed9738
  have hBridge10 : q11EdgeS005G035082P04AtanPositive.hi = N3.frac (3144860417719538370302214647223736291713251973035863677055778888730279517534782837397370222791768713855546159868876242984888127934763507221236997426062517138569297) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f6c6bba50e404803
  have hBridge11 : (-q11EdgeS005G035082P04AtanPositive.hi) = N3.frac (-3144860417719538370302214647223736291713251973035863677055778888730279517534782837397370222791768713855546159868876242984888127934763507221236997426062517138569297) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (3144860417719538370302214647223736291713251973035863677055778888730279517534782837397370222791768713855546159868876242984888127934763507221236997426062517138569297) (((390529632568359375 * 2 ^ 481 : Nat) : Int)))
  have hInt12 : 0 < ((390529632568359375 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt13 : (-1418140610146 : Int) * ((390529632568359375 * 2 ^ 481 : Nat) : Int) ≤ (-3144860417719538370302214647223736291713251973035863677055778888730279517534782837397370222791768713855546159868876242984888127934763507221236997426062517138569297 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1683266314242852445907528982631673542474407886719503980059519682409010253729698380027551427520499442695547426820343585271204112190970381959503574631774503754006528 rfl
  have hInt14 : (-3144860417719538370302214647223736291713251973035863677055778888730279517534782837397370222791768713855546159868876242984888127934763507221236997426062517138569297 : Int) * 1099511627776 < ((-1418140610146 : Int)+1) * ((390529632568359375 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 755004314408573523694605847080815780577141909234829680594214095527142637518421015112648899789108944660159986460555485612901467262819429809840425368225496245993471 rfl
  have hBridge15 : (rdn (-q11EdgeS005G035082P04AtanPositive.hi)) = N3.frac (-1418140610146) 1099511627776 := root129_rdn_cert (-1418140610146 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G035082P04AtanPositive.lo) = N3.frac (-3144860417717320776001936707037295632259941903486158853808212682925432366632864733983479265759380071227859522774612315881209760250026570859547003871404237967902639) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (3144860417717320776001936707037295632259941903486158853808212682925432366632864733983479265759380071227859522774612315881209760250026570859547003871404237967902639) (((390529632568359375 * 2 ^ 481 : Nat) : Int)))
  have hInt17 : 0 < ((390529632568359375 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt18 : ((-1418140610144 : Int)-1) * ((390529632568359375 * 2 ^ 481 : Nat) : Int) < (-3144860417717320776001936707037295632259941903486158853808212682925432366632864733983479265759380071227859522774612315881209760250026570859547003871404237967902639 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1683266404436804219923128552059021061270579640015055894221496983516737767731527801335461909233767332097353255863051684590843822130268469763432533006506952423899135 rfl
  have hInt19 : (-3144860417717320776001936707037295632259941903486158853808212682925432366632864733983479265759380071227859522774612315881209760250026570859547003871404237967902639 : Int) * 1099511627776 ≤ (-1418140610144 : Int) * ((390529632568359375 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 755004224214621749679006277653468261780970155939277766432236794419415123516591593804738418075841055258354157417847386293261757323521342005911466993493047576100864 rfl
  have hBridge20 : (rup (-q11EdgeS005G035082P04AtanPositive.lo)) = N3.frac (-1418140610144) 1099511627776 := root129_rup_cert (-1418140610144 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G035082P04AtanValue.lo = N3.frac (-709070305073) (549755813888) := by simp only [q11EdgeS005G035082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G035082P04AtanValue.hi = N3.frac (-44316894067) (34359738368) := by simp only [q11EdgeS005G035082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1418140610146 : Int) * 549755813888 = (-709070305073 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G035082P04AtanPositive.hi)) = q11EdgeS005G035082P04AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1418140610144 : Int) * 34359738368 = (-44316894067 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G035082P04AtanPositive.lo)) = q11EdgeS005G035082P04AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G035082P04 : EV := ⟨⟨((347825015185 : Rat) / 549755813888), ((695650030373 : Rat) / 1099511627776)⟩, ⟨((-220426384797 : Rat) / 2199023255552), ((-110213192397 : Rat) / 1099511627776)⟩, ⟨((-709070305073 : Rat) / 549755813888), ((-44316894067 : Rat) / 34359738368)⟩⟩
theorem q11EdgeS005G035082P04AtU_exact : edge q11EdgeS005G035082P04U q11EdgeS005G035082Y = q11EdgeS005G035082P04 := by
  refine q11Edge082_exact q11EdgeS005G035082P04U q11EdgeS005G035082Y q11EdgeS005G035082P04LogArgument q11EdgeS005G035082P04AtanArgument q11EdgeS005G035082P04LogValue q11EdgeS005G035082P04AtanValue q11EdgeS005G035082P04
    q11EdgeS005G035082P04LogArgument_exact q11EdgeS005G035082P04AtanArgument_exact q11EdgeS005G035082P04LogValue_exact q11EdgeS005G035082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082P04U = N3.frac (-223563843796455452981) (257224193286442405000) := by simp only [q11EdgeS005G035082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (257224193286442405000 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-223563843796455452981 : Int) * 1 < (0 : Int) * 257224193286442405000 := by decide +kernel
  have hBridge19 : q11EdgeS005G035082P04U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (51444838657288481 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 51444838657288481 ≤ (12906014002750000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G035082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G035082P04LogValue.lo = N3.frac (-220426384797) (1099511627776) := by simp only [q11EdgeS005G035082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G035082P04LogValue.hi = N3.frac (-110213192397) (549755813888) := by simp only [q11EdgeS005G035082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-220426384797 : Int) * (2199023255552 : Int) = (-220426384797 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P04LogValue.lo) = N3.frac (-220426384797) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-110213192397 : Int) * (1099511627776 : Int) = (-110213192397 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P04LogValue.hi) = N3.frac (-110213192397) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G035082P04AtanValue.lo = N3.frac (-709070305073) (549755813888) := by simp only [q11EdgeS005G035082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G035082P04AtanValue.hi = N3.frac (-44316894067) (34359738368) := by simp only [q11EdgeS005G035082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-110213192397 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1209724820173 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1209724820173) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (282820991463744739753622241280000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-223563843796455452981 : Int) * (-1209724820173 : Int) * (282820991463744739753622241280000 : Int) = (270450730733851734472245481785713 : Int) * 257224193286442405000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G035082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P04LogValue.hi) - (1 : Rat))) = N3.frac (270450730733851734472245481785713) (282820991463744739753622241280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1767631196648404623460139008 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (12906014002750000 : Int) * (-709070305073 : Int) * (1767631196648404623460139008 : Int) = (-571954455387897022559421875 : Int) * 51444838657288481 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G035082Y * q11EdgeS005G035082P04AtanValue.lo) = N3.frac (-571954455387897022559421875) (1767631196648404623460139008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (282820991463744739753622241280000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1767631196648404623460139008 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (282820991463744739753622241280000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((270450730733851734472245481785713 : Int) * 1767631196648404623460139008 + (-571954455387897022559421875 : Int) * 282820991463744739753622241280000) * (282820991463744739753622241280000 : Int) = (178938017871788210862737981785713 : Int) * 282820991463744739753622241280000 * 1767631196648404623460139008 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G035082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G035082Y * q11EdgeS005G035082P04AtanValue.lo)) = N3.frac (178938017871788210862737981785713) (282820991463744739753622241280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-220426384797 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2419449640349 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P04LogValue.lo) - (1 : Rat)) = N3.frac (-2419449640349) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (565641982927489479507244482560000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-223563843796455452981 : Int) * (-2419449640349 : Int) * (565641982927489479507244482560000 : Int) = (540901461468374160475880329930369 : Int) * 257224193286442405000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G035082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P04LogValue.lo) - (1 : Rat))) = N3.frac (540901461468374160475880329930369) (565641982927489479507244482560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (110476949790525288966258688 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (12906014002750000 : Int) * (-44316894067 : Int) * (110476949790525288966258688 : Int) = (-35747153461693149792765625 : Int) * 51444838657288481 * 34359738368 := by decide +kernel
  have hBridge72 : (q11EdgeS005G035082Y * q11EdgeS005G035082P04AtanValue.hi) = N3.frac (-35747153461693149792765625) (110476949790525288966258688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (565641982927489479507244482560000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (110476949790525288966258688 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (565641982927489479507244482560000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((540901461468374160475880329930369 : Int) * 110476949790525288966258688 + (-35747153461693149792765625 : Int) * 565641982927489479507244482560000) * (565641982927489479507244482560000 : Int) = (357876035744505233536920329930369 : Int) * 565641982927489479507244482560000 * 110476949790525288966258688 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G035082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G035082Y * q11EdgeS005G035082P04AtanValue.hi)) = N3.frac (357876035744505233536920329930369) (565641982927489479507244482560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (282820991463744739753622241280000 : Nat) := by decide +kernel
  have hInt79 : (695650030370 : Int) * 282820991463744739753622241280000 ≤ (178938017871788210862737981785713 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (178938017871788210862737981785713 : Int) * 1099511627776 < ((695650030370 : Int)+1) * 282820991463744739753622241280000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G035082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G035082Y * q11EdgeS005G035082P04AtanValue.lo))) = N3.frac (695650030370) 1099511627776 := root129_rdn_cert (695650030370 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (565641982927489479507244482560000 : Nat) := by decide +kernel
  have hInt83 : ((695650030373 : Int)-1) * 565641982927489479507244482560000 < (357876035744505233536920329930369 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (357876035744505233536920329930369 : Int) * 1099511627776 ≤ (695650030373 : Int) * 565641982927489479507244482560000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G035082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G035082Y * q11EdgeS005G035082P04AtanValue.hi))) = N3.frac (695650030373) 1099511627776 := root129_rup_cert (695650030373 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G035082P04.g.lo = N3.frac (347825015185) (549755813888) := by simp only [q11EdgeS005G035082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (695650030370 : Int) * 549755813888 = (347825015185 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G035082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G035082Y * q11EdgeS005G035082P04AtanValue.lo))) = q11EdgeS005G035082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G035082P04.g.hi = N3.frac (695650030373) (1099511627776) := by simp only [q11EdgeS005G035082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (695650030373 : Int) * 1099511627776 = (695650030373 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G035082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G035082Y * q11EdgeS005G035082P04AtanValue.hi))) = q11EdgeS005G035082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G035082P04.l.lo = N3.frac (-220426384797) (2199023255552) := by simp only [q11EdgeS005G035082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-220426384797 : Int) * 2199023255552 = (-220426384797 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P04LogValue.lo) = q11EdgeS005G035082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G035082P04.l.hi = N3.frac (-110213192397) (1099511627776) := by simp only [q11EdgeS005G035082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-110213192397 : Int) * 1099511627776 = (-110213192397 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P04LogValue.hi) = q11EdgeS005G035082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G035082P04.a.lo = N3.frac (-709070305073) (549755813888) := by simp only [q11EdgeS005G035082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-709070305073 : Int) * 549755813888 = (-709070305073 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G035082P04AtanValue.lo = q11EdgeS005G035082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G035082P04.a.hi = N3.frac (-44316894067) (34359738368) := by simp only [q11EdgeS005G035082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-44316894067 : Int) * 34359738368 = (-44316894067 : Int) * 34359738368 := by decide +kernel
  have hBridge115 : q11EdgeS005G035082P04AtanValue.hi = q11EdgeS005G035082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G035082P04_exact : edge (q11EdgeS005G035082X - pinnedEdge 4) q11EdgeS005G035082Y = q11EdgeS005G035082P04 := by
  rw [q11EdgeS005G035082P04U_exact]
  exact q11EdgeS005G035082P04AtU_exact

end Li2Lean.P0.Q11Data
end
