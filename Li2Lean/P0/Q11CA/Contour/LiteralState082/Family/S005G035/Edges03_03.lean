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

def q11EdgeS005G035082P03U : Rat := ((-47852704908912538089 : Rat) / 64306048321610601250)
def q11EdgeS005G035082P03LogArgument : Rat := ((2550139488098179428069603613637875771921 : Rat) / 4135267850741317626016098836386501562500)
def q11EdgeS005G035082P03AtanArgument : Rat := ((-47852704908912538089 : Rat) / 16132517503437500000)
theorem q11EdgeS005G035082P03U_exact : q11EdgeS005G035082X - pinnedEdge 3 = q11EdgeS005G035082P03U := by
  have hBridge1 : q11EdgeS005G035082X = N3.frac (-30645698831623649231) (257224193286442405000) := by simp only [q11EdgeS005G035082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (64306048321610601250 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-30645698831623649231 : Int) * 32 - (20 : Int) * 257224193286442405000) * (64306048321610601250 : Int) = (-47852704908912538089 : Int) * 257224193286442405000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G035082X - pinnedEdge 3) = N3.frac (-47852704908912538089) (64306048321610601250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G035082P03U = N3.frac (-47852704908912538089) (64306048321610601250) := by simp only [q11EdgeS005G035082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (64306048321610601250 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (64306048321610601250 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-47852704908912538089 : Int) * 64306048321610601250 = (-47852704908912538089 : Int) * 64306048321610601250 := by decide +kernel
  have hBridge12 : (q11EdgeS005G035082X - pinnedEdge 3) = q11EdgeS005G035082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G035082P03LogArgument_exact : q11EdgeS005G035082P03U ^ 2 + q11EdgeS005G035082Y ^ 2 = q11EdgeS005G035082P03LogArgument := by
  have hBridge1 : q11EdgeS005G035082P03U = N3.frac (-47852704908912538089) (64306048321610601250) := by simp only [q11EdgeS005G035082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (64306048321610601250 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (64306048321610601250 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4135267850741317626016098836386501562500 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-47852704908912538089 : Int) * (-47852704908912538089 : Int) * (4135267850741317626016098836386501562500 : Int) = (2289881367099462120245287207387875771921 : Int) * 64306048321610601250 * 64306048321610601250 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082P03U * q11EdgeS005G035082P03U) = N3.frac (2289881367099462120245287207387875771921) (4135267850741317626016098836386501562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P03U ^ 2) = (q11EdgeS005G035082P03U * q11EdgeS005G035082P03U) := pow_two q11EdgeS005G035082P03U
  have hBridge8 : (q11EdgeS005G035082P03U ^ 2) = N3.frac (2289881367099462120245287207387875771921) (4135267850741317626016098836386501562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082Y = N3.frac (12906014002750000) (51444838657288481) := by simp only [q11EdgeS005G035082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2646571424474443280650303255287361 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (12906014002750000 : Int) * (12906014002750000 : Int) * (2646571424474443280650303255287361 : Int) = (166565197439179077007562500000000 : Int) * 51444838657288481 * 51444838657288481 := by decide +kernel
  have hBridge14 : (q11EdgeS005G035082Y * q11EdgeS005G035082Y) = N3.frac (166565197439179077007562500000000) (2646571424474443280650303255287361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G035082Y ^ 2) = (q11EdgeS005G035082Y * q11EdgeS005G035082Y) := pow_two q11EdgeS005G035082Y
  have hBridge16 : (q11EdgeS005G035082Y ^ 2) = N3.frac (166565197439179077007562500000000) (2646571424474443280650303255287361) := hBridge15.trans hBridge14
  have hInt17 : (4135267850741317626016098836386501562500 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2646571424474443280650303255287361 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4135267850741317626016098836386501562500 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((2289881367099462120245287207387875771921 : Int) * 2646571424474443280650303255287361 + (166565197439179077007562500000000 : Int) * 4135267850741317626016098836386501562500) * (4135267850741317626016098836386501562500 : Int) = (2550139488098179428069603613637875771921 : Int) * 4135267850741317626016098836386501562500 * 2646571424474443280650303255287361 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G035082P03U ^ 2) + (q11EdgeS005G035082Y ^ 2)) = N3.frac (2550139488098179428069603613637875771921) (4135267850741317626016098836386501562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G035082P03LogArgument = N3.frac (2550139488098179428069603613637875771921) (4135267850741317626016098836386501562500) := by simp only [q11EdgeS005G035082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (4135267850741317626016098836386501562500 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (4135267850741317626016098836386501562500 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2550139488098179428069603613637875771921 : Int) * 4135267850741317626016098836386501562500 = (2550139488098179428069603613637875771921 : Int) * 4135267850741317626016098836386501562500 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G035082P03U ^ 2) + (q11EdgeS005G035082Y ^ 2)) = q11EdgeS005G035082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G035082P03AtanArgument_exact : q11EdgeS005G035082P03U / q11EdgeS005G035082Y = q11EdgeS005G035082P03AtanArgument := by
  have hBridge1 : q11EdgeS005G035082P03U = N3.frac (-47852704908912538089) (64306048321610601250) := by simp only [q11EdgeS005G035082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082Y = N3.frac (12906014002750000) (51444838657288481) := by simp only [q11EdgeS005G035082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (64306048321610601250 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (16132517503437500000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (12906014002750000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-47852704908912538089 : Int) * 51444838657288481 * (16132517503437500000 : Int) = (-47852704908912538089 : Int) * 64306048321610601250 * (12906014002750000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082P03U / q11EdgeS005G035082Y) = N3.frac (-47852704908912538089) (16132517503437500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G035082P03AtanArgument = N3.frac (-47852704908912538089) (16132517503437500000) := by simp only [q11EdgeS005G035082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (16132517503437500000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (16132517503437500000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-47852704908912538089 : Int) * 16132517503437500000 = (-47852704908912538089 : Int) * 16132517503437500000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G035082P03U / q11EdgeS005G035082Y) = q11EdgeS005G035082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G035082P03LogK : Int := -1
def q11EdgeS005G035082P03LogDown : Rat := ((339023748983 : Rat) / 274877906944)
def q11EdgeS005G035082P03LogUp : Rat := ((1356094995933 : Rat) / 1099511627776)
def q11EdgeS005G035082P03LogY : Rat := ((64145842039 : Rat) / 613901655927)
theorem q11EdgeS005G035082P03LogK_exact : logRed q11EdgeS005G035082P03LogArgument = q11EdgeS005G035082P03LogK := by
  have hBridge1 : q11EdgeS005G035082P03LogArgument = N3.frac (2550139488098179428069603613637875771921) (4135267850741317626016098836386501562500) := by simp only [q11EdgeS005G035082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (4135267850741317626016098836386501562500 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (180609243809093430709352237930462648981 : Int) * 2550139488098179428069603613637875771921 + (-111378218093068425342245869577321512537 : Int) * 4135267850741317626016098836386501562500 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G035082P03LogArgument.num = (2550139488098179428069603613637875771921 : Int) ∧ q11EdgeS005G035082P03LogArgument.den = (4135267850741317626016098836386501562500 : Nat) := N3.canonical hInt2 (180609243809093430709352237930462648981) (-111378218093068425342245869577321512537) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 130 ≤ 2550139488098179428069603613637875771921 := by decide +kernel
  have hInt6 : (2550139488098179428069603613637875771921 : Nat) < 2 ^ (130 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 2550139488098179428069603613637875771921 = 130 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 131 ≤ 4135267850741317626016098836386501562500 := by decide +kernel
  have hInt9 : (4135267850741317626016098836386501562500 : Nat) < 2 ^ (131 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 4135267850741317626016098836386501562500 = 131 := N3.log2 hInt8 hInt9
  have hInt11 : (-1 : Int) < 0 := by decide +kernel
  have hInt12 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge13 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge13]
  have hBridge16 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge15
  have hBridge17 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge16.trans hBridge14
  have hInt18 : (4135267850741317626016098836386501562500 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2067633925370658813008049418193250781250 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2550139488098179428069603613637875771921 : Int) * 2 * (2067633925370658813008049418193250781250 : Int) = (2550139488098179428069603613637875771921 : Int) * 4135267850741317626016098836386501562500 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G035082P03LogArgument / pow2z (-1 : Int)) = N3.frac (2550139488098179428069603613637875771921) (2067633925370658813008049418193250781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (2067633925370658813008049418193250781250 : Int) := by decide +kernel
  have hInt41 : 0 < (3 : Int) := by decide +kernel
  have hInt42 : (2550139488098179428069603613637875771921 : Int) * 3 ≤ (4 : Int) * 2067633925370658813008049418193250781250 := by decide +kernel
  have hBridge43 : (q11EdgeS005G035082P03LogArgument / pow2z (-1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : 0 < (2067633925370658813008049418193250781250 : Int) := by decide +kernel
  have hInt46 : (2 : Int) * 2067633925370658813008049418193250781250 ≤ (2550139488098179428069603613637875771921 : Int) * 3 := by decide +kernel
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G035082P03LogArgument / pow2z (-1 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (130 : Int) - 131 = -1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G035082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G035082P03LogArgument.den : Int) = -1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2550139488098179428069603613637875771921 : Int) - (Nat.log2 4135267850741317626016098836386501562500 : Int)) = -1
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS005G035082P03LogArgument (-1) he hBridge43 hBridge47
theorem q11EdgeS005G035082P03LogDown_exact : rdn (q11EdgeS005G035082P03LogArgument / pow2z q11EdgeS005G035082P03LogK) = q11EdgeS005G035082P03LogDown := by
  have hInt1 : (-1 : Int) < 0 := by decide +kernel
  have hInt2 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge3 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge3]
  have hBridge6 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge5
  have hBridge7 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS005G035082P03LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G035082P03LogK]
  have hBridge9 : pow2z q11EdgeS005G035082P03LogK = N3.frac (1) (2) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G035082P03LogArgument = N3.frac (2550139488098179428069603613637875771921) (4135267850741317626016098836386501562500) := by simp only [q11EdgeS005G035082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (4135267850741317626016098836386501562500 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2067633925370658813008049418193250781250 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (2550139488098179428069603613637875771921 : Int) * 2 * (2067633925370658813008049418193250781250 : Int) = (2550139488098179428069603613637875771921 : Int) * 4135267850741317626016098836386501562500 * (1 : Int) := by decide +kernel
  have hBridge16 : (q11EdgeS005G035082P03LogArgument / pow2z q11EdgeS005G035082P03LogK) = N3.frac (2550139488098179428069603613637875771921) (2067633925370658813008049418193250781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (2067633925370658813008049418193250781250 : Nat) := by decide +kernel
  have hInt18 : (1356094995932 : Int) * 2067633925370658813008049418193250781250 ≤ (2550139488098179428069603613637875771921 : Int) * 1099511627776 := by decide +kernel
  have hInt19 : (2550139488098179428069603613637875771921 : Int) * 1099511627776 < ((1356094995932 : Int)+1) * 2067633925370658813008049418193250781250 := by decide +kernel
  have hBridge20 : (rdn (q11EdgeS005G035082P03LogArgument / pow2z q11EdgeS005G035082P03LogK)) = N3.frac (1356094995932) 1099511627776 := root129_rdn_cert (1356094995932 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G035082P03LogDown = N3.frac (339023748983) (274877906944) := by simp only [q11EdgeS005G035082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1356094995932 : Int) * 274877906944 = (339023748983 : Int) * 1099511627776 := by decide +kernel
  have hBridge25 : (rdn (q11EdgeS005G035082P03LogArgument / pow2z q11EdgeS005G035082P03LogK)) = q11EdgeS005G035082P03LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS005G035082P03LogUp_exact : rup (q11EdgeS005G035082P03LogArgument / pow2z q11EdgeS005G035082P03LogK) = q11EdgeS005G035082P03LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := by decide +kernel
  have hBridge8 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-1 : Int) < 0 := by decide +kernel
  have hInt10 : (-(-1 : Int)).toNat = 1 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 1 = 2 := by decide +kernel
  have hBridge12 : (2 : Rat) ^ 1 = 2 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-1 : Int) = ((1 : Rat) / (2 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS005G035082P03LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G035082P03LogK]
  have hBridge16 : pow2z q11EdgeS005G035082P03LogK = N3.frac (1) (2) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS005G035082P03LogArgument = N3.frac (2550139488098179428069603613637875771921) (4135267850741317626016098836386501562500) := by simp only [q11EdgeS005G035082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (4135267850741317626016098836386501562500 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2067633925370658813008049418193250781250 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2550139488098179428069603613637875771921 : Int) * 2 * (2067633925370658813008049418193250781250 : Int) = (2550139488098179428069603613637875771921 : Int) * 4135267850741317626016098836386501562500 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G035082P03LogArgument / pow2z q11EdgeS005G035082P03LogK) = N3.frac (2550139488098179428069603613637875771921) (2067633925370658813008049418193250781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (2067633925370658813008049418193250781250 : Nat) := by decide +kernel
  have hInt25 : ((1356094995933 : Int)-1) * 2067633925370658813008049418193250781250 < (2550139488098179428069603613637875771921 : Int) * 1099511627776 := by decide +kernel
  have hInt26 : (2550139488098179428069603613637875771921 : Int) * 1099511627776 ≤ (1356094995933 : Int) * 2067633925370658813008049418193250781250 := by decide +kernel
  have hBridge27 : (rup (q11EdgeS005G035082P03LogArgument / pow2z q11EdgeS005G035082P03LogK)) = N3.frac (1356094995933) 1099511627776 := root129_rup_cert (1356094995933 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS005G035082P03LogUp = N3.frac (1356094995933) (1099511627776) := by simp only [q11EdgeS005G035082P03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt29 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1356094995933 : Int) * 1099511627776 = (1356094995933 : Int) * 1099511627776 := by decide +kernel
  have hBridge32 : (rup (q11EdgeS005G035082P03LogArgument / pow2z q11EdgeS005G035082P03LogK)) = q11EdgeS005G035082P03LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS005G035082P03LogY_exact : logCoordinate q11EdgeS005G035082P03LogDown = q11EdgeS005G035082P03LogY := by
  have hBridge1 : q11EdgeS005G035082P03LogDown = N3.frac (339023748983) (274877906944) := by simp only [q11EdgeS005G035082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((339023748983 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (64145842039 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G035082P03LogDown - (1 : Rat)) = N3.frac (64145842039) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((339023748983 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (613901655927 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G035082P03LogDown + (1 : Rat)) = N3.frac (613901655927) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (613901655927 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (613901655927 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (64145842039 : Int) * 274877906944 * (613901655927 : Int) = (64145842039 : Int) * 274877906944 * (613901655927 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G035082P03LogDown - (1 : Rat)) / (q11EdgeS005G035082P03LogDown + (1 : Rat))) = N3.frac (64145842039) (613901655927) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G035082P03LogDown = ((q11EdgeS005G035082P03LogDown - (1 : Rat)) / (q11EdgeS005G035082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G035082P03LogDown = N3.frac (64145842039) (613901655927) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G035082P03LogY = N3.frac (64145842039) (613901655927) := by simp only [q11EdgeS005G035082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (613901655927 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (613901655927 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (64145842039 : Int) * 613901655927 = (64145842039 : Int) * 613901655927 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G035082P03LogDown = q11EdgeS005G035082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G035082P03LogH0 : Rat := ((419699831593773604890373924392818419337114649460549652179669633286194000158595685588009407365257669110774505356184121044 : Rat) / 418167944352302460254022604039997288895560523291096584215190143293916907282684381022705338076003385931967522343135270695)
def q11EdgeS005G035082P03LogH1 : Rat := ((372297207036563082860986707951791390046486558697484520608505183973357617717105950267318053933469 : Rat) / 1109565968985562780567734947762188683998443109464795269550000201065921899968681045187558376094455)
def q11EdgeS005G035082P03LogH2 : Rat := ((593455303954481232027611712824681831275296448113490291687658629357663904 : Rat) / 2944120074621621691522344164019113423908378836666612581344956423439805895)
def q11EdgeS005G035082P03LogH3 : Rat := ((225110037374635666933556827502062260655496700145 : Rat) / 1562384437892363966709399396044893217029681692651)
def q11EdgeS005G035082P03LogH4 : Rat := ((464739986234118965957812 : Rat) / 4145627674649039636522619)
def q11EdgeS005G035082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G035082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G035082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G035082P03LogP1 : Rat := ((4114689050892339677521 : Rat) / 376875243149912694229329)
def q11EdgeS005G035082P03LogP2 : Rat := ((16930665985533303100748649790178282272705441 : Rat) / 142034948899305815155399945094990292457243790241)
def q11EdgeS005G035082P03LogP3 : Rat := ((69664425954989245704728067434059375142754044674444734202162091761 : Rat) / 53529455902211303482224439345802062252879615212120228751726480426178289)
def q11EdgeS005G035082P03LogP4 : Rat := ((286647450713694373560364798271765786028838339212000470216409286841775797232981551004481 : Rat) / 20173926708828414192140635413857976072698965626632641264545458201198579999430564457955606838081)
def q11EdgeS005G035082P03LogP5 : Rat := ((1179465126917839817667517328055701636654451798200018654212988131732374983532509290224015912961730989165971601 : Rat) / 7603053533678226550073138255272677979919282241656301531185275332616671041503352382231006146836425198763045860784277649)
def q11EdgeS005G035082P03LogP6 : Rat := ((4853132243638179278411660609995419165323055812184051897200761847575763112755014055388877349547822527788735414131984493182984081121 : Rat) / 2865402649186784554471388982817170614326938198717408833896686980814921336707138246265141242651961588302608695727123036589194266413374014967521)
theorem q11EdgeS005G035082P03LogH6_exact : hsum (q11EdgeS005G035082P03LogY ^ 2) 6 0 = q11EdgeS005G035082P03LogH6 := by
  have hBridge1 : q11EdgeS005G035082P03LogY = N3.frac (64145842039) (613901655927) := by simp only [q11EdgeS005G035082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (613901655927 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (613901655927 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (376875243149912694229329 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (64145842039 : Int) * (64145842039 : Int) * (376875243149912694229329 : Int) = (4114689050892339677521 : Int) * 613901655927 * 613901655927 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082P03LogY * q11EdgeS005G035082P03LogY) = N3.frac (4114689050892339677521) (376875243149912694229329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P03LogY ^ 2) = (q11EdgeS005G035082P03LogY * q11EdgeS005G035082P03LogY) := pow_two q11EdgeS005G035082P03LogY
  have hBridge8 : (q11EdgeS005G035082P03LogY ^ 2) = N3.frac (4114689050892339677521) (376875243149912694229329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082P03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G035082P03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G035082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G035082P03LogH5_exact : hsum (q11EdgeS005G035082P03LogY ^ 2) 5 1 = q11EdgeS005G035082P03LogH5 := by
  have hBridge1 : q11EdgeS005G035082P03LogY = N3.frac (64145842039) (613901655927) := by simp only [q11EdgeS005G035082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (613901655927 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (613901655927 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (376875243149912694229329 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (64145842039 : Int) * (64145842039 : Int) * (376875243149912694229329 : Int) = (4114689050892339677521 : Int) * 613901655927 * 613901655927 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082P03LogY * q11EdgeS005G035082P03LogY) = N3.frac (4114689050892339677521) (376875243149912694229329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P03LogY ^ 2) = (q11EdgeS005G035082P03LogY * q11EdgeS005G035082P03LogY) := pow_two q11EdgeS005G035082P03LogY
  have hBridge8 : (q11EdgeS005G035082P03LogY ^ 2) = N3.frac (4114689050892339677521) (376875243149912694229329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082P03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G035082P03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G035082P03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G035082P03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (376875243149912694229329 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4114689050892339677521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 376875243149912694229329 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G035082P03LogY ^ 2) * q11EdgeS005G035082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G035082P03LogY ^ 2) * q11EdgeS005G035082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G035082P03LogY ^ 2) * q11EdgeS005G035082P03LogH6)) = q11EdgeS005G035082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G035082P03LogY ^ 2) 5 0 q11EdgeS005G035082P03LogH6 q11EdgeS005G035082P03LogH5 q11EdgeS005G035082P03LogH6_exact hBridge32
theorem q11EdgeS005G035082P03LogH4_exact : hsum (q11EdgeS005G035082P03LogY ^ 2) 4 2 = q11EdgeS005G035082P03LogH4 := by
  have hBridge1 : q11EdgeS005G035082P03LogY = N3.frac (64145842039) (613901655927) := by simp only [q11EdgeS005G035082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (613901655927 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (613901655927 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (376875243149912694229329 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (64145842039 : Int) * (64145842039 : Int) * (376875243149912694229329 : Int) = (4114689050892339677521 : Int) * 613901655927 * 613901655927 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082P03LogY * q11EdgeS005G035082P03LogY) = N3.frac (4114689050892339677521) (376875243149912694229329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P03LogY ^ 2) = (q11EdgeS005G035082P03LogY * q11EdgeS005G035082P03LogY) := pow_two q11EdgeS005G035082P03LogY
  have hBridge8 : (q11EdgeS005G035082P03LogY ^ 2) = N3.frac (4114689050892339677521) (376875243149912694229329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082P03LogH4 = N3.frac (464739986234118965957812) (4145627674649039636522619) := by simp only [q11EdgeS005G035082P03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G035082P03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G035082P03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (376875243149912694229329 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4145627674649039636522619 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4114689050892339677521 : Int) * (1 : Int) * (4145627674649039636522619 : Int) = (4114689050892339677521 : Int) * 376875243149912694229329 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G035082P03LogY ^ 2) * q11EdgeS005G035082P03LogH5) = N3.frac (4114689050892339677521) (4145627674649039636522619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4145627674649039636522619 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (4145627674649039636522619 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4145627674649039636522619 + (4114689050892339677521 : Int) * 9) * (4145627674649039636522619 : Int) = (464739986234118965957812 : Int) * 9 * 4145627674649039636522619 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G035082P03LogY ^ 2) * q11EdgeS005G035082P03LogH5)) = N3.frac (464739986234118965957812) (4145627674649039636522619) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4145627674649039636522619 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4145627674649039636522619 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (464739986234118965957812 : Int) * 4145627674649039636522619 = (464739986234118965957812 : Int) * 4145627674649039636522619 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G035082P03LogY ^ 2) * q11EdgeS005G035082P03LogH5)) = q11EdgeS005G035082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G035082P03LogY ^ 2) 4 1 q11EdgeS005G035082P03LogH5 q11EdgeS005G035082P03LogH4 q11EdgeS005G035082P03LogH5_exact hBridge32
theorem q11EdgeS005G035082P03LogH3_exact : hsum (q11EdgeS005G035082P03LogY ^ 2) 3 3 = q11EdgeS005G035082P03LogH3 := by
  have hBridge1 : q11EdgeS005G035082P03LogY = N3.frac (64145842039) (613901655927) := by simp only [q11EdgeS005G035082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (613901655927 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (613901655927 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (376875243149912694229329 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (64145842039 : Int) * (64145842039 : Int) * (376875243149912694229329 : Int) = (4114689050892339677521 : Int) * 613901655927 * 613901655927 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082P03LogY * q11EdgeS005G035082P03LogY) = N3.frac (4114689050892339677521) (376875243149912694229329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P03LogY ^ 2) = (q11EdgeS005G035082P03LogY * q11EdgeS005G035082P03LogY) := pow_two q11EdgeS005G035082P03LogY
  have hBridge8 : (q11EdgeS005G035082P03LogY ^ 2) = N3.frac (4114689050892339677521) (376875243149912694229329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082P03LogH3 = N3.frac (225110037374635666933556827502062260655496700145) (1562384437892363966709399396044893217029681692651) := by simp only [q11EdgeS005G035082P03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G035082P03LogH4 = N3.frac (464739986234118965957812) (4145627674649039636522619) := by simp only [q11EdgeS005G035082P03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (376875243149912694229329 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4145627674649039636522619 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1562384437892363966709399396044893217029681692651 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4114689050892339677521 : Int) * (464739986234118965957812 : Int) * (1562384437892363966709399396044893217029681692651 : Int) = (1912260532869385975071199495648943936970744052 : Int) * 376875243149912694229329 * 4145627674649039636522619 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G035082P03LogY ^ 2) * q11EdgeS005G035082P03LogH4) = N3.frac (1912260532869385975071199495648943936970744052) (1562384437892363966709399396044893217029681692651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1562384437892363966709399396044893217029681692651 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1562384437892363966709399396044893217029681692651 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1562384437892363966709399396044893217029681692651 + (1912260532869385975071199495648943936970744052 : Int) * 7) * (1562384437892363966709399396044893217029681692651 : Int) = (225110037374635666933556827502062260655496700145 : Int) * 7 * 1562384437892363966709399396044893217029681692651 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G035082P03LogY ^ 2) * q11EdgeS005G035082P03LogH4)) = N3.frac (225110037374635666933556827502062260655496700145) (1562384437892363966709399396044893217029681692651) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1562384437892363966709399396044893217029681692651 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1562384437892363966709399396044893217029681692651 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (225110037374635666933556827502062260655496700145 : Int) * 1562384437892363966709399396044893217029681692651 = (225110037374635666933556827502062260655496700145 : Int) * 1562384437892363966709399396044893217029681692651 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G035082P03LogY ^ 2) * q11EdgeS005G035082P03LogH4)) = q11EdgeS005G035082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G035082P03LogY ^ 2) 3 2 q11EdgeS005G035082P03LogH4 q11EdgeS005G035082P03LogH3 q11EdgeS005G035082P03LogH4_exact hBridge32
theorem q11EdgeS005G035082P03LogH2_exact : hsum (q11EdgeS005G035082P03LogY ^ 2) 2 4 = q11EdgeS005G035082P03LogH2 := by
  have hBridge1 : q11EdgeS005G035082P03LogY = N3.frac (64145842039) (613901655927) := by simp only [q11EdgeS005G035082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (613901655927 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (613901655927 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (376875243149912694229329 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (64145842039 : Int) * (64145842039 : Int) * (376875243149912694229329 : Int) = (4114689050892339677521 : Int) * 613901655927 * 613901655927 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082P03LogY * q11EdgeS005G035082P03LogY) = N3.frac (4114689050892339677521) (376875243149912694229329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P03LogY ^ 2) = (q11EdgeS005G035082P03LogY * q11EdgeS005G035082P03LogY) := pow_two q11EdgeS005G035082P03LogY
  have hBridge8 : (q11EdgeS005G035082P03LogY ^ 2) = N3.frac (4114689050892339677521) (376875243149912694229329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082P03LogH2 = N3.frac (593455303954481232027611712824681831275296448113490291687658629357663904) (2944120074621621691522344164019113423908378836666612581344956423439805895) := by simp only [q11EdgeS005G035082P03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G035082P03LogH3 = N3.frac (225110037374635666933556827502062260655496700145) (1562384437892363966709399396044893217029681692651) := by simp only [q11EdgeS005G035082P03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (376875243149912694229329 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1562384437892363966709399396044893217029681692651 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (588824014924324338304468832803822684781675767333322516268991284687961179 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4114689050892339677521 : Int) * (225110037374635666933556827502062260655496700145 : Int) * (588824014924324338304468832803822684781675767333322516268991284687961179 : Int) = (926257806031378744628576004171829298724136156033555083733468933940545 : Int) * 376875243149912694229329 * 1562384437892363966709399396044893217029681692651 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G035082P03LogY ^ 2) * q11EdgeS005G035082P03LogH3) = N3.frac (926257806031378744628576004171829298724136156033555083733468933940545) (588824014924324338304468832803822684781675767333322516268991284687961179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (588824014924324338304468832803822684781675767333322516268991284687961179 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2944120074621621691522344164019113423908378836666612581344956423439805895 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 588824014924324338304468832803822684781675767333322516268991284687961179 + (926257806031378744628576004171829298724136156033555083733468933940545 : Int) * 5) * (2944120074621621691522344164019113423908378836666612581344956423439805895 : Int) = (593455303954481232027611712824681831275296448113490291687658629357663904 : Int) * 5 * 588824014924324338304468832803822684781675767333322516268991284687961179 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G035082P03LogY ^ 2) * q11EdgeS005G035082P03LogH3)) = N3.frac (593455303954481232027611712824681831275296448113490291687658629357663904) (2944120074621621691522344164019113423908378836666612581344956423439805895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2944120074621621691522344164019113423908378836666612581344956423439805895 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2944120074621621691522344164019113423908378836666612581344956423439805895 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (593455303954481232027611712824681831275296448113490291687658629357663904 : Int) * 2944120074621621691522344164019113423908378836666612581344956423439805895 = (593455303954481232027611712824681831275296448113490291687658629357663904 : Int) * 2944120074621621691522344164019113423908378836666612581344956423439805895 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G035082P03LogY ^ 2) * q11EdgeS005G035082P03LogH3)) = q11EdgeS005G035082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G035082P03LogY ^ 2) 2 3 q11EdgeS005G035082P03LogH3 q11EdgeS005G035082P03LogH2 q11EdgeS005G035082P03LogH3_exact hBridge32
theorem q11EdgeS005G035082P03LogH1_exact : hsum (q11EdgeS005G035082P03LogY ^ 2) 1 5 = q11EdgeS005G035082P03LogH1 := by
  have hBridge1 : q11EdgeS005G035082P03LogY = N3.frac (64145842039) (613901655927) := by simp only [q11EdgeS005G035082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (613901655927 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (613901655927 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (376875243149912694229329 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (64145842039 : Int) * (64145842039 : Int) * (376875243149912694229329 : Int) = (4114689050892339677521 : Int) * 613901655927 * 613901655927 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082P03LogY * q11EdgeS005G035082P03LogY) = N3.frac (4114689050892339677521) (376875243149912694229329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P03LogY ^ 2) = (q11EdgeS005G035082P03LogY * q11EdgeS005G035082P03LogY) := pow_two q11EdgeS005G035082P03LogY
  have hBridge8 : (q11EdgeS005G035082P03LogY ^ 2) = N3.frac (4114689050892339677521) (376875243149912694229329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082P03LogH1 = N3.frac (372297207036563082860986707951791390046486558697484520608505183973357617717105950267318053933469) (1109565968985562780567734947762188683998443109464795269550000201065921899968681045187558376094455) := by simp only [q11EdgeS005G035082P03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G035082P03LogH2 = N3.frac (593455303954481232027611712824681831275296448113490291687658629357663904) (2944120074621621691522344164019113423908378836666612581344956423439805895) := by simp only [q11EdgeS005G035082P03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (376875243149912694229329 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2944120074621621691522344164019113423908378836666612581344956423439805895 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1109565968985562780567734947762188683998443109464795269550000201065921899968681045187558376094455 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4114689050892339677521 : Int) * (593455303954481232027611712824681831275296448113490291687658629357663904 : Int) * (1109565968985562780567734947762188683998443109464795269550000201065921899968681045187558376094455 : Int) = (2441884041375489338408392031061828713672188875886097425171783618050317727545601871465261901984 : Int) * 376875243149912694229329 * 2944120074621621691522344164019113423908378836666612581344956423439805895 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G035082P03LogY ^ 2) * q11EdgeS005G035082P03LogH2) = N3.frac (2441884041375489338408392031061828713672188875886097425171783618050317727545601871465261901984) (1109565968985562780567734947762188683998443109464795269550000201065921899968681045187558376094455) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1109565968985562780567734947762188683998443109464795269550000201065921899968681045187558376094455 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1109565968985562780567734947762188683998443109464795269550000201065921899968681045187558376094455 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1109565968985562780567734947762188683998443109464795269550000201065921899968681045187558376094455 + (2441884041375489338408392031061828713672188875886097425171783618050317727545601871465261901984 : Int) * 3) * (1109565968985562780567734947762188683998443109464795269550000201065921899968681045187558376094455 : Int) = (372297207036563082860986707951791390046486558697484520608505183973357617717105950267318053933469 : Int) * 3 * 1109565968985562780567734947762188683998443109464795269550000201065921899968681045187558376094455 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G035082P03LogY ^ 2) * q11EdgeS005G035082P03LogH2)) = N3.frac (372297207036563082860986707951791390046486558697484520608505183973357617717105950267318053933469) (1109565968985562780567734947762188683998443109464795269550000201065921899968681045187558376094455) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1109565968985562780567734947762188683998443109464795269550000201065921899968681045187558376094455 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1109565968985562780567734947762188683998443109464795269550000201065921899968681045187558376094455 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (372297207036563082860986707951791390046486558697484520608505183973357617717105950267318053933469 : Int) * 1109565968985562780567734947762188683998443109464795269550000201065921899968681045187558376094455 = (372297207036563082860986707951791390046486558697484520608505183973357617717105950267318053933469 : Int) * 1109565968985562780567734947762188683998443109464795269550000201065921899968681045187558376094455 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G035082P03LogY ^ 2) * q11EdgeS005G035082P03LogH2)) = q11EdgeS005G035082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G035082P03LogY ^ 2) 1 4 q11EdgeS005G035082P03LogH2 q11EdgeS005G035082P03LogH1 q11EdgeS005G035082P03LogH2_exact hBridge32
theorem q11EdgeS005G035082P03LogH0_exact : hsum (q11EdgeS005G035082P03LogY ^ 2) 0 6 = q11EdgeS005G035082P03LogH0 := by
  have hBridge1 : q11EdgeS005G035082P03LogY = N3.frac (64145842039) (613901655927) := by simp only [q11EdgeS005G035082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (613901655927 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (613901655927 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (376875243149912694229329 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (64145842039 : Int) * (64145842039 : Int) * (376875243149912694229329 : Int) = (4114689050892339677521 : Int) * 613901655927 * 613901655927 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082P03LogY * q11EdgeS005G035082P03LogY) = N3.frac (4114689050892339677521) (376875243149912694229329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P03LogY ^ 2) = (q11EdgeS005G035082P03LogY * q11EdgeS005G035082P03LogY) := pow_two q11EdgeS005G035082P03LogY
  have hBridge8 : (q11EdgeS005G035082P03LogY ^ 2) = N3.frac (4114689050892339677521) (376875243149912694229329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082P03LogH0 = N3.frac (419699831593773604890373924392818419337114649460549652179669633286194000158595685588009407365257669110774505356184121044) (418167944352302460254022604039997288895560523291096584215190143293916907282684381022705338076003385931967522343135270695) := by simp only [q11EdgeS005G035082P03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G035082P03LogH1 = N3.frac (372297207036563082860986707951791390046486558697484520608505183973357617717105950267318053933469) (1109565968985562780567734947762188683998443109464795269550000201065921899968681045187558376094455) := by simp only [q11EdgeS005G035082P03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (376875243149912694229329 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1109565968985562780567734947762188683998443109464795269550000201065921899968681045187558376094455 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (418167944352302460254022604039997288895560523291096584215190143293916907282684381022705338076003385931967522343135270695 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4114689050892339677521 : Int) * (372297207036563082860986707951791390046486558697484520608505183973357617717105950267318053933469 : Int) * (418167944352302460254022604039997288895560523291096584215190143293916907282684381022705338076003385931967522343135270695 : Int) = (1531887241471144636351320352821130441554126169453067964479489992277092875911304565304069289254283178806983013048850349 : Int) * 376875243149912694229329 * 1109565968985562780567734947762188683998443109464795269550000201065921899968681045187558376094455 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G035082P03LogY ^ 2) * q11EdgeS005G035082P03LogH1) = N3.frac (1531887241471144636351320352821130441554126169453067964479489992277092875911304565304069289254283178806983013048850349) (418167944352302460254022604039997288895560523291096584215190143293916907282684381022705338076003385931967522343135270695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (418167944352302460254022604039997288895560523291096584215190143293916907282684381022705338076003385931967522343135270695 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (418167944352302460254022604039997288895560523291096584215190143293916907282684381022705338076003385931967522343135270695 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 418167944352302460254022604039997288895560523291096584215190143293916907282684381022705338076003385931967522343135270695 + (1531887241471144636351320352821130441554126169453067964479489992277092875911304565304069289254283178806983013048850349 : Int) * 1) * (418167944352302460254022604039997288895560523291096584215190143293916907282684381022705338076003385931967522343135270695 : Int) = (419699831593773604890373924392818419337114649460549652179669633286194000158595685588009407365257669110774505356184121044 : Int) * 1 * 418167944352302460254022604039997288895560523291096584215190143293916907282684381022705338076003385931967522343135270695 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G035082P03LogY ^ 2) * q11EdgeS005G035082P03LogH1)) = N3.frac (419699831593773604890373924392818419337114649460549652179669633286194000158595685588009407365257669110774505356184121044) (418167944352302460254022604039997288895560523291096584215190143293916907282684381022705338076003385931967522343135270695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (418167944352302460254022604039997288895560523291096584215190143293916907282684381022705338076003385931967522343135270695 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (418167944352302460254022604039997288895560523291096584215190143293916907282684381022705338076003385931967522343135270695 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (419699831593773604890373924392818419337114649460549652179669633286194000158595685588009407365257669110774505356184121044 : Int) * 418167944352302460254022604039997288895560523291096584215190143293916907282684381022705338076003385931967522343135270695 = (419699831593773604890373924392818419337114649460549652179669633286194000158595685588009407365257669110774505356184121044 : Int) * 418167944352302460254022604039997288895560523291096584215190143293916907282684381022705338076003385931967522343135270695 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G035082P03LogY ^ 2) * q11EdgeS005G035082P03LogH1)) = q11EdgeS005G035082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G035082P03LogY ^ 2) 0 5 q11EdgeS005G035082P03LogH1 q11EdgeS005G035082P03LogH0 q11EdgeS005G035082P03LogH1_exact hBridge32
theorem q11EdgeS005G035082P03LogP0_exact : (q11EdgeS005G035082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G035082P03LogP0 := by
  have hBridge1 : q11EdgeS005G035082P03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G035082P03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G035082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G035082P03LogP1_exact : (q11EdgeS005G035082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G035082P03LogP1 := by
  have hBridge1 : q11EdgeS005G035082P03LogP1 = N3.frac (4114689050892339677521) (376875243149912694229329) := by simp only [q11EdgeS005G035082P03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082P03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G035082P03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082P03LogY = N3.frac (64145842039) (613901655927) := by simp only [q11EdgeS005G035082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (613901655927 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (613901655927 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (376875243149912694229329 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (64145842039 : Int) * (64145842039 : Int) * (376875243149912694229329 : Int) = (4114689050892339677521 : Int) * 613901655927 * 613901655927 := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082P03LogY * q11EdgeS005G035082P03LogY) = N3.frac (4114689050892339677521) (376875243149912694229329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P03LogY ^ 2) = (q11EdgeS005G035082P03LogY * q11EdgeS005G035082P03LogY) := pow_two q11EdgeS005G035082P03LogY
  have hBridge10 : (q11EdgeS005G035082P03LogY ^ 2) = N3.frac (4114689050892339677521) (376875243149912694229329) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (376875243149912694229329 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (376875243149912694229329 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (4114689050892339677521 : Int) * (376875243149912694229329 : Int) = (4114689050892339677521 : Int) * 1 * 376875243149912694229329 := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082P03LogP0 * (q11EdgeS005G035082P03LogY ^ 2)) = N3.frac (4114689050892339677521) (376875243149912694229329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (376875243149912694229329 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (376875243149912694229329 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4114689050892339677521 : Int) * 376875243149912694229329 = (4114689050892339677521 : Int) * 376875243149912694229329 := by decide +kernel
  have hBridge19 : (q11EdgeS005G035082P03LogP0 * (q11EdgeS005G035082P03LogY ^ 2)) = q11EdgeS005G035082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P03LogY ^ 2) 0 q11EdgeS005G035082P03LogP0 q11EdgeS005G035082P03LogP1 q11EdgeS005G035082P03LogP0_exact hBridge19
theorem q11EdgeS005G035082P03LogP2_exact : (q11EdgeS005G035082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G035082P03LogP2 := by
  have hBridge1 : q11EdgeS005G035082P03LogP2 = N3.frac (16930665985533303100748649790178282272705441) (142034948899305815155399945094990292457243790241) := by simp only [q11EdgeS005G035082P03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082P03LogP1 = N3.frac (4114689050892339677521) (376875243149912694229329) := by simp only [q11EdgeS005G035082P03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082P03LogY = N3.frac (64145842039) (613901655927) := by simp only [q11EdgeS005G035082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (613901655927 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (613901655927 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (376875243149912694229329 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (64145842039 : Int) * (64145842039 : Int) * (376875243149912694229329 : Int) = (4114689050892339677521 : Int) * 613901655927 * 613901655927 := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082P03LogY * q11EdgeS005G035082P03LogY) = N3.frac (4114689050892339677521) (376875243149912694229329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P03LogY ^ 2) = (q11EdgeS005G035082P03LogY * q11EdgeS005G035082P03LogY) := pow_two q11EdgeS005G035082P03LogY
  have hBridge10 : (q11EdgeS005G035082P03LogY ^ 2) = N3.frac (4114689050892339677521) (376875243149912694229329) := hBridge9.trans hBridge8
  have hInt11 : (376875243149912694229329 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (376875243149912694229329 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (142034948899305815155399945094990292457243790241 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4114689050892339677521 : Int) * (4114689050892339677521 : Int) * (142034948899305815155399945094990292457243790241 : Int) = (16930665985533303100748649790178282272705441 : Int) * 376875243149912694229329 * 376875243149912694229329 := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082P03LogP1 * (q11EdgeS005G035082P03LogY ^ 2)) = N3.frac (16930665985533303100748649790178282272705441) (142034948899305815155399945094990292457243790241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (142034948899305815155399945094990292457243790241 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (142034948899305815155399945094990292457243790241 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (16930665985533303100748649790178282272705441 : Int) * 142034948899305815155399945094990292457243790241 = (16930665985533303100748649790178282272705441 : Int) * 142034948899305815155399945094990292457243790241 := by decide +kernel
  have hBridge19 : (q11EdgeS005G035082P03LogP1 * (q11EdgeS005G035082P03LogY ^ 2)) = q11EdgeS005G035082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P03LogY ^ 2) 1 q11EdgeS005G035082P03LogP1 q11EdgeS005G035082P03LogP2 q11EdgeS005G035082P03LogP1_exact hBridge19
theorem q11EdgeS005G035082P03LogP3_exact : (q11EdgeS005G035082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G035082P03LogP3 := by
  have hBridge1 : q11EdgeS005G035082P03LogP3 = N3.frac (69664425954989245704728067434059375142754044674444734202162091761) (53529455902211303482224439345802062252879615212120228751726480426178289) := by simp only [q11EdgeS005G035082P03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082P03LogP2 = N3.frac (16930665985533303100748649790178282272705441) (142034948899305815155399945094990292457243790241) := by simp only [q11EdgeS005G035082P03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082P03LogY = N3.frac (64145842039) (613901655927) := by simp only [q11EdgeS005G035082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (613901655927 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (613901655927 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (376875243149912694229329 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (64145842039 : Int) * (64145842039 : Int) * (376875243149912694229329 : Int) = (4114689050892339677521 : Int) * 613901655927 * 613901655927 := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082P03LogY * q11EdgeS005G035082P03LogY) = N3.frac (4114689050892339677521) (376875243149912694229329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P03LogY ^ 2) = (q11EdgeS005G035082P03LogY * q11EdgeS005G035082P03LogY) := pow_two q11EdgeS005G035082P03LogY
  have hBridge10 : (q11EdgeS005G035082P03LogY ^ 2) = N3.frac (4114689050892339677521) (376875243149912694229329) := hBridge9.trans hBridge8
  have hInt11 : (142034948899305815155399945094990292457243790241 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (376875243149912694229329 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (53529455902211303482224439345802062252879615212120228751726480426178289 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (16930665985533303100748649790178282272705441 : Int) * (4114689050892339677521 : Int) * (53529455902211303482224439345802062252879615212120228751726480426178289 : Int) = (69664425954989245704728067434059375142754044674444734202162091761 : Int) * 142034948899305815155399945094990292457243790241 * 376875243149912694229329 := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082P03LogP2 * (q11EdgeS005G035082P03LogY ^ 2)) = N3.frac (69664425954989245704728067434059375142754044674444734202162091761) (53529455902211303482224439345802062252879615212120228751726480426178289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (53529455902211303482224439345802062252879615212120228751726480426178289 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (53529455902211303482224439345802062252879615212120228751726480426178289 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (69664425954989245704728067434059375142754044674444734202162091761 : Int) * 53529455902211303482224439345802062252879615212120228751726480426178289 = (69664425954989245704728067434059375142754044674444734202162091761 : Int) * 53529455902211303482224439345802062252879615212120228751726480426178289 := by decide +kernel
  have hBridge19 : (q11EdgeS005G035082P03LogP2 * (q11EdgeS005G035082P03LogY ^ 2)) = q11EdgeS005G035082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P03LogY ^ 2) 2 q11EdgeS005G035082P03LogP2 q11EdgeS005G035082P03LogP3 q11EdgeS005G035082P03LogP2_exact hBridge19
theorem q11EdgeS005G035082P03LogP4_exact : (q11EdgeS005G035082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G035082P03LogP4 := by
  have hBridge1 : q11EdgeS005G035082P03LogP4 = N3.frac (286647450713694373560364798271765786028838339212000470216409286841775797232981551004481) (20173926708828414192140635413857976072698965626632641264545458201198579999430564457955606838081) := by simp only [q11EdgeS005G035082P03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082P03LogP3 = N3.frac (69664425954989245704728067434059375142754044674444734202162091761) (53529455902211303482224439345802062252879615212120228751726480426178289) := by simp only [q11EdgeS005G035082P03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082P03LogY = N3.frac (64145842039) (613901655927) := by simp only [q11EdgeS005G035082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (613901655927 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (613901655927 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (376875243149912694229329 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (64145842039 : Int) * (64145842039 : Int) * (376875243149912694229329 : Int) = (4114689050892339677521 : Int) * 613901655927 * 613901655927 := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082P03LogY * q11EdgeS005G035082P03LogY) = N3.frac (4114689050892339677521) (376875243149912694229329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P03LogY ^ 2) = (q11EdgeS005G035082P03LogY * q11EdgeS005G035082P03LogY) := pow_two q11EdgeS005G035082P03LogY
  have hBridge10 : (q11EdgeS005G035082P03LogY ^ 2) = N3.frac (4114689050892339677521) (376875243149912694229329) := hBridge9.trans hBridge8
  have hInt11 : (53529455902211303482224439345802062252879615212120228751726480426178289 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (376875243149912694229329 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (20173926708828414192140635413857976072698965626632641264545458201198579999430564457955606838081 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (69664425954989245704728067434059375142754044674444734202162091761 : Int) * (4114689050892339677521 : Int) * (20173926708828414192140635413857976072698965626632641264545458201198579999430564457955606838081 : Int) = (286647450713694373560364798271765786028838339212000470216409286841775797232981551004481 : Int) * 53529455902211303482224439345802062252879615212120228751726480426178289 * 376875243149912694229329 := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082P03LogP3 * (q11EdgeS005G035082P03LogY ^ 2)) = N3.frac (286647450713694373560364798271765786028838339212000470216409286841775797232981551004481) (20173926708828414192140635413857976072698965626632641264545458201198579999430564457955606838081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20173926708828414192140635413857976072698965626632641264545458201198579999430564457955606838081 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (20173926708828414192140635413857976072698965626632641264545458201198579999430564457955606838081 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (286647450713694373560364798271765786028838339212000470216409286841775797232981551004481 : Int) * 20173926708828414192140635413857976072698965626632641264545458201198579999430564457955606838081 = (286647450713694373560364798271765786028838339212000470216409286841775797232981551004481 : Int) * 20173926708828414192140635413857976072698965626632641264545458201198579999430564457955606838081 := by decide +kernel
  have hBridge19 : (q11EdgeS005G035082P03LogP3 * (q11EdgeS005G035082P03LogY ^ 2)) = q11EdgeS005G035082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P03LogY ^ 2) 3 q11EdgeS005G035082P03LogP3 q11EdgeS005G035082P03LogP4 q11EdgeS005G035082P03LogP3_exact hBridge19
theorem q11EdgeS005G035082P03LogP5_exact : (q11EdgeS005G035082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G035082P03LogP5 := by
  have hBridge1 : q11EdgeS005G035082P03LogP5 = N3.frac (1179465126917839817667517328055701636654451798200018654212988131732374983532509290224015912961730989165971601) (7603053533678226550073138255272677979919282241656301531185275332616671041503352382231006146836425198763045860784277649) := by simp only [q11EdgeS005G035082P03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082P03LogP4 = N3.frac (286647450713694373560364798271765786028838339212000470216409286841775797232981551004481) (20173926708828414192140635413857976072698965626632641264545458201198579999430564457955606838081) := by simp only [q11EdgeS005G035082P03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082P03LogY = N3.frac (64145842039) (613901655927) := by simp only [q11EdgeS005G035082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (613901655927 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (613901655927 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (376875243149912694229329 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (64145842039 : Int) * (64145842039 : Int) * (376875243149912694229329 : Int) = (4114689050892339677521 : Int) * 613901655927 * 613901655927 := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082P03LogY * q11EdgeS005G035082P03LogY) = N3.frac (4114689050892339677521) (376875243149912694229329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P03LogY ^ 2) = (q11EdgeS005G035082P03LogY * q11EdgeS005G035082P03LogY) := pow_two q11EdgeS005G035082P03LogY
  have hBridge10 : (q11EdgeS005G035082P03LogY ^ 2) = N3.frac (4114689050892339677521) (376875243149912694229329) := hBridge9.trans hBridge8
  have hInt11 : (20173926708828414192140635413857976072698965626632641264545458201198579999430564457955606838081 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (376875243149912694229329 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (7603053533678226550073138255272677979919282241656301531185275332616671041503352382231006146836425198763045860784277649 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (286647450713694373560364798271765786028838339212000470216409286841775797232981551004481 : Int) * (4114689050892339677521 : Int) * (7603053533678226550073138255272677979919282241656301531185275332616671041503352382231006146836425198763045860784277649 : Int) = (1179465126917839817667517328055701636654451798200018654212988131732374983532509290224015912961730989165971601 : Int) * 20173926708828414192140635413857976072698965626632641264545458201198579999430564457955606838081 * 376875243149912694229329 := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082P03LogP4 * (q11EdgeS005G035082P03LogY ^ 2)) = N3.frac (1179465126917839817667517328055701636654451798200018654212988131732374983532509290224015912961730989165971601) (7603053533678226550073138255272677979919282241656301531185275332616671041503352382231006146836425198763045860784277649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7603053533678226550073138255272677979919282241656301531185275332616671041503352382231006146836425198763045860784277649 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (7603053533678226550073138255272677979919282241656301531185275332616671041503352382231006146836425198763045860784277649 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1179465126917839817667517328055701636654451798200018654212988131732374983532509290224015912961730989165971601 : Int) * 7603053533678226550073138255272677979919282241656301531185275332616671041503352382231006146836425198763045860784277649 = (1179465126917839817667517328055701636654451798200018654212988131732374983532509290224015912961730989165971601 : Int) * 7603053533678226550073138255272677979919282241656301531185275332616671041503352382231006146836425198763045860784277649 := by decide +kernel
  have hBridge19 : (q11EdgeS005G035082P03LogP4 * (q11EdgeS005G035082P03LogY ^ 2)) = q11EdgeS005G035082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P03LogY ^ 2) 4 q11EdgeS005G035082P03LogP4 q11EdgeS005G035082P03LogP5 q11EdgeS005G035082P03LogP4_exact hBridge19
theorem q11EdgeS005G035082P03LogP6_exact : (q11EdgeS005G035082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G035082P03LogP6 := by
  have hBridge1 : q11EdgeS005G035082P03LogP6 = N3.frac (4853132243638179278411660609995419165323055812184051897200761847575763112755014055388877349547822527788735414131984493182984081121) (2865402649186784554471388982817170614326938198717408833896686980814921336707138246265141242651961588302608695727123036589194266413374014967521) := by simp only [q11EdgeS005G035082P03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082P03LogP5 = N3.frac (1179465126917839817667517328055701636654451798200018654212988131732374983532509290224015912961730989165971601) (7603053533678226550073138255272677979919282241656301531185275332616671041503352382231006146836425198763045860784277649) := by simp only [q11EdgeS005G035082P03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082P03LogY = N3.frac (64145842039) (613901655927) := by simp only [q11EdgeS005G035082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (613901655927 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (613901655927 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (376875243149912694229329 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (64145842039 : Int) * (64145842039 : Int) * (376875243149912694229329 : Int) = (4114689050892339677521 : Int) * 613901655927 * 613901655927 := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082P03LogY * q11EdgeS005G035082P03LogY) = N3.frac (4114689050892339677521) (376875243149912694229329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P03LogY ^ 2) = (q11EdgeS005G035082P03LogY * q11EdgeS005G035082P03LogY) := pow_two q11EdgeS005G035082P03LogY
  have hBridge10 : (q11EdgeS005G035082P03LogY ^ 2) = N3.frac (4114689050892339677521) (376875243149912694229329) := hBridge9.trans hBridge8
  have hInt11 : (7603053533678226550073138255272677979919282241656301531185275332616671041503352382231006146836425198763045860784277649 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (376875243149912694229329 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2865402649186784554471388982817170614326938198717408833896686980814921336707138246265141242651961588302608695727123036589194266413374014967521 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1179465126917839817667517328055701636654451798200018654212988131732374983532509290224015912961730989165971601 : Int) * (4114689050892339677521 : Int) * (2865402649186784554471388982817170614326938198717408833896686980814921336707138246265141242651961588302608695727123036589194266413374014967521 : Int) = (4853132243638179278411660609995419165323055812184051897200761847575763112755014055388877349547822527788735414131984493182984081121 : Int) * 7603053533678226550073138255272677979919282241656301531185275332616671041503352382231006146836425198763045860784277649 * 376875243149912694229329 := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082P03LogP5 * (q11EdgeS005G035082P03LogY ^ 2)) = N3.frac (4853132243638179278411660609995419165323055812184051897200761847575763112755014055388877349547822527788735414131984493182984081121) (2865402649186784554471388982817170614326938198717408833896686980814921336707138246265141242651961588302608695727123036589194266413374014967521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2865402649186784554471388982817170614326938198717408833896686980814921336707138246265141242651961588302608695727123036589194266413374014967521 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2865402649186784554471388982817170614326938198717408833896686980814921336707138246265141242651961588302608695727123036589194266413374014967521 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4853132243638179278411660609995419165323055812184051897200761847575763112755014055388877349547822527788735414131984493182984081121 : Int) * 2865402649186784554471388982817170614326938198717408833896686980814921336707138246265141242651961588302608695727123036589194266413374014967521 = (4853132243638179278411660609995419165323055812184051897200761847575763112755014055388877349547822527788735414131984493182984081121 : Int) * 2865402649186784554471388982817170614326938198717408833896686980814921336707138246265141242651961588302608695727123036589194266413374014967521 := by decide +kernel
  have hBridge19 : (q11EdgeS005G035082P03LogP5 * (q11EdgeS005G035082P03LogY ^ 2)) = q11EdgeS005G035082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P03LogY ^ 2) 5 q11EdgeS005G035082P03LogP5 q11EdgeS005G035082P03LogP6 q11EdgeS005G035082P03LogP5_exact hBridge19
def q11EdgeS005G035082P03LogPositive : QI := ⟨((-531508367257 : Rat) / 1099511627776), ((-531508367255 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G035082P03LogPositive_exact : logPos q11EdgeS005G035082P03LogArgument q11EdgeS005G035082P03LogK = q11EdgeS005G035082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G035082P03LogArgument q11EdgeS005G035082P03LogK q11EdgeS005G035082P03LogDown q11EdgeS005G035082P03LogUp q11EdgeS005G035082P03LogY q11EdgeS005G035082P03LogH0 q11EdgeS005G035082P03LogP6 q11EdgeS005G035082P03LogPositive
    q11EdgeS005G035082P03LogDown_exact q11EdgeS005G035082P03LogUp_exact q11EdgeS005G035082P03LogY_exact q11EdgeS005G035082P03LogH0_exact q11EdgeS005G035082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082P03LogDown = N3.frac (339023748983) (274877906944) := by simp only [q11EdgeS005G035082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G035082P03LogUp = N3.frac (1356094995933) (1099511627776) := by simp only [q11EdgeS005G035082P03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G035082P03LogY = N3.frac (64145842039) (613901655927) := by simp only [q11EdgeS005G035082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G035082P03LogH0 = N3.frac (419699831593773604890373924392818419337114649460549652179669633286194000158595685588009407365257669110774505356184121044) (418167944352302460254022604039997288895560523291096584215190143293916907282684381022705338076003385931967522343135270695) := by simp only [q11EdgeS005G035082P03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G035082P03LogP6 = N3.frac (4853132243638179278411660609995419165323055812184051897200761847575763112755014055388877349547822527788735414131984493182984081121) (2865402649186784554471388982817170614326938198717408833896686980814921336707138246265141242651961588302608695727123036589194266413374014967521) := by simp only [q11EdgeS005G035082P03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 274877906944 < (339023748983 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G035082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (613901655927 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 613901655927 ≤ (64145842039 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G035082P03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (613901655927 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (418167944352302460254022604039997288895560523291096584215190143293916907282684381022705338076003385931967522343135270695 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (256713993493468067825100577683042975793575214207254844905398638675304003646782467403537820830240842805693718131634113780619896159265 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (64145842039 : Int) * (419699831593773604890373924392818419337114649460549652179669633286194000158595685588009407365257669110774505356184121044 : Int) * (256713993493468067825100577683042975793575214207254844905398638675304003646782467403537820830240842805693718131634113780619896159265 : Int) = (26921999101209103275225523665746259312808219394329274550833480343981256813682819795795360277297821619313071013526146060288479768716 : Int) * 613901655927 * 418167944352302460254022604039997288895560523291096584215190143293916907282684381022705338076003385931967522343135270695 := by decide +kernel
  have hBridge21 : (q11EdgeS005G035082P03LogY * q11EdgeS005G035082P03LogH0) = N3.frac (26921999101209103275225523665746259312808219394329274550833480343981256813682819795795360277297821619313071013526146060288479768716) (256713993493468067825100577683042975793575214207254844905398638675304003646782467403537820830240842805693718131634113780619896159265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (256713993493468067825100577683042975793575214207254844905398638675304003646782467403537820830240842805693718131634113780619896159265 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (256713993493468067825100577683042975793575214207254844905398638675304003646782467403537820830240842805693718131634113780619896159265 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (26921999101209103275225523665746259312808219394329274550833480343981256813682819795795360277297821619313071013526146060288479768716 : Int) * (256713993493468067825100577683042975793575214207254844905398638675304003646782467403537820830240842805693718131634113780619896159265 : Int) = (53843998202418206550451047331492518625616438788658549101666960687962513627365639591590720554595643238626142027052292120576959537432 : Int) * 1 * 256713993493468067825100577683042975793575214207254844905398638675304003646782467403537820830240842805693718131634113780619896159265 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G035082P03LogY * q11EdgeS005G035082P03LogH0)) = N3.frac (53843998202418206550451047331492518625616438788658549101666960687962513627365639591590720554595643238626142027052292120576959537432) (256713993493468067825100577683042975793575214207254844905398638675304003646782467403537820830240842805693718131634113780619896159265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (613901655927 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2865402649186784554471388982817170614326938198717408833896686980814921336707138246265141242651961588302608695727123036589194266413374014967521 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1759075431233379697914572628695205189624191230756407870651834225561462288514756498823484931960581739993768511480790521489774970185864306887753625022146967 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (64145842039 : Int) * (4853132243638179278411660609995419165323055812184051897200761847575763112755014055388877349547822527788735414131984493182984081121 : Int) * (1759075431233379697914572628695205189624191230756407870651834225561462288514756498823484931960581739993768511480790521489774970185864306887753625022146967 : Int) = (311308254294792310662557384304444542292405964533139044592818335745052695715666077702199723181639611943941909838475525597313169190239228045719 : Int) * 613901655927 * 2865402649186784554471388982817170614326938198717408833896686980814921336707138246265141242651961588302608695727123036589194266413374014967521 := by decide +kernel
  have hBridge31 : (q11EdgeS005G035082P03LogY * q11EdgeS005G035082P03LogP6) = N3.frac (311308254294792310662557384304444542292405964533139044592818335745052695715666077702199723181639611943941909838475525597313169190239228045719) (1759075431233379697914572628695205189624191230756407870651834225561462288514756498823484931960581739993768511480790521489774970185864306887753625022146967) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (613901655927 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (613901655927 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (376875243149912694229329 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (64145842039 : Int) * (64145842039 : Int) * (376875243149912694229329 : Int) = (4114689050892339677521 : Int) * 613901655927 * 613901655927 := by decide +kernel
  have hBridge36 : (q11EdgeS005G035082P03LogY * q11EdgeS005G035082P03LogY) = N3.frac (4114689050892339677521) (376875243149912694229329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G035082P03LogY ^ 2) = (q11EdgeS005G035082P03LogY * q11EdgeS005G035082P03LogY) := pow_two q11EdgeS005G035082P03LogY
  have hBridge38 : (q11EdgeS005G035082P03LogY ^ 2) = N3.frac (4114689050892339677521) (376875243149912694229329) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (376875243149912694229329 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (376875243149912694229329 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 376875243149912694229329 - (4114689050892339677521 : Int) * 1) * (376875243149912694229329 : Int) = (372760554099020354551808 : Int) * 1 * 376875243149912694229329 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G035082P03LogY ^ 2)) = N3.frac (372760554099020354551808) (376875243149912694229329) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1759075431233379697914572628695205189624191230756407870651834225561462288514756498823484931960581739993768511480790521489774970185864306887753625022146967 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (376875243149912694229329 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1739870008356317509053232845967858780378803660345142069622724182826849048874501061376246221459069675667049540393444751819232267555711111763635715266576384 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (372760554099020354551808 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (311308254294792310662557384304444542292405964533139044592818335745052695715666077702199723181639611943941909838475525597313169190239228045719 : Int) * 376875243149912694229329 * (1739870008356317509053232845967858780378803660345142069622724182826849048874501061376246221459069675667049540393444751819232267555711111763635715266576384 : Int) = (311308254294792310662557384304444542292405964533139044592818335745052695715666077702199723181639611943941909838475525597313169190239228045719 : Int) * 1759075431233379697914572628695205189624191230756407870651834225561462288514756498823484931960581739993768511480790521489774970185864306887753625022146967 * (372760554099020354551808 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G035082P03LogY * q11EdgeS005G035082P03LogP6) / ((1 : Rat) - (q11EdgeS005G035082P03LogY ^ 2))) = N3.frac (311308254294792310662557384304444542292405964533139044592818335745052695715666077702199723181639611943941909838475525597313169190239228045719) (1739870008356317509053232845967858780378803660345142069622724182826849048874501061376246221459069675667049540393444751819232267555711111763635715266576384) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (1739870008356317509053232845967858780378803660345142069622724182826849048874501061376246221459069675667049540393444751819232267555711111763635715266576384 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (869935004178158754526616422983929390189401830172571034811362091413424524437250530688123110729534837833524770196722375909616133777855555881817857633288192 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (311308254294792310662557384304444542292405964533139044592818335745052695715666077702199723181639611943941909838475525597313169190239228045719 : Int) * (869935004178158754526616422983929390189401830172571034811362091413424524437250530688123110729534837833524770196722375909616133777855555881817857633288192 : Int) = (311308254294792310662557384304444542292405964533139044592818335745052695715666077702199723181639611943941909838475525597313169190239228045719 : Int) * 1 * 1739870008356317509053232845967858780378803660345142069622724182826849048874501061376246221459069675667049540393444751819232267555711111763635715266576384 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G035082P03LogY * q11EdgeS005G035082P03LogP6) / ((1 : Rat) - (q11EdgeS005G035082P03LogY ^ 2)))) = N3.frac (311308254294792310662557384304444542292405964533139044592818335745052695715666077702199723181639611943941909838475525597313169190239228045719) (869935004178158754526616422983929390189401830172571034811362091413424524437250530688123110729534837833524770196722375909616133777855555881817857633288192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-1 : Int)
  have hBridge60 : (q11EdgeS005G035082P03LogK : Rat) = (-1 : Rat) := by simp only [q11EdgeS005G035082P03LogK, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
  have hBridge61 : (q11EdgeS005G035082P03LogK : Rat) = N3.frac (-1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (-1 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (q11EdgeS005G035082P03LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1356094995933 : Int) * 274877906944 - (339023748983 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge70 : (q11EdgeS005G035082P03LogUp - q11EdgeS005G035082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1356094995932 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (339023748983 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 274877906944 * (1356094995932 : Int) = (1 : Int) * 1099511627776 * (339023748983 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G035082P03LogUp - q11EdgeS005G035082P03LogDown) / q11EdgeS005G035082P03LogDown) = N3.frac (1) (1356094995932) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (256713993493468067825100577683042975793575214207254844905398638675304003646782467403537820830240842805693718131634113780619896159265 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (869935004178158754526616422983929390189401830172571034811362091413424524437250530688123110729534837833524770196722375909616133777855555881817857633288192 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (15948808409932910499654634421372038820139033553163802304874971675912782948016259729282257030041472026947954120273243558342962452594018524499994056610283520 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((53843998202418206550451047331492518625616438788658549101666960687962513627365639591590720554595643238626142027052292120576959537432 : Int) * 869935004178158754526616422983929390189401830172571034811362091413424524437250530688123110729534837833524770196722375909616133777855555881817857633288192 - (311308254294792310662557384304444542292405964533139044592818335745052695715666077702199723181639611943941909838475525597313169190239228045719 : Int) * 256713993493468067825100577683042975793575214207254844905398638675304003646782467403537820830240842805693718131634113780619896159265) * (15948808409932910499654634421372038820139033553163802304874971675912782948016259729282257030041472026947954120273243558342962452594018524499994056610283520 : Int) = (3345153100800970449658416271290876477348841580545273663118564977816909799026030576601959317688020779042380631951606924857779941824607339471432910712374661 : Int) * 256713993493468067825100577683042975793575214207254844905398638675304003646782467403537820830240842805693718131634113780619896159265 * 869935004178158754526616422983929390189401830172571034811362091413424524437250530688123110729534837833524770196722375909616133777855555881817857633288192 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G035082P03LogY * q11EdgeS005G035082P03LogH0)) - ((2 : Rat) * ((q11EdgeS005G035082P03LogY * q11EdgeS005G035082P03LogP6) / ((1 : Rat) - (q11EdgeS005G035082P03LogY ^ 2))))) = N3.frac (3345153100800970449658416271290876477348841580545273663118564977816909799026030576601959317688020779042380631951606924857779941824607339471432910712374661) (15948808409932910499654634421372038820139033553163802304874971675912782948016259729282257030041472026947954120273243558342962452594018524499994056610283520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (-1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G035082P03LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (15948808409932910499654634421372038820139033553163802304874971675912782948016259729282257030041472026947954120273243558342962452594018524499994056610283520 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1520996895783701944318259660851673013700393061939602118003365676490095419694543812683320715908190920538707172419857364496513600596811153841018109952000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((3345153100800970449658416271290876477348841580545273663118564977816909799026030576601959317688020779042380631951606924857779941824607339471432910712374661 : Int) * 500000000000000000000 + (-346573590279972654709 : Int) * 15948808409932910499654634421372038820139033553163802304874971675912782948016259729282257030041472026947954120273243558342962452594018524499994056610283520) * (1520996895783701944318259660851673013700393061939602118003365676490095419694543812683320715908190920538707172419857364496513600596811153841018109952000000000000000000000 : Int) = (-735256050284840670806681509605836793412580147170243718651658165584803315374040194922069485676613537524171404722856186019828730203594754365350030811402960363033276924811 : Int) * 15948808409932910499654634421372038820139033553163802304874971675912782948016259729282257030041472026947954120273243558342962452594018524499994056610283520 * 500000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G035082P03LogY * q11EdgeS005G035082P03LogH0)) - ((2 : Rat) * ((q11EdgeS005G035082P03LogY * q11EdgeS005G035082P03LogP6) / ((1 : Rat) - (q11EdgeS005G035082P03LogY ^ 2))))) + ((q11EdgeS005G035082P03LogK : Rat) * L2.hi)) = N3.frac (-735256050284840670806681509605836793412580147170243718651658165584803315374040194922069485676613537524171404722856186019828730203594754365350030811402960363033276924811) (1520996895783701944318259660851673013700393061939602118003365676490095419694543812683320715908190920538707172419857364496513600596811153841018109952000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (256713993493468067825100577683042975793575214207254844905398638675304003646782467403537820830240842805693718131634113780619896159265 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (869935004178158754526616422983929390189401830172571034811362091413424524437250530688123110729534837833524770196722375909616133777855555881817857633288192 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (47846425229798731498963903264116116460417100659491406914624915027738348844048779187846771090124416080843862360819730675028887357782055573499982169830850560 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((53843998202418206550451047331492518625616438788658549101666960687962513627365639591590720554595643238626142027052292120576959537432 : Int) * 869935004178158754526616422983929390189401830172571034811362091413424524437250530688123110729534837833524770196722375909616133777855555881817857633288192 + (311308254294792310662557384304444542292405964533139044592818335745052695715666077702199723181639611943941909838475525597313169190239228045719 : Int) * 256713993493468067825100577683042975793575214207254844905398638675304003646782467403537820830240842805693718131634113780619896159265) * (47846425229798731498963903264116116460417100659491406914624915027738348844048779187846771090124416080843862360819730675028887357782055573499982169830850560 : Int) = (10035459302437155256947675968045510744320013641287985645454340228355939414010047526334601221611304306677122253168654384655572133289526467025225047222153073 : Int) * 256713993493468067825100577683042975793575214207254844905398638675304003646782467403537820830240842805693718131634113780619896159265 * 869935004178158754526616422983929390189401830172571034811362091413424524437250530688123110729534837833524770196722375909616133777855555881817857633288192 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G035082P03LogY * q11EdgeS005G035082P03LogH0)) + ((2 : Rat) * ((q11EdgeS005G035082P03LogY * q11EdgeS005G035082P03LogP6) / ((1 : Rat) - (q11EdgeS005G035082P03LogY ^ 2))))) = N3.frac (10035459302437155256947675968045510744320013641287985645454340228355939414010047526334601221611304306677122253168654384655572133289526467025225047222153073) (47846425229798731498963903264116116460417100659491406914624915027738348844048779187846771090124416080843862360819730675028887357782055573499982169830850560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (47846425229798731498963903264116116460417100659491406914624915027738348844048779187846771090124416080843862360819730675028887357782055573499982169830850560 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1356094995932 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (47846425229798731498963903264116116460417100659491406914624915027738348844048779187846771090124416080843862360819730675028887357782055573499982169830850560 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((10035459302437155256947675968045510744320013641287985645454340228355939414010047526334601221611304306677122253168654384655572133289526467025225047222153073 : Int) * 1356094995932 + (1 : Int) * 47846425229798731498963903264116116460417100659491406914624915027738348844048779187846771090124416080843862360819730675028887357782055573499982169830850560) * (47846425229798731498963903264116116460417100659491406914624915027738348844048779187846771090124416080843862360819730675028887357782055573499982169830850560 : Int) = (10035459302472437759555036036555242482849913706401455251596303560349739073752554773007266675471284497882401996773580189518548477024749038948775741058871153 : Int) * 47846425229798731498963903264116116460417100659491406914624915027738348844048779187846771090124416080843862360819730675028887357782055573499982169830850560 * 1356094995932 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G035082P03LogY * q11EdgeS005G035082P03LogH0)) + ((2 : Rat) * ((q11EdgeS005G035082P03LogY * q11EdgeS005G035082P03LogP6) / ((1 : Rat) - (q11EdgeS005G035082P03LogY ^ 2))))) + ((q11EdgeS005G035082P03LogUp - q11EdgeS005G035082P03LogDown) / q11EdgeS005G035082P03LogDown)) = N3.frac (10035459302472437759555036036555242482849913706401455251596303560349739073752554773007266675471284497882401996773580189518548477024749038948775741058871153) (47846425229798731498963903264116116460417100659491406914624915027738348844048779187846771090124416080843862360819730675028887357782055573499982169830850560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (-1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G035082P03LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (47846425229798731498963903264116116460417100659491406914624915027738348844048779187846771090124416080843862360819730675028887357782055573499982169830850560 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (4562990687351105832954778982555019041101179185818806354010097029470286259083631438049962147724572761616121517259572093489540801790433461523054329856000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((10035459302472437759555036036555242482849913706401455251596303560349739073752554773007266675471284497882401996773580189518548477024749038948775741058871153 : Int) * 1000000000000000000000 + (-693147180559945309417 : Int) * 47846425229798731498963903264116116460417100659491406914624915027738348844048779187846771090124416080843862360819730675028887357782055573499982169830850560) * (4562990687351105832954778982555019041101179185818806354010097029470286259083631438049962147724572761616121517259572093489540801790433461523054329856000000000000000000000 : Int) = (-2205768150847891457207295653398617349851544985193807024685421719696905188852348249882601825631518417524839379725582658036402264036864322985890609833088006152662225663327 : Int) * 47846425229798731498963903264116116460417100659491406914624915027738348844048779187846771090124416080843862360819730675028887357782055573499982169830850560 * 1000000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G035082P03LogY * q11EdgeS005G035082P03LogH0)) + ((2 : Rat) * ((q11EdgeS005G035082P03LogY * q11EdgeS005G035082P03LogP6) / ((1 : Rat) - (q11EdgeS005G035082P03LogY ^ 2))))) + ((q11EdgeS005G035082P03LogUp - q11EdgeS005G035082P03LogDown) / q11EdgeS005G035082P03LogDown)) + ((q11EdgeS005G035082P03LogK : Rat) * L2.lo)) = N3.frac (-2205768150847891457207295653398617349851544985193807024685421719696905188852348249882601825631518417524839379725582658036402264036864322985890609833088006152662225663327) (4562990687351105832954778982555019041101179185818806354010097029470286259083631438049962147724572761616121517259572093489540801790433461523054329856000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1520996895783701944318259660851673013700393061939602118003365676490095419694543812683320715908190920538707172419857364496513600596811153841018109952000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (-531508367257 : Int) * 1520996895783701944318259660851673013700393061939602118003365676490095419694543812683320715908190920538707172419857364496513600596811153841018109952000000000000000000000 ≤ (-735256050284840670806681509605836793412580147170243718651658165584803315374040194922069485676613537524171404722856186019828730203594754365350030811402960363033276924811 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (-735256050284840670806681509605836793412580147170243718651658165584803315374040194922069485676613537524171404722856186019828730203594754365350030811402960363033276924811 : Int) * 1099511627776 < ((-531508367257 : Int)+1) * 1520996895783701944318259660851673013700393061939602118003365676490095419694543812683320715908190920538707172419857364496513600596811153841018109952000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G035082P03LogY * q11EdgeS005G035082P03LogH0)) - ((2 : Rat) * ((q11EdgeS005G035082P03LogY * q11EdgeS005G035082P03LogP6) / ((1 : Rat) - (q11EdgeS005G035082P03LogY ^ 2))))) + ((q11EdgeS005G035082P03LogK : Rat) * L2.hi))) = N3.frac (-531508367257) 1099511627776 := root129_rdn_cert (-531508367257 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (4562990687351105832954778982555019041101179185818806354010097029470286259083631438049962147724572761616121517259572093489540801790433461523054329856000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((-531508367255 : Int)-1) * 4562990687351105832954778982555019041101179185818806354010097029470286259083631438049962147724572761616121517259572093489540801790433461523054329856000000000000000000000 < (-2205768150847891457207295653398617349851544985193807024685421719696905188852348249882601825631518417524839379725582658036402264036864322985890609833088006152662225663327 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (-2205768150847891457207295653398617349851544985193807024685421719696905188852348249882601825631518417524839379725582658036402264036864322985890609833088006152662225663327 : Int) * 1099511627776 ≤ (-531508367255 : Int) * 4562990687351105832954778982555019041101179185818806354010097029470286259083631438049962147724572761616121517259572093489540801790433461523054329856000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G035082P03LogY * q11EdgeS005G035082P03LogH0)) + ((2 : Rat) * ((q11EdgeS005G035082P03LogY * q11EdgeS005G035082P03LogP6) / ((1 : Rat) - (q11EdgeS005G035082P03LogY ^ 2))))) + ((q11EdgeS005G035082P03LogUp - q11EdgeS005G035082P03LogDown) / q11EdgeS005G035082P03LogDown)) + ((q11EdgeS005G035082P03LogK : Rat) * L2.lo))) = N3.frac (-531508367255) 1099511627776 := root129_rup_cert (-531508367255 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G035082P03LogPositive.lo = N3.frac (-531508367257) (1099511627776) := by simp only [q11EdgeS005G035082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G035082P03LogPositive.hi = N3.frac (-531508367255) (1099511627776) := by simp only [q11EdgeS005G035082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (-531508367257 : Int) * 1099511627776 = (-531508367257 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G035082P03LogY * q11EdgeS005G035082P03LogH0)) - ((2 : Rat) * ((q11EdgeS005G035082P03LogY * q11EdgeS005G035082P03LogP6) / ((1 : Rat) - (q11EdgeS005G035082P03LogY ^ 2))))) + ((q11EdgeS005G035082P03LogK : Rat) * L2.hi))) = q11EdgeS005G035082P03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (-531508367255 : Int) * 1099511627776 = (-531508367255 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G035082P03LogY * q11EdgeS005G035082P03LogH0)) + ((2 : Rat) * ((q11EdgeS005G035082P03LogY * q11EdgeS005G035082P03LogP6) / ((1 : Rat) - (q11EdgeS005G035082P03LogY ^ 2))))) + ((q11EdgeS005G035082P03LogUp - q11EdgeS005G035082P03LogDown) / q11EdgeS005G035082P03LogDown)) + ((q11EdgeS005G035082P03LogK : Rat) * L2.lo))) = q11EdgeS005G035082P03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G035082P03LogValue : QI := ⟨((-531508367257 : Rat) / 1099511627776), ((-531508367255 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G035082P03LogValue_exact : logI q11EdgeS005G035082P03LogArgument = q11EdgeS005G035082P03LogValue := by
  refine q11LogI082_exact q11EdgeS005G035082P03LogArgument q11EdgeS005G035082P03LogK q11EdgeS005G035082P03LogPositive q11EdgeS005G035082P03LogValue q11EdgeS005G035082P03LogK_exact q11EdgeS005G035082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082P03LogArgument = N3.frac (2550139488098179428069603613637875771921) (4135267850741317626016098836386501562500) := by simp only [q11EdgeS005G035082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (4135267850741317626016098836386501562500 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 4135267850741317626016098836386501562500 < (2550139488098179428069603613637875771921 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G035082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G035082P03LogPositive.lo = N3.frac (-531508367257) (1099511627776) := by simp only [q11EdgeS005G035082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G035082P03LogPositive.hi = N3.frac (-531508367255) (1099511627776) := by simp only [q11EdgeS005G035082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G035082P03LogValue.lo = N3.frac (-531508367257) (1099511627776) := by simp only [q11EdgeS005G035082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G035082P03LogValue.hi = N3.frac (-531508367255) (1099511627776) := by simp only [q11EdgeS005G035082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-531508367257 : Int) * 1099511627776 = (-531508367257 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G035082P03LogPositive.lo = q11EdgeS005G035082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-531508367255 : Int) * 1099511627776 = (-531508367255 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G035082P03LogPositive.hi = q11EdgeS005G035082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G035082P03AtanMagnitude : Rat := ((47852704908912538089 : Rat) / 16132517503437500000)
def q11EdgeS005G035082P03AtanReduced : Rat := ((16132517503437500000 : Rat) / 47852704908912538089)
def q11EdgeS005G035082P03AtanRatio : Rat := ((16677365104837461911 : Rat) / 207543337139087652356)
def q11EdgeS005G035082P03AtanDown : Rat := ((88352423673 : Rat) / 1099511627776)
def q11EdgeS005G035082P03AtanUp : Rat := ((44176211837 : Rat) / 549755813888)
def q11EdgeS005G035082P03AtanIndex : Nat := 1
theorem q11EdgeS005G035082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G035082P03AtanArgument = q11EdgeS005G035082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS005G035082P03AtanArgument = N3.frac (-47852704908912538089) (16132517503437500000) := by simp only [q11EdgeS005G035082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (16132517503437500000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-47852704908912538089 : Int) * 1 < (0 : Int) * 16132517503437500000 := by decide +kernel
  have hBridge6 : q11EdgeS005G035082P03AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G035082P03AtanArgument) = N3.frac (47852704908912538089) (16132517503437500000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-47852704908912538089) (16132517503437500000))
  have hBridge8 : q11EdgeS005G035082P03AtanMagnitude = N3.frac (47852704908912538089) (16132517503437500000) := by simp only [q11EdgeS005G035082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (16132517503437500000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (16132517503437500000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (47852704908912538089 : Int) * 16132517503437500000 = (47852704908912538089 : Int) * 16132517503437500000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G035082P03AtanArgument) = q11EdgeS005G035082P03AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G035082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS005G035082P03AtanMagnitude = q11EdgeS005G035082P03AtanReduced := by
  have hBridge1 : q11EdgeS005G035082P03AtanMagnitude = N3.frac (47852704908912538089) (16132517503437500000) := by simp only [q11EdgeS005G035082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (16132517503437500000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 16132517503437500000 < (47852704908912538089 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G035082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (16132517503437500000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (47852704908912538089 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (47852704908912538089 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 16132517503437500000 * (47852704908912538089 : Int) = (16132517503437500000 : Int) * 1 * (47852704908912538089 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G035082P03AtanMagnitude) = N3.frac (16132517503437500000) (47852704908912538089) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G035082P03AtanReduced = N3.frac (16132517503437500000) (47852704908912538089) := by simp only [q11EdgeS005G035082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (47852704908912538089 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (47852704908912538089 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (16132517503437500000 : Int) * 47852704908912538089 = (16132517503437500000 : Int) * 47852704908912538089 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G035082P03AtanMagnitude) = q11EdgeS005G035082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G035082P03AtanIndex_exact : atIdx q11EdgeS005G035082P03AtanReduced = q11EdgeS005G035082P03AtanIndex := by
  have hBridge1 : q11EdgeS005G035082P03AtanReduced = N3.frac (16132517503437500000) (47852704908912538089) := by simp only [q11EdgeS005G035082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (47852704908912538089 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 47852704908912538089 ≤ (16132517503437500000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G035082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (47852704908912538089 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (16132517503437500000 : Int) * 8 < (3 : Int) * 47852704908912538089 := by decide +kernel
  have hBridge25 : q11EdgeS005G035082P03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G035082P03AtanIndex]
theorem q11EdgeS005G035082P03AtanRatio_exact : (q11EdgeS005G035082P03AtanReduced - (q11EdgeS005G035082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS005G035082P03AtanReduced * ((q11EdgeS005G035082P03AtanIndex : Rat) / 4)) = q11EdgeS005G035082P03AtanRatio := by
  have hBridge1 : q11EdgeS005G035082P03AtanReduced = N3.frac (16132517503437500000) (47852704908912538089) := by simp only [q11EdgeS005G035082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G035082P03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G035082P03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G035082P03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G035082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (47852704908912538089 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (191410819635650152356 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((16132517503437500000 : Int) * 4 - (1 : Int) * 47852704908912538089) * (191410819635650152356 : Int) = (16677365104837461911 : Int) * 47852704908912538089 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G035082P03AtanReduced - ((q11EdgeS005G035082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (16677365104837461911) (191410819635650152356) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (47852704908912538089 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (47852704908912538089 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (16132517503437500000 : Int) * (1 : Int) * (47852704908912538089 : Int) = (4033129375859375000 : Int) * 47852704908912538089 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G035082P03AtanReduced * ((q11EdgeS005G035082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (4033129375859375000) (47852704908912538089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (47852704908912538089 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (47852704908912538089 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 47852704908912538089 + (4033129375859375000 : Int) * 1) * (47852704908912538089 : Int) = (51885834284771913089 : Int) * 1 * 47852704908912538089 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G035082P03AtanReduced * ((q11EdgeS005G035082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (51885834284771913089) (47852704908912538089) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (191410819635650152356 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (47852704908912538089 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (207543337139087652356 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (51885834284771913089 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (16677365104837461911 : Int) * 47852704908912538089 * (207543337139087652356 : Int) = (16677365104837461911 : Int) * 191410819635650152356 * (51885834284771913089 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G035082P03AtanReduced - ((q11EdgeS005G035082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G035082P03AtanReduced * ((q11EdgeS005G035082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (16677365104837461911) (207543337139087652356) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G035082P03AtanRatio = N3.frac (16677365104837461911) (207543337139087652356) := by simp only [q11EdgeS005G035082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (207543337139087652356 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (207543337139087652356 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (16677365104837461911 : Int) * 207543337139087652356 = (16677365104837461911 : Int) * 207543337139087652356 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G035082P03AtanReduced - ((q11EdgeS005G035082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G035082P03AtanReduced * ((q11EdgeS005G035082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G035082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G035082P03AtanDown_exact : rdn q11EdgeS005G035082P03AtanRatio = q11EdgeS005G035082P03AtanDown := by
  have hBridge1 : q11EdgeS005G035082P03AtanRatio = N3.frac (16677365104837461911) (207543337139087652356) := by simp only [q11EdgeS005G035082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (207543337139087652356 : Nat) := by decide +kernel
  have hInt3 : (88352423673 : Int) * 207543337139087652356 ≤ (16677365104837461911 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (16677365104837461911 : Int) * 1099511627776 < ((88352423673 : Int)+1) * 207543337139087652356 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G035082P03AtanRatio) = N3.frac (88352423673) 1099511627776 := root129_rdn_cert (88352423673 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G035082P03AtanDown = N3.frac (88352423673) (1099511627776) := by simp only [q11EdgeS005G035082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (88352423673 : Int) * 1099511627776 = (88352423673 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G035082P03AtanRatio) = q11EdgeS005G035082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G035082P03AtanUp_exact : rup q11EdgeS005G035082P03AtanRatio = q11EdgeS005G035082P03AtanUp := by
  have hBridge1 : q11EdgeS005G035082P03AtanRatio = N3.frac (16677365104837461911) (207543337139087652356) := by simp only [q11EdgeS005G035082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (207543337139087652356 : Nat) := by decide +kernel
  have hInt3 : ((88352423674 : Int)-1) * 207543337139087652356 < (16677365104837461911 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (16677365104837461911 : Int) * 1099511627776 ≤ (88352423674 : Int) * 207543337139087652356 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G035082P03AtanRatio) = N3.frac (88352423674) 1099511627776 := root129_rup_cert (88352423674 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G035082P03AtanUp = N3.frac (44176211837) (549755813888) := by simp only [q11EdgeS005G035082P03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (88352423674 : Int) * 549755813888 = (44176211837 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G035082P03AtanRatio) = q11EdgeS005G035082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G035082P03AtanH0 : Rat := ((992034646129207338185195321771014383246323103277768211494716579067241935191475936797581120193160469958528242360724690165517 : Rat) / (385 * 2 ^ 400))
def q11EdgeS005G035082P03AtanH1 : Rat := ((819183614572179795444061871539828519867939353130117445678833613737185055265334815295654540791164201 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS005G035082P03AtanH2 : Rat := ((135422880036610221030546572997433196184925432082783705464361269654450810157 : Rat) / (385 * 2 ^ 240))
def q11EdgeS005G035082P03AtanH3 : Rat := ((15996205295273539389249117313795589679101068428711 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G035082P03AtanH4 : Rat := ((13227928658840881304469575 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G035082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G035082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G035082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G035082P03AtanP1 : Rat := ((7806150768893290810929 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G035082P03AtanP2 : Rat := ((60935989826693315324359480759834190425843041 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G035082P03AtanP3 : Rat := ((475675523838915770086763095658141472380814558606687025933361395089 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G035082P03AtanP4 : Rat := ((3713194856158871221379239105234789646487317949957234830784681620853664432085875568127681 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G035082P03AtanP5 : Rat := ((28985758881455184958978194943987327201405599129572243729317748620124449760624893425871569393428772746702225649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G035082P03AtanP6 : Rat := ((226267203979426925081717251108837706576262695573253369654193613652867700591262968471854033472060323702028933267953534292484353317921 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G035082P03AtanH6_exact : hsum (-q11EdgeS005G035082P03AtanDown ^ 2) 6 0 = q11EdgeS005G035082P03AtanH6 := by
  have hBridge1 : q11EdgeS005G035082P03AtanDown = N3.frac (88352423673) (1099511627776) := by simp only [q11EdgeS005G035082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (88352423673 : Int) * (88352423673 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7806150768893290810929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G035082P03AtanDown * q11EdgeS005G035082P03AtanDown) = N3.frac (7806150768893290810929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P03AtanDown ^ 2) = (q11EdgeS005G035082P03AtanDown * q11EdgeS005G035082P03AtanDown) := pow_two q11EdgeS005G035082P03AtanDown
  have hBridge8 : (q11EdgeS005G035082P03AtanDown ^ 2) = N3.frac (7806150768893290810929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082P03AtanDown ^ 2)) = N3.frac (-7806150768893290810929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7806150768893290810929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082P03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G035082P03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G035082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G035082P03AtanH5_exact : hsum (-q11EdgeS005G035082P03AtanDown ^ 2) 5 1 = q11EdgeS005G035082P03AtanH5 := by
  have hBridge1 : q11EdgeS005G035082P03AtanDown = N3.frac (88352423673) (1099511627776) := by simp only [q11EdgeS005G035082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (88352423673 : Int) * (88352423673 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7806150768893290810929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G035082P03AtanDown * q11EdgeS005G035082P03AtanDown) = N3.frac (7806150768893290810929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P03AtanDown ^ 2) = (q11EdgeS005G035082P03AtanDown * q11EdgeS005G035082P03AtanDown) := pow_two q11EdgeS005G035082P03AtanDown
  have hBridge8 : (q11EdgeS005G035082P03AtanDown ^ 2) = N3.frac (7806150768893290810929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082P03AtanDown ^ 2)) = N3.frac (-7806150768893290810929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7806150768893290810929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082P03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G035082P03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G035082P03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G035082P03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-7806150768893290810929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G035082P03AtanDown ^ 2)) * q11EdgeS005G035082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G035082P03AtanDown ^ 2)) * q11EdgeS005G035082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G035082P03AtanDown ^ 2)) * q11EdgeS005G035082P03AtanH6)) = q11EdgeS005G035082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G035082P03AtanDown ^ 2) 5 0 q11EdgeS005G035082P03AtanH6 q11EdgeS005G035082P03AtanH5 q11EdgeS005G035082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_cad8d295d05503a8 : q11EdgeS005G035082P03AtanH4 = N3.frac (13227928658840881304469575) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G035082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P03AtanH4_exact : hsum (-q11EdgeS005G035082P03AtanDown ^ 2) 4 2 = q11EdgeS005G035082P03AtanH4 := by
  have hBridge1 : q11EdgeS005G035082P03AtanDown = N3.frac (88352423673) (1099511627776) := by simp only [q11EdgeS005G035082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (88352423673 : Int) * (88352423673 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7806150768893290810929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G035082P03AtanDown * q11EdgeS005G035082P03AtanDown) = N3.frac (7806150768893290810929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P03AtanDown ^ 2) = (q11EdgeS005G035082P03AtanDown * q11EdgeS005G035082P03AtanDown) := pow_two q11EdgeS005G035082P03AtanDown
  have hBridge8 : (q11EdgeS005G035082P03AtanDown ^ 2) = N3.frac (7806150768893290810929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082P03AtanDown ^ 2)) = N3.frac (-7806150768893290810929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7806150768893290810929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082P03AtanH4 = N3.frac (13227928658840881304469575) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cad8d295d05503a8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G035082P03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G035082P03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7806150768893290810929 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-7806150768893290810929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G035082P03AtanDown ^ 2)) * q11EdgeS005G035082P03AtanH5) = N3.frac (-7806150768893290810929) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-7806150768893290810929 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13227928658840881304469575 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G035082P03AtanDown ^ 2)) * q11EdgeS005G035082P03AtanH5)) = N3.frac (13227928658840881304469575) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13227928658840881304469575 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13227928658840881304469575 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G035082P03AtanDown ^ 2)) * q11EdgeS005G035082P03AtanH5)) = q11EdgeS005G035082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G035082P03AtanDown ^ 2) 4 1 q11EdgeS005G035082P03AtanH5 q11EdgeS005G035082P03AtanH4 q11EdgeS005G035082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_19a1d1e31a8fd6f2 : q11EdgeS005G035082P03AtanH3 = N3.frac (15996205295273539389249117313795589679101068428711) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G035082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P03AtanH3_exact : hsum (-q11EdgeS005G035082P03AtanDown ^ 2) 3 3 = q11EdgeS005G035082P03AtanH3 := by
  have hBridge1 : q11EdgeS005G035082P03AtanDown = N3.frac (88352423673) (1099511627776) := by simp only [q11EdgeS005G035082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (88352423673 : Int) * (88352423673 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7806150768893290810929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G035082P03AtanDown * q11EdgeS005G035082P03AtanDown) = N3.frac (7806150768893290810929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P03AtanDown ^ 2) = (q11EdgeS005G035082P03AtanDown * q11EdgeS005G035082P03AtanDown) := pow_two q11EdgeS005G035082P03AtanDown
  have hBridge8 : (q11EdgeS005G035082P03AtanDown ^ 2) = N3.frac (7806150768893290810929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082P03AtanDown ^ 2)) = N3.frac (-7806150768893290810929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7806150768893290810929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082P03AtanH3 = N3.frac (15996205295273539389249117313795589679101068428711) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_19a1d1e31a8fd6f2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G035082P03AtanH4 = N3.frac (13227928658840881304469575) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cad8d295d05503a8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7806150768893290810929 : Int) * (13227928658840881304469575 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-11473245052341815855916549440503362444884220575 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G035082P03AtanDown ^ 2)) * q11EdgeS005G035082P03AtanH4) = N3.frac (-11473245052341815855916549440503362444884220575) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-11473245052341815855916549440503362444884220575 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15996205295273539389249117313795589679101068428711 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G035082P03AtanDown ^ 2)) * q11EdgeS005G035082P03AtanH4)) = N3.frac (15996205295273539389249117313795589679101068428711) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15996205295273539389249117313795589679101068428711 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15996205295273539389249117313795589679101068428711 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G035082P03AtanDown ^ 2)) * q11EdgeS005G035082P03AtanH4)) = q11EdgeS005G035082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G035082P03AtanDown ^ 2) 3 2 q11EdgeS005G035082P03AtanH4 q11EdgeS005G035082P03AtanH3 q11EdgeS005G035082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0fbb2142521347ca : q11EdgeS005G035082P03AtanH2 = N3.frac (135422880036610221030546572997433196184925432082783705464361269654450810157) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G035082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P03AtanH2_exact : hsum (-q11EdgeS005G035082P03AtanDown ^ 2) 2 4 = q11EdgeS005G035082P03AtanH2 := by
  have hBridge1 : q11EdgeS005G035082P03AtanDown = N3.frac (88352423673) (1099511627776) := by simp only [q11EdgeS005G035082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (88352423673 : Int) * (88352423673 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7806150768893290810929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G035082P03AtanDown * q11EdgeS005G035082P03AtanDown) = N3.frac (7806150768893290810929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P03AtanDown ^ 2) = (q11EdgeS005G035082P03AtanDown * q11EdgeS005G035082P03AtanDown) := pow_two q11EdgeS005G035082P03AtanDown
  have hBridge8 : (q11EdgeS005G035082P03AtanDown ^ 2) = N3.frac (7806150768893290810929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082P03AtanDown ^ 2)) = N3.frac (-7806150768893290810929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7806150768893290810929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082P03AtanH2 = N3.frac (135422880036610221030546572997433196184925432082783705464361269654450810157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0fbb2142521347ca
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G035082P03AtanH3 = N3.frac (15996205295273539389249117313795589679101068428711) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_19a1d1e31a8fd6f2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-7806150768893290810929 : Int) * (15996205295273539389249117313795589679101068428711 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-124868790265074469473466911954305906758165595327790862200481569016182519 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G035082P03AtanDown ^ 2)) * q11EdgeS005G035082P03AtanH3) = N3.frac (-124868790265074469473466911954305906758165595327790862200481569016182519) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-124868790265074469473466911954305906758165595327790862200481569016182519 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135422880036610221030546572997433196184925432082783705464361269654450810157 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G035082P03AtanDown ^ 2)) * q11EdgeS005G035082P03AtanH3)) = N3.frac (135422880036610221030546572997433196184925432082783705464361269654450810157) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135422880036610221030546572997433196184925432082783705464361269654450810157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135422880036610221030546572997433196184925432082783705464361269654450810157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G035082P03AtanDown ^ 2)) * q11EdgeS005G035082P03AtanH3)) = q11EdgeS005G035082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G035082P03AtanDown ^ 2) 2 3 q11EdgeS005G035082P03AtanH3 q11EdgeS005G035082P03AtanH2 q11EdgeS005G035082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3b773918e59a3a86 : q11EdgeS005G035082P03AtanH1 = N3.frac (819183614572179795444061871539828519867939353130117445678833613737185055265334815295654540791164201) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G035082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P03AtanH1_exact : hsum (-q11EdgeS005G035082P03AtanDown ^ 2) 1 5 = q11EdgeS005G035082P03AtanH1 := by
  have hBridge1 : q11EdgeS005G035082P03AtanDown = N3.frac (88352423673) (1099511627776) := by simp only [q11EdgeS005G035082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (88352423673 : Int) * (88352423673 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7806150768893290810929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G035082P03AtanDown * q11EdgeS005G035082P03AtanDown) = N3.frac (7806150768893290810929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P03AtanDown ^ 2) = (q11EdgeS005G035082P03AtanDown * q11EdgeS005G035082P03AtanDown) := pow_two q11EdgeS005G035082P03AtanDown
  have hBridge8 : (q11EdgeS005G035082P03AtanDown ^ 2) = N3.frac (7806150768893290810929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082P03AtanDown ^ 2)) = N3.frac (-7806150768893290810929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7806150768893290810929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082P03AtanH1 = N3.frac (819183614572179795444061871539828519867939353130117445678833613737185055265334815295654540791164201) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3b773918e59a3a86
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G035082P03AtanH2 = N3.frac (135422880036610221030546572997433196184925432082783705464361269654450810157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0fbb2142521347ca
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-7806150768893290810929 : Int) * (135422880036610221030546572997433196184925432082783705464361269654450810157 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-1057131419123528759340495111816348084700629325731290250259135091456513053403932154395287559805853 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G035082P03AtanDown ^ 2)) * q11EdgeS005G035082P03AtanH2) = N3.frac (-1057131419123528759340495111816348084700629325731290250259135091456513053403932154395287559805853) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-1057131419123528759340495111816348084700629325731290250259135091456513053403932154395287559805853 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (819183614572179795444061871539828519867939353130117445678833613737185055265334815295654540791164201 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G035082P03AtanDown ^ 2)) * q11EdgeS005G035082P03AtanH2)) = N3.frac (819183614572179795444061871539828519867939353130117445678833613737185055265334815295654540791164201) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (819183614572179795444061871539828519867939353130117445678833613737185055265334815295654540791164201 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (819183614572179795444061871539828519867939353130117445678833613737185055265334815295654540791164201 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G035082P03AtanDown ^ 2)) * q11EdgeS005G035082P03AtanH2)) = q11EdgeS005G035082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G035082P03AtanDown ^ 2) 1 4 q11EdgeS005G035082P03AtanH2 q11EdgeS005G035082P03AtanH1 q11EdgeS005G035082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6702010e6b15aa26 : q11EdgeS005G035082P03AtanH0 = N3.frac (992034646129207338185195321771014383246323103277768211494716579067241935191475936797581120193160469958528242360724690165517) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G035082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P03AtanH0_exact : hsum (-q11EdgeS005G035082P03AtanDown ^ 2) 0 6 = q11EdgeS005G035082P03AtanH0 := by
  have hBridge1 : q11EdgeS005G035082P03AtanDown = N3.frac (88352423673) (1099511627776) := by simp only [q11EdgeS005G035082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (88352423673 : Int) * (88352423673 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7806150768893290810929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G035082P03AtanDown * q11EdgeS005G035082P03AtanDown) = N3.frac (7806150768893290810929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P03AtanDown ^ 2) = (q11EdgeS005G035082P03AtanDown * q11EdgeS005G035082P03AtanDown) := pow_two q11EdgeS005G035082P03AtanDown
  have hBridge8 : (q11EdgeS005G035082P03AtanDown ^ 2) = N3.frac (7806150768893290810929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082P03AtanDown ^ 2)) = N3.frac (-7806150768893290810929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7806150768893290810929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082P03AtanH0 = N3.frac (992034646129207338185195321771014383246323103277768211494716579067241935191475936797581120193160469958528242360724690165517) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6702010e6b15aa26
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G035082P03AtanH1 = N3.frac (819183614572179795444061871539828519867939353130117445678833613737185055265334815295654540791164201) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3b773918e59a3a86
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-7806150768893290810929 : Int) * (819183614572179795444061871539828519867939353130117445678833613737185055265334815295654540791164201 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-2131556934252468832333559450145188370613626961482840945087273200907399285007923134832340819692595144294478848783094784243 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G035082P03AtanDown ^ 2)) * q11EdgeS005G035082P03AtanH1) = N3.frac (-2131556934252468832333559450145188370613626961482840945087273200907399285007923134832340819692595144294478848783094784243) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-2131556934252468832333559450145188370613626961482840945087273200907399285007923134832340819692595144294478848783094784243 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (992034646129207338185195321771014383246323103277768211494716579067241935191475936797581120193160469958528242360724690165517 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G035082P03AtanDown ^ 2)) * q11EdgeS005G035082P03AtanH1)) = N3.frac (992034646129207338185195321771014383246323103277768211494716579067241935191475936797581120193160469958528242360724690165517) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (992034646129207338185195321771014383246323103277768211494716579067241935191475936797581120193160469958528242360724690165517 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (992034646129207338185195321771014383246323103277768211494716579067241935191475936797581120193160469958528242360724690165517 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G035082P03AtanDown ^ 2)) * q11EdgeS005G035082P03AtanH1)) = q11EdgeS005G035082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G035082P03AtanDown ^ 2) 0 5 q11EdgeS005G035082P03AtanH1 q11EdgeS005G035082P03AtanH0 q11EdgeS005G035082P03AtanH1_exact hBridge33
theorem q11EdgeS005G035082P03AtanP0_exact : (q11EdgeS005G035082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G035082P03AtanP0 := by
  have hBridge1 : q11EdgeS005G035082P03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G035082P03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G035082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_eff4318a879b8e72 : q11EdgeS005G035082P03AtanP1 = N3.frac (7806150768893290810929) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G035082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P03AtanP1_exact : (q11EdgeS005G035082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G035082P03AtanP1 := by
  have hBridge1 : q11EdgeS005G035082P03AtanP1 = N3.frac (7806150768893290810929) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_eff4318a879b8e72
  have hBridge2 : q11EdgeS005G035082P03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G035082P03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082P03AtanDown = N3.frac (88352423673) (1099511627776) := by simp only [q11EdgeS005G035082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (88352423673 : Int) * (88352423673 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7806150768893290810929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G035082P03AtanDown * q11EdgeS005G035082P03AtanDown) = N3.frac (7806150768893290810929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P03AtanDown ^ 2) = (q11EdgeS005G035082P03AtanDown * q11EdgeS005G035082P03AtanDown) := pow_two q11EdgeS005G035082P03AtanDown
  have hBridge10 : (q11EdgeS005G035082P03AtanDown ^ 2) = N3.frac (7806150768893290810929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (7806150768893290810929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7806150768893290810929 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G035082P03AtanP0 * (q11EdgeS005G035082P03AtanDown ^ 2)) = N3.frac (7806150768893290810929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7806150768893290810929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (7806150768893290810929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082P03AtanP0 * (q11EdgeS005G035082P03AtanDown ^ 2)) = q11EdgeS005G035082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P03AtanDown ^ 2) 0 q11EdgeS005G035082P03AtanP0 q11EdgeS005G035082P03AtanP1 q11EdgeS005G035082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0935531cdd868f9c : q11EdgeS005G035082P03AtanP2 = N3.frac (60935989826693315324359480759834190425843041) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G035082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P03AtanP2_exact : (q11EdgeS005G035082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G035082P03AtanP2 := by
  have hBridge1 : q11EdgeS005G035082P03AtanP2 = N3.frac (60935989826693315324359480759834190425843041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0935531cdd868f9c
  have hBridge2 : q11EdgeS005G035082P03AtanP1 = N3.frac (7806150768893290810929) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_eff4318a879b8e72
  have hBridge3 : q11EdgeS005G035082P03AtanDown = N3.frac (88352423673) (1099511627776) := by simp only [q11EdgeS005G035082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (88352423673 : Int) * (88352423673 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7806150768893290810929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G035082P03AtanDown * q11EdgeS005G035082P03AtanDown) = N3.frac (7806150768893290810929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P03AtanDown ^ 2) = (q11EdgeS005G035082P03AtanDown * q11EdgeS005G035082P03AtanDown) := pow_two q11EdgeS005G035082P03AtanDown
  have hBridge10 : (q11EdgeS005G035082P03AtanDown ^ 2) = N3.frac (7806150768893290810929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7806150768893290810929 : Int) * (7806150768893290810929 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (60935989826693315324359480759834190425843041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G035082P03AtanP1 * (q11EdgeS005G035082P03AtanDown ^ 2)) = N3.frac (60935989826693315324359480759834190425843041) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (60935989826693315324359480759834190425843041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (60935989826693315324359480759834190425843041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082P03AtanP1 * (q11EdgeS005G035082P03AtanDown ^ 2)) = q11EdgeS005G035082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P03AtanDown ^ 2) 1 q11EdgeS005G035082P03AtanP1 q11EdgeS005G035082P03AtanP2 q11EdgeS005G035082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_90c0f9aa27f7d9e0 : q11EdgeS005G035082P03AtanP3 = N3.frac (475675523838915770086763095658141472380814558606687025933361395089) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G035082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P03AtanP3_exact : (q11EdgeS005G035082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G035082P03AtanP3 := by
  have hBridge1 : q11EdgeS005G035082P03AtanP3 = N3.frac (475675523838915770086763095658141472380814558606687025933361395089) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_90c0f9aa27f7d9e0
  have hBridge2 : q11EdgeS005G035082P03AtanP2 = N3.frac (60935989826693315324359480759834190425843041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0935531cdd868f9c
  have hBridge3 : q11EdgeS005G035082P03AtanDown = N3.frac (88352423673) (1099511627776) := by simp only [q11EdgeS005G035082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (88352423673 : Int) * (88352423673 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7806150768893290810929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G035082P03AtanDown * q11EdgeS005G035082P03AtanDown) = N3.frac (7806150768893290810929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P03AtanDown ^ 2) = (q11EdgeS005G035082P03AtanDown * q11EdgeS005G035082P03AtanDown) := pow_two q11EdgeS005G035082P03AtanDown
  have hBridge10 : (q11EdgeS005G035082P03AtanDown ^ 2) = N3.frac (7806150768893290810929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (60935989826693315324359480759834190425843041 : Int) * (7806150768893290810929 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (475675523838915770086763095658141472380814558606687025933361395089 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G035082P03AtanP2 * (q11EdgeS005G035082P03AtanDown ^ 2)) = N3.frac (475675523838915770086763095658141472380814558606687025933361395089) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (475675523838915770086763095658141472380814558606687025933361395089 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (475675523838915770086763095658141472380814558606687025933361395089 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082P03AtanP2 * (q11EdgeS005G035082P03AtanDown ^ 2)) = q11EdgeS005G035082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P03AtanDown ^ 2) 2 q11EdgeS005G035082P03AtanP2 q11EdgeS005G035082P03AtanP3 q11EdgeS005G035082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_08411a21e64f4c5e : q11EdgeS005G035082P03AtanP4 = N3.frac (3713194856158871221379239105234789646487317949957234830784681620853664432085875568127681) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G035082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P03AtanP4_exact : (q11EdgeS005G035082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G035082P03AtanP4 := by
  have hBridge1 : q11EdgeS005G035082P03AtanP4 = N3.frac (3713194856158871221379239105234789646487317949957234830784681620853664432085875568127681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_08411a21e64f4c5e
  have hBridge2 : q11EdgeS005G035082P03AtanP3 = N3.frac (475675523838915770086763095658141472380814558606687025933361395089) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_90c0f9aa27f7d9e0
  have hBridge3 : q11EdgeS005G035082P03AtanDown = N3.frac (88352423673) (1099511627776) := by simp only [q11EdgeS005G035082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (88352423673 : Int) * (88352423673 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7806150768893290810929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G035082P03AtanDown * q11EdgeS005G035082P03AtanDown) = N3.frac (7806150768893290810929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P03AtanDown ^ 2) = (q11EdgeS005G035082P03AtanDown * q11EdgeS005G035082P03AtanDown) := pow_two q11EdgeS005G035082P03AtanDown
  have hBridge10 : (q11EdgeS005G035082P03AtanDown ^ 2) = N3.frac (7806150768893290810929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (475675523838915770086763095658141472380814558606687025933361395089 : Int) * (7806150768893290810929 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (3713194856158871221379239105234789646487317949957234830784681620853664432085875568127681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G035082P03AtanP3 * (q11EdgeS005G035082P03AtanDown ^ 2)) = N3.frac (3713194856158871221379239105234789646487317949957234830784681620853664432085875568127681) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3713194856158871221379239105234789646487317949957234830784681620853664432085875568127681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (3713194856158871221379239105234789646487317949957234830784681620853664432085875568127681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082P03AtanP3 * (q11EdgeS005G035082P03AtanDown ^ 2)) = q11EdgeS005G035082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P03AtanDown ^ 2) 3 q11EdgeS005G035082P03AtanP3 q11EdgeS005G035082P03AtanP4 q11EdgeS005G035082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_80421976c1d29034 : q11EdgeS005G035082P03AtanP5 = N3.frac (28985758881455184958978194943987327201405599129572243729317748620124449760624893425871569393428772746702225649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G035082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P03AtanP5_exact : (q11EdgeS005G035082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G035082P03AtanP5 := by
  have hBridge1 : q11EdgeS005G035082P03AtanP5 = N3.frac (28985758881455184958978194943987327201405599129572243729317748620124449760624893425871569393428772746702225649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_80421976c1d29034
  have hBridge2 : q11EdgeS005G035082P03AtanP4 = N3.frac (3713194856158871221379239105234789646487317949957234830784681620853664432085875568127681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_08411a21e64f4c5e
  have hBridge3 : q11EdgeS005G035082P03AtanDown = N3.frac (88352423673) (1099511627776) := by simp only [q11EdgeS005G035082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (88352423673 : Int) * (88352423673 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7806150768893290810929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G035082P03AtanDown * q11EdgeS005G035082P03AtanDown) = N3.frac (7806150768893290810929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P03AtanDown ^ 2) = (q11EdgeS005G035082P03AtanDown * q11EdgeS005G035082P03AtanDown) := pow_two q11EdgeS005G035082P03AtanDown
  have hBridge10 : (q11EdgeS005G035082P03AtanDown ^ 2) = N3.frac (7806150768893290810929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3713194856158871221379239105234789646487317949957234830784681620853664432085875568127681 : Int) * (7806150768893290810929 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (28985758881455184958978194943987327201405599129572243729317748620124449760624893425871569393428772746702225649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G035082P03AtanP4 * (q11EdgeS005G035082P03AtanDown ^ 2)) = N3.frac (28985758881455184958978194943987327201405599129572243729317748620124449760624893425871569393428772746702225649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28985758881455184958978194943987327201405599129572243729317748620124449760624893425871569393428772746702225649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (28985758881455184958978194943987327201405599129572243729317748620124449760624893425871569393428772746702225649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082P03AtanP4 * (q11EdgeS005G035082P03AtanDown ^ 2)) = q11EdgeS005G035082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P03AtanDown ^ 2) 4 q11EdgeS005G035082P03AtanP4 q11EdgeS005G035082P03AtanP5 q11EdgeS005G035082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d318147682f7faf8 : q11EdgeS005G035082P03AtanP6 = N3.frac (226267203979426925081717251108837706576262695573253369654193613652867700591262968471854033472060323702028933267953534292484353317921) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G035082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P03AtanP6_exact : (q11EdgeS005G035082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G035082P03AtanP6 := by
  have hBridge1 : q11EdgeS005G035082P03AtanP6 = N3.frac (226267203979426925081717251108837706576262695573253369654193613652867700591262968471854033472060323702028933267953534292484353317921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d318147682f7faf8
  have hBridge2 : q11EdgeS005G035082P03AtanP5 = N3.frac (28985758881455184958978194943987327201405599129572243729317748620124449760624893425871569393428772746702225649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_80421976c1d29034
  have hBridge3 : q11EdgeS005G035082P03AtanDown = N3.frac (88352423673) (1099511627776) := by simp only [q11EdgeS005G035082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (88352423673 : Int) * (88352423673 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7806150768893290810929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G035082P03AtanDown * q11EdgeS005G035082P03AtanDown) = N3.frac (7806150768893290810929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P03AtanDown ^ 2) = (q11EdgeS005G035082P03AtanDown * q11EdgeS005G035082P03AtanDown) := pow_two q11EdgeS005G035082P03AtanDown
  have hBridge10 : (q11EdgeS005G035082P03AtanDown ^ 2) = N3.frac (7806150768893290810929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (28985758881455184958978194943987327201405599129572243729317748620124449760624893425871569393428772746702225649 : Int) * (7806150768893290810929 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (226267203979426925081717251108837706576262695573253369654193613652867700591262968471854033472060323702028933267953534292484353317921 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G035082P03AtanP5 * (q11EdgeS005G035082P03AtanDown ^ 2)) = N3.frac (226267203979426925081717251108837706576262695573253369654193613652867700591262968471854033472060323702028933267953534292484353317921) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (226267203979426925081717251108837706576262695573253369654193613652867700591262968471854033472060323702028933267953534292484353317921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (226267203979426925081717251108837706576262695573253369654193613652867700591262968471854033472060323702028933267953534292484353317921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082P03AtanP5 * (q11EdgeS005G035082P03AtanDown ^ 2)) = q11EdgeS005G035082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P03AtanDown ^ 2) 5 q11EdgeS005G035082P03AtanP5 q11EdgeS005G035082P03AtanP6 q11EdgeS005G035082P03AtanP5_exact hBridge19
def q11EdgeS005G035082P03AtanSeries : QI := ⟨((1377489549801651325172131441585743513317900777405078708329982412988954938375045306865102785336882193912728561493928589484997509459563215210739998566701712179303 : Rat) / (5005 * 2 ^ 520)), ((1377489549817291069933482340192039041357807172703076680221393053088563468848624356781955935830946613243046014605218033367033931352978457559165569086840463261593 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS005G035082P03AtanShifted : QI := ⟨((532724023411106508745286394068052530578392780610097222115337976662945016151504930605402699018180044416769718831524701884632545206478997222442534554755034945524075208283958711 : Rat) / (477313995361328125 * 2 ^ 520)), ((532724023412598031037968012843920872945888394547227229376980829806334314976539867465494556368240477601507006745114181705808863368627435108003654213232563792700811373482955337 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G035082P03AtanPositive : QI := ⟨((2040761863083012738959028501363345622268493029222986832610550539823956479932871427268794993376191450341457085032425051006438827238009464381674542673280207778797513041199934903 : Rat) / (477313995361328125 * 2 ^ 520)), ((2040761863084504261259901780135474059665696650376427906750615539687568548393588300777547425551754581599789756352060105980885239327187121344936228516263814822090203846691344969 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G035082P03AtanValue : QI := ⟨((-684794473589 : Rat) / 549755813888), ((-171198618397 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_f9f985c70069ac93 : q11EdgeS005G035082P03AtanSeries.lo = N3.frac (1377489549801651325172131441585743513317900777405078708329982412988954938375045306865102785336882193912728561493928589484997509459563215210739998566701712179303) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G035082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1c60b8cfc2b9bed8 : q11EdgeS005G035082P03AtanSeries.hi = N3.frac (1377489549817291069933482340192039041357807172703076680221393053088563468848624356781955935830946613243046014605218033367033931352978457559165569086840463261593) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G035082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P03AtanSeries_exact : atser q11EdgeS005G035082P03AtanRatio = q11EdgeS005G035082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G035082P03AtanRatio q11EdgeS005G035082P03AtanDown q11EdgeS005G035082P03AtanUp q11EdgeS005G035082P03AtanH0 q11EdgeS005G035082P03AtanP6 q11EdgeS005G035082P03AtanSeries
    q11EdgeS005G035082P03AtanDown_exact q11EdgeS005G035082P03AtanUp_exact q11EdgeS005G035082P03AtanH0_exact q11EdgeS005G035082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082P03AtanDown = N3.frac (88352423673) (1099511627776) := by simp only [q11EdgeS005G035082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G035082P03AtanUp = N3.frac (44176211837) (549755813888) := by simp only [q11EdgeS005G035082P03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G035082P03AtanH0 = N3.frac (992034646129207338185195321771014383246323103277768211494716579067241935191475936797581120193160469958528242360724690165517) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6702010e6b15aa26
  have hBridge7 : q11EdgeS005G035082P03AtanP6 = N3.frac (226267203979426925081717251108837706576262695573253369654193613652867700591262968471854033472060323702028933267953534292484353317921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d318147682f7faf8
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (88352423673 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G035082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (88352423673 : Int) * (992034646129207338185195321771014383246323103277768211494716579067241935191475936797581120193160469958528242360724690165517 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (87648665353102356242998968005370223479555931940245512023872667794806162613629690346124457972892049438651676008590773520815414479083941 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G035082P03AtanDown * q11EdgeS005G035082P03AtanH0) = N3.frac (87648665353102356242998968005370223479555931940245512023872667794806162613629690346124457972892049438651676008590773520815414479083941) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (88352423673 : Int) * (226267203979426925081717251108837706576262695573253369654193613652867700591262968471854033472060323702028933267953534292484353317921 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (19991255869295439260563512716360958086023619964233103322662195654629044234056578392580888941137396927935184121794475095487311884068379455543833 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G035082P03AtanDown * q11EdgeS005G035082P03AtanP6) = N3.frac (19991255869295439260563512716360958086023619964233103322662195654629044234056578392580888941137396927935184121794475095487311884068379455543833) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (19991255869295439260563512716360958086023619964233103322662195654629044234056578392580888941137396927935184121794475095487311884068379455543833 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (19991255869295439260563512716360958086023619964233103322662195654629044234056578392580888941137396927935184121794475095487311884068379455543833 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G035082P03AtanDown * q11EdgeS005G035082P03AtanP6) / (13 : Rat)) = N3.frac (19991255869295439260563512716360958086023619964233103322662195654629044234056578392580888941137396927935184121794475095487311884068379455543833) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((87648665353102356242998968005370223479555931940245512023872667794806162613629690346124457972892049438651676008590773520815414479083941 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (19991255869295439260563512716360958086023619964233103322662195654629044234056578392580888941137396927935184121794475095487311884068379455543833 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1377489549801651325172131441585743513317900777405078708329982412988954938375045306865102785336882193912728561493928589484997509459563215210739998566701712179303 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G035082P03AtanDown * q11EdgeS005G035082P03AtanH0) - ((q11EdgeS005G035082P03AtanDown * q11EdgeS005G035082P03AtanP6) / (13 : Rat))) = N3.frac (1377489549801651325172131441585743513317900777405078708329982412988954938375045306865102785336882193912728561493928589484997509459563215210739998566701712179303) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((87648665353102356242998968005370223479555931940245512023872667794806162613629690346124457972892049438651676008590773520815414479083941 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (19991255869295439260563512716360958086023619964233103322662195654629044234056578392580888941137396927935184121794475095487311884068379455543833 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1377489549801666718439150799073974147222692375342804946517354872478513388265699371229163008902244481197213237289563099576771291205386740440890731218882480930713 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G035082P03AtanDown * q11EdgeS005G035082P03AtanH0) + ((q11EdgeS005G035082P03AtanDown * q11EdgeS005G035082P03AtanP6) / (13 : Rat))) = N3.frac (1377489549801666718439150799073974147222692375342804946517354872478513388265699371229163008902244481197213237289563099576771291205386740440890731218882480930713) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((44176211837 : Int) * 1099511627776 - (88352423673 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G035082P03AtanUp - q11EdgeS005G035082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1377489549801666718439150799073974147222692375342804946517354872478513388265699371229163008902244481197213237289563099576771291205386740440890731218882480930713 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1377489549817291069933482340192039041357807172703076680221393053088563468848624356781955935830946613243046014605218033367033931352978457559165569086840463261593 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G035082P03AtanDown * q11EdgeS005G035082P03AtanH0) + ((q11EdgeS005G035082P03AtanDown * q11EdgeS005G035082P03AtanP6) / (13 : Rat))) + (q11EdgeS005G035082P03AtanUp - q11EdgeS005G035082P03AtanDown)) = N3.frac (1377489549817291069933482340192039041357807172703076680221393053088563468848624356781955935830946613243046014605218033367033931352978457559165569086840463261593) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G035082P03AtanSeries.lo = N3.frac (1377489549801651325172131441585743513317900777405078708329982412988954938375045306865102785336882193912728561493928589484997509459563215210739998566701712179303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f9f985c70069ac93
  have hBridge52 : q11EdgeS005G035082P03AtanSeries.hi = N3.frac (1377489549817291069933482340192039041357807172703076680221393053088563468848624356781955935830946613243046014605218033367033931352978457559165569086840463261593) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1c60b8cfc2b9bed8
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1377489549801651325172131441585743513317900777405078708329982412988954938375045306865102785336882193912728561493928589484997509459563215210739998566701712179303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1377489549801651325172131441585743513317900777405078708329982412988954938375045306865102785336882193912728561493928589484997509459563215210739998566701712179303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G035082P03AtanDown * q11EdgeS005G035082P03AtanH0) - ((q11EdgeS005G035082P03AtanDown * q11EdgeS005G035082P03AtanP6) / (13 : Rat))) = q11EdgeS005G035082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1377489549817291069933482340192039041357807172703076680221393053088563468848624356781955935830946613243046014605218033367033931352978457559165569086840463261593 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1377489549817291069933482340192039041357807172703076680221393053088563468848624356781955935830946613243046014605218033367033931352978457559165569086840463261593 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G035082P03AtanDown * q11EdgeS005G035082P03AtanH0) + ((q11EdgeS005G035082P03AtanDown * q11EdgeS005G035082P03AtanP6) / (13 : Rat))) + (q11EdgeS005G035082P03AtanUp - q11EdgeS005G035082P03AtanDown)) = q11EdgeS005G035082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c8f44bd1c67d5890 : q11EdgeS005G035082P03AtanShifted.lo = N3.frac (532724023411106508745286394068052530578392780610097222115337976662945016151504930605402699018180044416769718831524701884632545206478997222442534554755034945524075208283958711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G035082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_63587927cf09b043 : q11EdgeS005G035082P03AtanShifted.hi = N3.frac (532724023412598031037968012843920872945888394547227229376980829806334314976539867465494556368240477601507006745114181705808863368627435108003654213232563792700811373482955337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G035082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P03AtanShifted_exact : atanS q11EdgeS005G035082P03AtanReduced = q11EdgeS005G035082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G035082P03AtanReduced q11EdgeS005G035082P03AtanRatio q11EdgeS005G035082P03AtanIndex q11EdgeS005G035082P03AtanSeries q11EdgeS005G035082P03AtanShifted
    q11EdgeS005G035082P03AtanIndex_exact q11EdgeS005G035082P03AtanRatio_exact q11EdgeS005G035082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G035082P03AtanSeries.lo = N3.frac (1377489549801651325172131441585743513317900777405078708329982412988954938375045306865102785336882193912728561493928589484997509459563215210739998566701712179303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f9f985c70069ac93
  have hBridge9 : q11EdgeS005G035082P03AtanSeries.hi = N3.frac (1377489549817291069933482340192039041357807172703076680221393053088563468848624356781955935830946613243046014605218033367033931352978457559165569086840463261593) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1c60b8cfc2b9bed8
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1377489549801651325172131441585743513317900777405078708329982412988954938375045306865102785336882193912728561493928589484997509459563215210739998566701712179303 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (532724023411106508745286394068052530578392780610097222115337976662945016151504930605402699018180044416769718831524701884632545206478997222442534554755034945524075208283958711 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G035082P03AtanSeries.lo) = N3.frac (532724023411106508745286394068052530578392780610097222115337976662945016151504930605402699018180044416769718831524701884632545206478997222442534554755034945524075208283958711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1377489549817291069933482340192039041357807172703076680221393053088563468848624356781955935830946613243046014605218033367033931352978457559165569086840463261593 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (532724023412598031037968012843920872945888394547227229376980829806334314976539867465494556368240477601507006745114181705808863368627435108003654213232563792700811373482955337 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G035082P03AtanSeries.hi) = N3.frac (532724023412598031037968012843920872945888394547227229376980829806334314976539867465494556368240477601507006745114181705808863368627435108003654213232563792700811373482955337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G035082P03AtanShifted.lo = N3.frac (532724023411106508745286394068052530578392780610097222115337976662945016151504930605402699018180044416769718831524701884632545206478997222442534554755034945524075208283958711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c8f44bd1c67d5890
  have hBridge21 : q11EdgeS005G035082P03AtanShifted.hi = N3.frac (532724023412598031037968012843920872945888394547227229376980829806334314976539867465494556368240477601507006745114181705808863368627435108003654213232563792700811373482955337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_63587927cf09b043
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (532724023411106508745286394068052530578392780610097222115337976662945016151504930605402699018180044416769718831524701884632545206478997222442534554755034945524075208283958711 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (532724023411106508745286394068052530578392780610097222115337976662945016151504930605402699018180044416769718831524701884632545206478997222442534554755034945524075208283958711 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G035082P03AtanSeries.lo) = q11EdgeS005G035082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (532724023412598031037968012843920872945888394547227229376980829806334314976539867465494556368240477601507006745114181705808863368627435108003654213232563792700811373482955337 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (532724023412598031037968012843920872945888394547227229376980829806334314976539867465494556368240477601507006745114181705808863368627435108003654213232563792700811373482955337 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G035082P03AtanSeries.hi) = q11EdgeS005G035082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G035082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_52c665ec969f5e6e : q11EdgeS005G035082P03AtanPositive.lo = N3.frac (2040761863083012738959028501363345622268493029222986832610550539823956479932871427268794993376191450341457085032425051006438827238009464381674542673280207778797513041199934903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G035082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ab31f24b488c0158 : q11EdgeS005G035082P03AtanPositive.hi = N3.frac (2040761863084504261259901780135474059665696650376427906750615539687568548393588300777547425551754581599789756352060105980885239327187121344936228516263814822090203846691344969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G035082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P03AtanPositive_exact : atanP q11EdgeS005G035082P03AtanMagnitude = q11EdgeS005G035082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G035082P03AtanMagnitude q11EdgeS005G035082P03AtanReduced q11EdgeS005G035082P03AtanShifted q11EdgeS005G035082P03AtanPositive
    q11EdgeS005G035082P03AtanReduced_exact q11EdgeS005G035082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082P03AtanMagnitude = N3.frac (47852704908912538089) (16132517503437500000) := by simp only [q11EdgeS005G035082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (16132517503437500000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 16132517503437500000 < (47852704908912538089 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G035082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G035082P03AtanShifted.lo = N3.frac (532724023411106508745286394068052530578392780610097222115337976662945016151504930605402699018180044416769718831524701884632545206478997222442534554755034945524075208283958711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c8f44bd1c67d5890
  have hBridge24 : q11EdgeS005G035082P03AtanShifted.hi = N3.frac (532724023412598031037968012843920872945888394547227229376980829806334314976539867465494556368240477601507006745114181705808863368627435108003654213232563792700811373482955337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_63587927cf09b043
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (532724023412598031037968012843920872945888394547227229376980829806334314976539867465494556368240477601507006745114181705808863368627435108003654213232563792700811373482955337 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2040761863083012738959028501363345622268493029222986832610550539823956479932871427268794993376191450341457085032425051006438827238009464381674542673280207778797513041199934903 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G035082P03AtanShifted.hi) = N3.frac (2040761863083012738959028501363345622268493029222986832610550539823956479932871427268794993376191450341457085032425051006438827238009464381674542673280207778797513041199934903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (532724023411106508745286394068052530578392780610097222115337976662945016151504930605402699018180044416769718831524701884632545206478997222442534554755034945524075208283958711 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2040761863084504261259901780135474059665696650376427906750615539687568548393588300777547425551754581599789756352060105980885239327187121344936228516263814822090203846691344969 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G035082P03AtanShifted.lo) = N3.frac (2040761863084504261259901780135474059665696650376427906750615539687568548393588300777547425551754581599789756352060105980885239327187121344936228516263814822090203846691344969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G035082P03AtanPositive.lo = N3.frac (2040761863083012738959028501363345622268493029222986832610550539823956479932871427268794993376191450341457085032425051006438827238009464381674542673280207778797513041199934903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_52c665ec969f5e6e
  have hBridge46 : q11EdgeS005G035082P03AtanPositive.hi = N3.frac (2040761863084504261259901780135474059665696650376427906750615539687568548393588300777547425551754581599789756352060105980885239327187121344936228516263814822090203846691344969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ab31f24b488c0158
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2040761863083012738959028501363345622268493029222986832610550539823956479932871427268794993376191450341457085032425051006438827238009464381674542673280207778797513041199934903 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2040761863083012738959028501363345622268493029222986832610550539823956479932871427268794993376191450341457085032425051006438827238009464381674542673280207778797513041199934903 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G035082P03AtanShifted.hi) = q11EdgeS005G035082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2040761863084504261259901780135474059665696650376427906750615539687568548393588300777547425551754581599789756352060105980885239327187121344936228516263814822090203846691344969 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2040761863084504261259901780135474059665696650376427906750615539687568548393588300777547425551754581599789756352060105980885239327187121344936228516263814822090203846691344969 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G035082P03AtanShifted.lo) = q11EdgeS005G035082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G035082P03AtanValue_exact : atanI q11EdgeS005G035082P03AtanArgument = q11EdgeS005G035082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G035082P03AtanArgument q11EdgeS005G035082P03AtanMagnitude q11EdgeS005G035082P03AtanPositive q11EdgeS005G035082P03AtanValue
    q11EdgeS005G035082P03AtanMagnitude_exact q11EdgeS005G035082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082P03AtanArgument = N3.frac (-47852704908912538089) (16132517503437500000) := by simp only [q11EdgeS005G035082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (16132517503437500000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-47852704908912538089 : Int) * 1 < (0 : Int) * 16132517503437500000 := by decide +kernel
  have hBridge8 : q11EdgeS005G035082P03AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G035082P03AtanPositive.lo = N3.frac (2040761863083012738959028501363345622268493029222986832610550539823956479932871427268794993376191450341457085032425051006438827238009464381674542673280207778797513041199934903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_52c665ec969f5e6e
  have hBridge10 : q11EdgeS005G035082P03AtanPositive.hi = N3.frac (2040761863084504261259901780135474059665696650376427906750615539687568548393588300777547425551754581599789756352060105980885239327187121344936228516263814822090203846691344969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ab31f24b488c0158
  have hBridge11 : (-q11EdgeS005G035082P03AtanPositive.hi) = N3.frac (-2040761863084504261259901780135474059665696650376427906750615539687568548393588300777547425551754581599789756352060105980885239327187121344936228516263814822090203846691344969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (2040761863084504261259901780135474059665696650376427906750615539687568548393588300777547425551754581599789756352060105980885239327187121344936228516263814822090203846691344969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : (-1369588947178 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (-2040761863084504261259901780135474059665696650376427906750615539687568548393588300777547425551754581599789756352060105980885239327187121344936228516263814822090203846691344969 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 374869298521064354144973849173900033292746499688416410386846711490561333270927707994335942882131892599899916251920920350783670723877930466507945175618589820742541284061741056 rfl
  have hInt14 : (-2040761863084504261259901780135474059665696650376427906750615539687568548393588300777547425551754581599789756352060105980885239327187121344936228516263814822090203846691344969 : Int) * 1099511627776 < ((-1369588947178 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1263462700730954651796627594088313342391682844356137516749540618241553631829611906724740738326983138054118869153922895189329566177337708756682982882864098179257458715938258943 rfl
  have hBridge15 : (rdn (-q11EdgeS005G035082P03AtanPositive.hi)) = N3.frac (-1369588947178) 1099511627776 := root129_rdn_cert (-1369588947178 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G035082P03AtanPositive.lo) = N3.frac (-2040761863083012738959028501363345622268493029222986832610550539823956479932871427268794993376191450341457085032425051006438827238009464381674542673280207778797513041199934903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (2040761863083012738959028501363345622268493029222986832610550539823956479932871427268794993376191450341457085032425051006438827238009464381674542673280207778797513041199934903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((-1369588947176 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (-2040761863083012738959028501363345622268493029222986832610550539823956479932871427268794993376191450341457085032425051006438827238009464381674542673280207778797513041199934903 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 376483412166428917248537188650352822549939247084629901735782765999606671648267377627714720973919468320210416070897745465280914748259522716157545771820872169671422537233334271 rfl
  have hInt19 : (-2040761863083012738959028501363345622268493029222986832610550539823956479932871427268794993376191450341457085032425051006438827238009464381674542673280207778797513041199934903 : Int) * 1099511627776 ≤ (-1369588947176 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1261848587085590088693064254611860553134490096959924025400604563732508293452272237091361960235195562333808369334946070074832322152956116507033382286661815830328577462766665728 rfl
  have hBridge20 : (rup (-q11EdgeS005G035082P03AtanPositive.lo)) = N3.frac (-1369588947176) 1099511627776 := root129_rup_cert (-1369588947176 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G035082P03AtanValue.lo = N3.frac (-684794473589) (549755813888) := by simp only [q11EdgeS005G035082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G035082P03AtanValue.hi = N3.frac (-171198618397) (137438953472) := by simp only [q11EdgeS005G035082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1369588947178 : Int) * 549755813888 = (-684794473589 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G035082P03AtanPositive.hi)) = q11EdgeS005G035082P03AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1369588947176 : Int) * 137438953472 = (-171198618397 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G035082P03AtanPositive.lo)) = q11EdgeS005G035082P03AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G035082P03 : EV := ⟨⟨((168089726631 : Rat) / 274877906944), ((672358906527 : Rat) / 1099511627776)⟩, ⟨((-531508367257 : Rat) / 2199023255552), ((-531508367255 : Rat) / 2199023255552)⟩, ⟨((-684794473589 : Rat) / 549755813888), ((-171198618397 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS005G035082P03AtU_exact : edge q11EdgeS005G035082P03U q11EdgeS005G035082Y = q11EdgeS005G035082P03 := by
  refine q11Edge082_exact q11EdgeS005G035082P03U q11EdgeS005G035082Y q11EdgeS005G035082P03LogArgument q11EdgeS005G035082P03AtanArgument q11EdgeS005G035082P03LogValue q11EdgeS005G035082P03AtanValue q11EdgeS005G035082P03
    q11EdgeS005G035082P03LogArgument_exact q11EdgeS005G035082P03AtanArgument_exact q11EdgeS005G035082P03LogValue_exact q11EdgeS005G035082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082P03U = N3.frac (-47852704908912538089) (64306048321610601250) := by simp only [q11EdgeS005G035082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (64306048321610601250 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-47852704908912538089 : Int) * 1 < (0 : Int) * 64306048321610601250 := by decide +kernel
  have hBridge19 : q11EdgeS005G035082P03U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (51444838657288481 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 51444838657288481 ≤ (12906014002750000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G035082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G035082P03LogValue.lo = N3.frac (-531508367257) (1099511627776) := by simp only [q11EdgeS005G035082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G035082P03LogValue.hi = N3.frac (-531508367255) (1099511627776) := by simp only [q11EdgeS005G035082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-531508367257 : Int) * (2199023255552 : Int) = (-531508367257 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P03LogValue.lo) = N3.frac (-531508367257) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-531508367255 : Int) * (2199023255552 : Int) = (-531508367255 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P03LogValue.hi) = N3.frac (-531508367255) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G035082P03AtanValue.lo = N3.frac (-684794473589) (549755813888) := by simp only [q11EdgeS005G035082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G035082P03AtanValue.hi = N3.frac (-171198618397) (137438953472) := by simp only [q11EdgeS005G035082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-531508367255 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2730531622807 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P03LogValue.hi) - (1 : Rat)) = N3.frac (-2730531622807) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (64306048321610601250 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (141410495731872369876811120640000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-47852704908912538089 : Int) * (-2730531622807 : Int) * (141410495731872369876811120640000 : Int) = (130663323990637447745786368595823 : Int) * 64306048321610601250 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G035082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P03LogValue.hi) - (1 : Rat))) = N3.frac (130663323990637447745786368595823) (141410495731872369876811120640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1767631196648404623460139008 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (12906014002750000 : Int) * (-684794473589 : Int) * (1767631196648404623460139008 : Int) = (-552372941571590565523109375 : Int) * 51444838657288481 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G035082Y * q11EdgeS005G035082P03AtanValue.lo) = N3.frac (-552372941571590565523109375) (1767631196648404623460139008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (141410495731872369876811120640000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1767631196648404623460139008 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (141410495731872369876811120640000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((130663323990637447745786368595823 : Int) * 1767631196648404623460139008 + (-552372941571590565523109375 : Int) * 141410495731872369876811120640000) * (141410495731872369876811120640000 : Int) = (86473488664910202503937618595823 : Int) * 141410495731872369876811120640000 * 1767631196648404623460139008 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G035082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G035082Y * q11EdgeS005G035082P03AtanValue.lo)) = N3.frac (86473488664910202503937618595823) (141410495731872369876811120640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-531508367257 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2730531622809 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P03LogValue.lo) - (1 : Rat)) = N3.frac (-2730531622809) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (64306048321610601250 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (141410495731872369876811120640000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-47852704908912538089 : Int) * (-2730531622809 : Int) * (141410495731872369876811120640000 : Int) = (130663323990733153155604193672001 : Int) * 64306048321610601250 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G035082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P03LogValue.lo) - (1 : Rat))) = N3.frac (130663323990733153155604193672001) (141410495731872369876811120640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (441907799162101155865034752 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (12906014002750000 : Int) * (-171198618397 : Int) * (441907799162101155865034752 : Int) = (-138093235392695984911984375 : Int) * 51444838657288481 * 137438953472 := by decide +kernel
  have hBridge72 : (q11EdgeS005G035082Y * q11EdgeS005G035082P03AtanValue.hi) = N3.frac (-138093235392695984911984375) (441907799162101155865034752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (141410495731872369876811120640000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (441907799162101155865034752 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (141410495731872369876811120640000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((130663323990733153155604193672001 : Int) * 441907799162101155865034752 + (-138093235392695984911984375 : Int) * 141410495731872369876811120640000) * (141410495731872369876811120640000 : Int) = (86473488665070437983769193672001 : Int) * 141410495731872369876811120640000 * 441907799162101155865034752 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G035082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G035082Y * q11EdgeS005G035082P03AtanValue.hi)) = N3.frac (86473488665070437983769193672001) (141410495731872369876811120640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (141410495731872369876811120640000 : Nat) := by decide +kernel
  have hInt79 : (672358906524 : Int) * 141410495731872369876811120640000 ≤ (86473488664910202503937618595823 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (86473488664910202503937618595823 : Int) * 1099511627776 < ((672358906524 : Int)+1) * 141410495731872369876811120640000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G035082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G035082Y * q11EdgeS005G035082P03AtanValue.lo))) = N3.frac (672358906524) 1099511627776 := root129_rdn_cert (672358906524 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (141410495731872369876811120640000 : Nat) := by decide +kernel
  have hInt83 : ((672358906527 : Int)-1) * 141410495731872369876811120640000 < (86473488665070437983769193672001 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (86473488665070437983769193672001 : Int) * 1099511627776 ≤ (672358906527 : Int) * 141410495731872369876811120640000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G035082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G035082Y * q11EdgeS005G035082P03AtanValue.hi))) = N3.frac (672358906527) 1099511627776 := root129_rup_cert (672358906527 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G035082P03.g.lo = N3.frac (168089726631) (274877906944) := by simp only [q11EdgeS005G035082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (672358906524 : Int) * 274877906944 = (168089726631 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G035082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G035082Y * q11EdgeS005G035082P03AtanValue.lo))) = q11EdgeS005G035082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G035082P03.g.hi = N3.frac (672358906527) (1099511627776) := by simp only [q11EdgeS005G035082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (672358906527 : Int) * 1099511627776 = (672358906527 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G035082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G035082Y * q11EdgeS005G035082P03AtanValue.hi))) = q11EdgeS005G035082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G035082P03.l.lo = N3.frac (-531508367257) (2199023255552) := by simp only [q11EdgeS005G035082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-531508367257 : Int) * 2199023255552 = (-531508367257 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P03LogValue.lo) = q11EdgeS005G035082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G035082P03.l.hi = N3.frac (-531508367255) (2199023255552) := by simp only [q11EdgeS005G035082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-531508367255 : Int) * 2199023255552 = (-531508367255 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P03LogValue.hi) = q11EdgeS005G035082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G035082P03.a.lo = N3.frac (-684794473589) (549755813888) := by simp only [q11EdgeS005G035082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-684794473589 : Int) * 549755813888 = (-684794473589 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G035082P03AtanValue.lo = q11EdgeS005G035082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G035082P03.a.hi = N3.frac (-171198618397) (137438953472) := by simp only [q11EdgeS005G035082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-171198618397 : Int) * 137438953472 = (-171198618397 : Int) * 137438953472 := by decide +kernel
  have hBridge115 : q11EdgeS005G035082P03AtanValue.hi = q11EdgeS005G035082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G035082P03_exact : edge (q11EdgeS005G035082X - pinnedEdge 3) q11EdgeS005G035082Y = q11EdgeS005G035082P03 := by
  rw [q11EdgeS005G035082P03U_exact]
  exact q11EdgeS005G035082P03AtU_exact

end Li2Lean.P0.Q11Data
end
