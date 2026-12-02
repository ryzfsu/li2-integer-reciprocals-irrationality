/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G004.Coordinates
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

def q11EdgeS005G004082F01U : Rat := ((1519392203173231852909 : Rat) / 533749224457869205000)
def q11EdgeS005G004082F01LogArgument : Rat := ((2671131747682204930378770461916285411762281 : Rat) / 284888234609376841934138048887332025000000)
def q11EdgeS005G004082F01AtanArgument : Rat := ((1519392203173231852909 : Rat) / 602145398237500000000)
theorem q11EdgeS005G004082F01U_exact : q11EdgeS005G004082X + frequencyEdge 1 = q11EdgeS005G004082F01U := by
  have hBridge1 : q11EdgeS005G004082X = N3.frac (718768366486428045409) (533749224457869205000) := by simp only [q11EdgeS005G004082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((718768366486428045409 : Int) * 2 + (3 : Int) * 533749224457869205000) * (533749224457869205000 : Int) = (1519392203173231852909 : Int) * 533749224457869205000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G004082X + frequencyEdge 1) = N3.frac (1519392203173231852909) (533749224457869205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G004082F01U = N3.frac (1519392203173231852909) (533749224457869205000) := by simp only [q11EdgeS005G004082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1519392203173231852909 : Int) * 533749224457869205000 = (1519392203173231852909 : Int) * 533749224457869205000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G004082X + frequencyEdge 1) = q11EdgeS005G004082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G004082F01LogArgument_exact : q11EdgeS005G004082F01U ^ 2 + q11EdgeS005G004082Y ^ 2 = q11EdgeS005G004082F01LogArgument := by
  have hBridge1 : q11EdgeS005G004082F01U = N3.frac (1519392203173231852909) (533749224457869205000) := by simp only [q11EdgeS005G004082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (284888234609376841934138048887332025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1519392203173231852909 : Int) * (1519392203173231852909 : Int) * (284888234609376841934138048887332025000000 : Int) = (2308552667063607462272364211916285411762281 : Int) * 533749224457869205000 * 533749224457869205000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082F01U * q11EdgeS005G004082F01U) = N3.frac (2308552667063607462272364211916285411762281) (284888234609376841934138048887332025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082F01U ^ 2) = (q11EdgeS005G004082F01U * q11EdgeS005G004082F01U) := pow_two q11EdgeS005G004082F01U
  have hBridge8 : (q11EdgeS005G004082F01U ^ 2) = N3.frac (2308552667063607462272364211916285411762281) (284888234609376841934138048887332025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082Y = N3.frac (120429079647500000) (106749844891573841) := by simp only [q11EdgeS005G004082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (11395529384375073677365521955493281 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (120429079647500000 : Int) * (120429079647500000 : Int) * (11395529384375073677365521955493281 : Int) = (14503163224743898724256250000000000 : Int) * 106749844891573841 * 106749844891573841 := by decide +kernel
  have hBridge14 : (q11EdgeS005G004082Y * q11EdgeS005G004082Y) = N3.frac (14503163224743898724256250000000000) (11395529384375073677365521955493281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G004082Y ^ 2) = (q11EdgeS005G004082Y * q11EdgeS005G004082Y) := pow_two q11EdgeS005G004082Y
  have hBridge16 : (q11EdgeS005G004082Y ^ 2) = N3.frac (14503163224743898724256250000000000) (11395529384375073677365521955493281) := hBridge15.trans hBridge14
  have hInt17 : (284888234609376841934138048887332025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (11395529384375073677365521955493281 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (284888234609376841934138048887332025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((2308552667063607462272364211916285411762281 : Int) * 11395529384375073677365521955493281 + (14503163224743898724256250000000000 : Int) * 284888234609376841934138048887332025000000) * (284888234609376841934138048887332025000000 : Int) = (2671131747682204930378770461916285411762281 : Int) * 284888234609376841934138048887332025000000 * 11395529384375073677365521955493281 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G004082F01U ^ 2) + (q11EdgeS005G004082Y ^ 2)) = N3.frac (2671131747682204930378770461916285411762281) (284888234609376841934138048887332025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G004082F01LogArgument = N3.frac (2671131747682204930378770461916285411762281) (284888234609376841934138048887332025000000) := by simp only [q11EdgeS005G004082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (284888234609376841934138048887332025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (284888234609376841934138048887332025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2671131747682204930378770461916285411762281 : Int) * 284888234609376841934138048887332025000000 = (2671131747682204930378770461916285411762281 : Int) * 284888234609376841934138048887332025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G004082F01U ^ 2) + (q11EdgeS005G004082Y ^ 2)) = q11EdgeS005G004082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G004082F01AtanArgument_exact : q11EdgeS005G004082F01U / q11EdgeS005G004082Y = q11EdgeS005G004082F01AtanArgument := by
  have hBridge1 : q11EdgeS005G004082F01U = N3.frac (1519392203173231852909) (533749224457869205000) := by simp only [q11EdgeS005G004082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082Y = N3.frac (120429079647500000) (106749844891573841) := by simp only [q11EdgeS005G004082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (120429079647500000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1519392203173231852909 : Int) * 106749844891573841 * (602145398237500000000 : Int) = (1519392203173231852909 : Int) * 533749224457869205000 * (120429079647500000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082F01U / q11EdgeS005G004082Y) = N3.frac (1519392203173231852909) (602145398237500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G004082F01AtanArgument = N3.frac (1519392203173231852909) (602145398237500000000) := by simp only [q11EdgeS005G004082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1519392203173231852909 : Int) * 602145398237500000000 = (1519392203173231852909 : Int) * 602145398237500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G004082F01U / q11EdgeS005G004082Y) = q11EdgeS005G004082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G004082F01LogK : Int := 3
def q11EdgeS005G004082F01LogDown : Rat := ((644318556171 : Rat) / 549755813888)
def q11EdgeS005G004082F01LogUp : Rat := ((1288637112343 : Rat) / 1099511627776)
def q11EdgeS005G004082F01LogY : Rat := ((94562742283 : Rat) / 1194074370059)
theorem q11EdgeS005G004082F01LogK_exact : logRed q11EdgeS005G004082F01LogArgument = q11EdgeS005G004082F01LogK := by
  have hBridge1 : q11EdgeS005G004082F01LogArgument = N3.frac (2671131747682204930378770461916285411762281) (284888234609376841934138048887332025000000) := by simp only [q11EdgeS005G004082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (284888234609376841934138048887332025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-70950821880220620564814862998552670555879 : Int) * 2671131747682204930378770461916285411762281 + (665239802227215890024152805005380660630131 : Int) * 284888234609376841934138048887332025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G004082F01LogArgument.num = (2671131747682204930378770461916285411762281 : Int) ∧ q11EdgeS005G004082F01LogArgument.den = (284888234609376841934138048887332025000000 : Nat) := N3.canonical hInt2 (-70950821880220620564814862998552670555879) (665239802227215890024152805005380660630131) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 2671131747682204930378770461916285411762281 := by decide +kernel
  have hInt6 : (2671131747682204930378770461916285411762281 : Nat) < 2 ^ (140 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 2671131747682204930378770461916285411762281 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 137 ≤ 284888234609376841934138048887332025000000 := by decide +kernel
  have hInt9 : (284888234609376841934138048887332025000000 : Nat) < 2 ^ (137 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 284888234609376841934138048887332025000000 = 137 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (284888234609376841934138048887332025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2279105876875014735473104391098656200000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2671131747682204930378770461916285411762281 : Int) * 1 * (2279105876875014735473104391098656200000000 : Int) = (2671131747682204930378770461916285411762281 : Int) * 284888234609376841934138048887332025000000 * (8 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G004082F01LogArgument / pow2z (3 : Int)) = N3.frac (2671131747682204930378770461916285411762281) (2279105876875014735473104391098656200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (2279105876875014735473104391098656200000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (2671131747682204930378770461916285411762281 : Int) * 3 ≤ (4 : Int) * 2279105876875014735473104391098656200000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G004082F01LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (2279105876875014735473104391098656200000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 2279105876875014735473104391098656200000000 ≤ (2671131747682204930378770461916285411762281 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G004082F01LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 137 = 3 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G004082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G004082F01LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2671131747682204930378770461916285411762281 : Int) - (Nat.log2 284888234609376841934138048887332025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G004082F01LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS005G004082F01LogDown_exact : rdn (q11EdgeS005G004082F01LogArgument / pow2z q11EdgeS005G004082F01LogK) = q11EdgeS005G004082F01LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G004082F01LogK = pow2z (3 : Int) := by simp only [q11EdgeS005G004082F01LogK]
  have hBridge8 : pow2z q11EdgeS005G004082F01LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082F01LogArgument = N3.frac (2671131747682204930378770461916285411762281) (284888234609376841934138048887332025000000) := by simp only [q11EdgeS005G004082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (284888234609376841934138048887332025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2279105876875014735473104391098656200000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2671131747682204930378770461916285411762281 : Int) * 1 * (2279105876875014735473104391098656200000000 : Int) = (2671131747682204930378770461916285411762281 : Int) * 284888234609376841934138048887332025000000 * (8 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082F01LogArgument / pow2z q11EdgeS005G004082F01LogK) = N3.frac (2671131747682204930378770461916285411762281) (2279105876875014735473104391098656200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2279105876875014735473104391098656200000000 : Nat) := by decide +kernel
  have hInt17 : (1288637112342 : Int) * 2279105876875014735473104391098656200000000 ≤ (2671131747682204930378770461916285411762281 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (2671131747682204930378770461916285411762281 : Int) * 1099511627776 < ((1288637112342 : Int)+1) * 2279105876875014735473104391098656200000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G004082F01LogArgument / pow2z q11EdgeS005G004082F01LogK)) = N3.frac (1288637112342) 1099511627776 := root129_rdn_cert (1288637112342 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G004082F01LogDown = N3.frac (644318556171) (549755813888) := by simp only [q11EdgeS005G004082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1288637112342 : Int) * 549755813888 = (644318556171 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G004082F01LogArgument / pow2z q11EdgeS005G004082F01LogK)) = q11EdgeS005G004082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G004082F01LogUp_exact : rup (q11EdgeS005G004082F01LogArgument / pow2z q11EdgeS005G004082F01LogK) = q11EdgeS005G004082F01LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G004082F01LogK = pow2z (3 : Int) := by simp only [q11EdgeS005G004082F01LogK]
  have hBridge8 : pow2z q11EdgeS005G004082F01LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082F01LogArgument = N3.frac (2671131747682204930378770461916285411762281) (284888234609376841934138048887332025000000) := by simp only [q11EdgeS005G004082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (284888234609376841934138048887332025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2279105876875014735473104391098656200000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2671131747682204930378770461916285411762281 : Int) * 1 * (2279105876875014735473104391098656200000000 : Int) = (2671131747682204930378770461916285411762281 : Int) * 284888234609376841934138048887332025000000 * (8 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082F01LogArgument / pow2z q11EdgeS005G004082F01LogK) = N3.frac (2671131747682204930378770461916285411762281) (2279105876875014735473104391098656200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2279105876875014735473104391098656200000000 : Nat) := by decide +kernel
  have hInt17 : ((1288637112343 : Int)-1) * 2279105876875014735473104391098656200000000 < (2671131747682204930378770461916285411762281 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (2671131747682204930378770461916285411762281 : Int) * 1099511627776 ≤ (1288637112343 : Int) * 2279105876875014735473104391098656200000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G004082F01LogArgument / pow2z q11EdgeS005G004082F01LogK)) = N3.frac (1288637112343) 1099511627776 := root129_rup_cert (1288637112343 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G004082F01LogUp = N3.frac (1288637112343) (1099511627776) := by simp only [q11EdgeS005G004082F01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1288637112343 : Int) * 1099511627776 = (1288637112343 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G004082F01LogArgument / pow2z q11EdgeS005G004082F01LogK)) = q11EdgeS005G004082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G004082F01LogY_exact : logCoordinate q11EdgeS005G004082F01LogDown = q11EdgeS005G004082F01LogY := by
  have hBridge1 : q11EdgeS005G004082F01LogDown = N3.frac (644318556171) (549755813888) := by simp only [q11EdgeS005G004082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((644318556171 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (94562742283 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G004082F01LogDown - (1 : Rat)) = N3.frac (94562742283) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((644318556171 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1194074370059 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G004082F01LogDown + (1 : Rat)) = N3.frac (1194074370059) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1194074370059 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1194074370059 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (94562742283 : Int) * 549755813888 * (1194074370059 : Int) = (94562742283 : Int) * 549755813888 * (1194074370059 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G004082F01LogDown - (1 : Rat)) / (q11EdgeS005G004082F01LogDown + (1 : Rat))) = N3.frac (94562742283) (1194074370059) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G004082F01LogDown = ((q11EdgeS005G004082F01LogDown - (1 : Rat)) / (q11EdgeS005G004082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G004082F01LogDown = N3.frac (94562742283) (1194074370059) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G004082F01LogY = N3.frac (94562742283) (1194074370059) := by simp only [q11EdgeS005G004082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1194074370059 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1194074370059 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (94562742283 : Int) * 1194074370059 = (94562742283 : Int) * 1194074370059 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G004082F01LogDown = q11EdgeS005G004082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G004082F01LogH0 : Rat := ((20461025054409321230311952389786498122918958529854753450986758921414028711617165079076081127840255669240771257406528495111308 : Rat) / 20418178924078706235291404725894748652326818609219603512255432564153644180714938715819026171600629299806214006498354571954465)
def q11EdgeS005G004082F01LogH1 : Rat := ((4791499954123201496536029618805727283889371990546862046977574821986262358162847041787555305833705987 : Rat) / 14320370423201817708395645775971556864359711916398914619725333761052777617243332175741339360210572265)
def q11EdgeS005G004082F01LogH2 : Rat := ((2017772303572867592929463079883808697452254383836185158099746209218419502688 : Rat) / 10043648349847466047365644880494876051903464320508253734909562919897786766065)
def q11EdgeS005G004082F01LogH3 : Rat := ((202248269150047979029043939132060898605327058085055 : Rat) / 1408830486842108316526907584176835951974515026891173)
def q11EdgeS005G004082F01LogH4 : Rat := ((15764428623602504116767092 : Rat) / 141155546521947969890684619)
def q11EdgeS005G004082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G004082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G004082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G004082F01LogP1 : Rat := ((8942112228081076052089 : Rat) / 1425813601231797675663481)
def q11EdgeS005G004082F01LogP2 : Rat := ((79961371099597106297572597014806338241263921 : Rat) / 2032944425457587758336085980053154331853557037361)
def q11EdgeS005G004082F01LogP3 : Rat := ((715023554283836042385318520680911720048941566732822054308192380969 : Rat) / 2898599812365791067060792173302994531573871376770058797953697812380313641)
def q11EdgeS005G004082F01LogP4 : Rat := ((6393820868127483344292861241518819274229735164701744672871114720860388381270875576294241 : Rat) / 4132863036999081589724573095518486829541042400115126874379605703045534665871091537010487549844321)
def q11EdgeS005G004082F01LogP5 : Rat := ((57174263769042730029619567560407063063100029098432292195780688458643362387283394214343967272321217776906719449 : Rat) / 5892692330181444800949900353793578254639774490395267968904886742901484612038943352328723281847223463147536509811934941401)
def q11EdgeS005G004082F01LogP6 : Rat := ((511258683180689827639853071115536327846495123487194621526961376502598066377855361476615134604382240148262178300688724339341233378961 : Rat) / 8401880872246999180561186276955735693393301529969791719468817758249594793357203821604752668629841684639049581060251607081295672735545449530676881)
theorem q11EdgeS005G004082F01LogH6_exact : hsum (q11EdgeS005G004082F01LogY ^ 2) 6 0 = q11EdgeS005G004082F01LogH6 := by
  have hBridge1 : q11EdgeS005G004082F01LogY = N3.frac (94562742283) (1194074370059) := by simp only [q11EdgeS005G004082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1194074370059 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1194074370059 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1425813601231797675663481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (94562742283 : Int) * (94562742283 : Int) * (1425813601231797675663481 : Int) = (8942112228081076052089 : Int) * 1194074370059 * 1194074370059 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082F01LogY * q11EdgeS005G004082F01LogY) = N3.frac (8942112228081076052089) (1425813601231797675663481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082F01LogY ^ 2) = (q11EdgeS005G004082F01LogY * q11EdgeS005G004082F01LogY) := pow_two q11EdgeS005G004082F01LogY
  have hBridge8 : (q11EdgeS005G004082F01LogY ^ 2) = N3.frac (8942112228081076052089) (1425813601231797675663481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082F01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G004082F01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G004082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G004082F01LogH5_exact : hsum (q11EdgeS005G004082F01LogY ^ 2) 5 1 = q11EdgeS005G004082F01LogH5 := by
  have hBridge1 : q11EdgeS005G004082F01LogY = N3.frac (94562742283) (1194074370059) := by simp only [q11EdgeS005G004082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1194074370059 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1194074370059 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1425813601231797675663481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (94562742283 : Int) * (94562742283 : Int) * (1425813601231797675663481 : Int) = (8942112228081076052089 : Int) * 1194074370059 * 1194074370059 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082F01LogY * q11EdgeS005G004082F01LogY) = N3.frac (8942112228081076052089) (1425813601231797675663481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082F01LogY ^ 2) = (q11EdgeS005G004082F01LogY * q11EdgeS005G004082F01LogY) := pow_two q11EdgeS005G004082F01LogY
  have hBridge8 : (q11EdgeS005G004082F01LogY ^ 2) = N3.frac (8942112228081076052089) (1425813601231797675663481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082F01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G004082F01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G004082F01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G004082F01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1425813601231797675663481 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8942112228081076052089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1425813601231797675663481 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G004082F01LogY ^ 2) * q11EdgeS005G004082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G004082F01LogY ^ 2) * q11EdgeS005G004082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G004082F01LogY ^ 2) * q11EdgeS005G004082F01LogH6)) = q11EdgeS005G004082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G004082F01LogY ^ 2) 5 0 q11EdgeS005G004082F01LogH6 q11EdgeS005G004082F01LogH5 q11EdgeS005G004082F01LogH6_exact hBridge32
theorem q11EdgeS005G004082F01LogH4_exact : hsum (q11EdgeS005G004082F01LogY ^ 2) 4 2 = q11EdgeS005G004082F01LogH4 := by
  have hBridge1 : q11EdgeS005G004082F01LogY = N3.frac (94562742283) (1194074370059) := by simp only [q11EdgeS005G004082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1194074370059 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1194074370059 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1425813601231797675663481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (94562742283 : Int) * (94562742283 : Int) * (1425813601231797675663481 : Int) = (8942112228081076052089 : Int) * 1194074370059 * 1194074370059 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082F01LogY * q11EdgeS005G004082F01LogY) = N3.frac (8942112228081076052089) (1425813601231797675663481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082F01LogY ^ 2) = (q11EdgeS005G004082F01LogY * q11EdgeS005G004082F01LogY) := pow_two q11EdgeS005G004082F01LogY
  have hBridge8 : (q11EdgeS005G004082F01LogY ^ 2) = N3.frac (8942112228081076052089) (1425813601231797675663481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082F01LogH4 = N3.frac (15764428623602504116767092) (141155546521947969890684619) := by simp only [q11EdgeS005G004082F01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G004082F01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G004082F01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1425813601231797675663481 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (15683949613549774432298291 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8942112228081076052089 : Int) * (1 : Int) * (15683949613549774432298291 : Int) = (8942112228081076052089 : Int) * 1425813601231797675663481 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G004082F01LogY ^ 2) * q11EdgeS005G004082F01LogH5) = N3.frac (8942112228081076052089) (15683949613549774432298291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (15683949613549774432298291 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (141155546521947969890684619 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 15683949613549774432298291 + (8942112228081076052089 : Int) * 9) * (141155546521947969890684619 : Int) = (15764428623602504116767092 : Int) * 9 * 15683949613549774432298291 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G004082F01LogY ^ 2) * q11EdgeS005G004082F01LogH5)) = N3.frac (15764428623602504116767092) (141155546521947969890684619) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (141155546521947969890684619 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (141155546521947969890684619 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (15764428623602504116767092 : Int) * 141155546521947969890684619 = (15764428623602504116767092 : Int) * 141155546521947969890684619 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G004082F01LogY ^ 2) * q11EdgeS005G004082F01LogH5)) = q11EdgeS005G004082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G004082F01LogY ^ 2) 4 1 q11EdgeS005G004082F01LogH5 q11EdgeS005G004082F01LogH4 q11EdgeS005G004082F01LogH5_exact hBridge32
theorem q11EdgeS005G004082F01LogH3_exact : hsum (q11EdgeS005G004082F01LogY ^ 2) 3 3 = q11EdgeS005G004082F01LogH3 := by
  have hBridge1 : q11EdgeS005G004082F01LogY = N3.frac (94562742283) (1194074370059) := by simp only [q11EdgeS005G004082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1194074370059 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1194074370059 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1425813601231797675663481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (94562742283 : Int) * (94562742283 : Int) * (1425813601231797675663481 : Int) = (8942112228081076052089 : Int) * 1194074370059 * 1194074370059 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082F01LogY * q11EdgeS005G004082F01LogY) = N3.frac (8942112228081076052089) (1425813601231797675663481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082F01LogY ^ 2) = (q11EdgeS005G004082F01LogY * q11EdgeS005G004082F01LogY) := pow_two q11EdgeS005G004082F01LogY
  have hBridge8 : (q11EdgeS005G004082F01LogY ^ 2) = N3.frac (8942112228081076052089) (1425813601231797675663481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082F01LogH3 = N3.frac (202248269150047979029043939132060898605327058085055) (1408830486842108316526907584176835951974515026891173) := by simp only [q11EdgeS005G004082F01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G004082F01LogH4 = N3.frac (15764428623602504116767092) (141155546521947969890684619) := by simp only [q11EdgeS005G004082F01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1425813601231797675663481 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (141155546521947969890684619 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (201261498120301188075272512025262278853502146698739 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8942112228081076052089 : Int) * (15764428623602504116767092 : Int) * (201261498120301188075272512025262278853502146698739 : Int) = (140967289963827279110203872399802821689273055188 : Int) * 1425813601231797675663481 * 141155546521947969890684619 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G004082F01LogY ^ 2) * q11EdgeS005G004082F01LogH4) = N3.frac (140967289963827279110203872399802821689273055188) (201261498120301188075272512025262278853502146698739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (201261498120301188075272512025262278853502146698739 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1408830486842108316526907584176835951974515026891173 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 201261498120301188075272512025262278853502146698739 + (140967289963827279110203872399802821689273055188 : Int) * 7) * (1408830486842108316526907584176835951974515026891173 : Int) = (202248269150047979029043939132060898605327058085055 : Int) * 7 * 201261498120301188075272512025262278853502146698739 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G004082F01LogY ^ 2) * q11EdgeS005G004082F01LogH4)) = N3.frac (202248269150047979029043939132060898605327058085055) (1408830486842108316526907584176835951974515026891173) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1408830486842108316526907584176835951974515026891173 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1408830486842108316526907584176835951974515026891173 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (202248269150047979029043939132060898605327058085055 : Int) * 1408830486842108316526907584176835951974515026891173 = (202248269150047979029043939132060898605327058085055 : Int) * 1408830486842108316526907584176835951974515026891173 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G004082F01LogY ^ 2) * q11EdgeS005G004082F01LogH4)) = q11EdgeS005G004082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G004082F01LogY ^ 2) 3 2 q11EdgeS005G004082F01LogH4 q11EdgeS005G004082F01LogH3 q11EdgeS005G004082F01LogH4_exact hBridge32
theorem q11EdgeS005G004082F01LogH2_exact : hsum (q11EdgeS005G004082F01LogY ^ 2) 2 4 = q11EdgeS005G004082F01LogH2 := by
  have hBridge1 : q11EdgeS005G004082F01LogY = N3.frac (94562742283) (1194074370059) := by simp only [q11EdgeS005G004082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1194074370059 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1194074370059 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1425813601231797675663481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (94562742283 : Int) * (94562742283 : Int) * (1425813601231797675663481 : Int) = (8942112228081076052089 : Int) * 1194074370059 * 1194074370059 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082F01LogY * q11EdgeS005G004082F01LogY) = N3.frac (8942112228081076052089) (1425813601231797675663481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082F01LogY ^ 2) = (q11EdgeS005G004082F01LogY * q11EdgeS005G004082F01LogY) := pow_two q11EdgeS005G004082F01LogY
  have hBridge8 : (q11EdgeS005G004082F01LogY ^ 2) = N3.frac (8942112228081076052089) (1425813601231797675663481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082F01LogH2 = N3.frac (2017772303572867592929463079883808697452254383836185158099746209218419502688) (10043648349847466047365644880494876051903464320508253734909562919897786766065) := by simp only [q11EdgeS005G004082F01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G004082F01LogH3 = N3.frac (202248269150047979029043939132060898605327058085055) (1408830486842108316526907584176835951974515026891173) := by simp only [q11EdgeS005G004082F01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1425813601231797675663481 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1408830486842108316526907584176835951974515026891173 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2008729669969493209473128976098975210380692864101650746981912583979557353213 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8942112228081076052089 : Int) * (202248269150047979029043939132060898605327058085055 : Int) * (2008729669969493209473128976098975210380692864101650746981912583979557353213 : Int) = (1808526720674876691266820756966697414312303946906882223566725047772429895 : Int) * 1425813601231797675663481 * 1408830486842108316526907584176835951974515026891173 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G004082F01LogY ^ 2) * q11EdgeS005G004082F01LogH3) = N3.frac (1808526720674876691266820756966697414312303946906882223566725047772429895) (2008729669969493209473128976098975210380692864101650746981912583979557353213) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2008729669969493209473128976098975210380692864101650746981912583979557353213 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (10043648349847466047365644880494876051903464320508253734909562919897786766065 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2008729669969493209473128976098975210380692864101650746981912583979557353213 + (1808526720674876691266820756966697414312303946906882223566725047772429895 : Int) * 5) * (10043648349847466047365644880494876051903464320508253734909562919897786766065 : Int) = (2017772303572867592929463079883808697452254383836185158099746209218419502688 : Int) * 5 * 2008729669969493209473128976098975210380692864101650746981912583979557353213 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G004082F01LogY ^ 2) * q11EdgeS005G004082F01LogH3)) = N3.frac (2017772303572867592929463079883808697452254383836185158099746209218419502688) (10043648349847466047365644880494876051903464320508253734909562919897786766065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10043648349847466047365644880494876051903464320508253734909562919897786766065 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (10043648349847466047365644880494876051903464320508253734909562919897786766065 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2017772303572867592929463079883808697452254383836185158099746209218419502688 : Int) * 10043648349847466047365644880494876051903464320508253734909562919897786766065 = (2017772303572867592929463079883808697452254383836185158099746209218419502688 : Int) * 10043648349847466047365644880494876051903464320508253734909562919897786766065 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G004082F01LogY ^ 2) * q11EdgeS005G004082F01LogH3)) = q11EdgeS005G004082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G004082F01LogY ^ 2) 2 3 q11EdgeS005G004082F01LogH3 q11EdgeS005G004082F01LogH2 q11EdgeS005G004082F01LogH3_exact hBridge32
theorem q11EdgeS005G004082F01LogH1_exact : hsum (q11EdgeS005G004082F01LogY ^ 2) 1 5 = q11EdgeS005G004082F01LogH1 := by
  have hBridge1 : q11EdgeS005G004082F01LogY = N3.frac (94562742283) (1194074370059) := by simp only [q11EdgeS005G004082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1194074370059 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1194074370059 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1425813601231797675663481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (94562742283 : Int) * (94562742283 : Int) * (1425813601231797675663481 : Int) = (8942112228081076052089 : Int) * 1194074370059 * 1194074370059 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082F01LogY * q11EdgeS005G004082F01LogY) = N3.frac (8942112228081076052089) (1425813601231797675663481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082F01LogY ^ 2) = (q11EdgeS005G004082F01LogY * q11EdgeS005G004082F01LogY) := pow_two q11EdgeS005G004082F01LogY
  have hBridge8 : (q11EdgeS005G004082F01LogY ^ 2) = N3.frac (8942112228081076052089) (1425813601231797675663481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082F01LogH1 = N3.frac (4791499954123201496536029618805727283889371990546862046977574821986262358162847041787555305833705987) (14320370423201817708395645775971556864359711916398914619725333761052777617243332175741339360210572265) := by simp only [q11EdgeS005G004082F01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G004082F01LogH2 = N3.frac (2017772303572867592929463079883808697452254383836185158099746209218419502688) (10043648349847466047365644880494876051903464320508253734909562919897786766065) := by simp only [q11EdgeS005G004082F01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1425813601231797675663481 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (10043648349847466047365644880494876051903464320508253734909562919897786766065 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (14320370423201817708395645775971556864359711916398914619725333761052777617243332175741339360210572265 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8942112228081076052089 : Int) * (2017772303572867592929463079883808697452254383836185158099746209218419502688 : Int) * (14320370423201817708395645775971556864359711916398914619725333761052777617243332175741339360210572265 : Int) = (18043146389262260404147693481874995769468018413890507069130234968669819081736316540442185763515232 : Int) * 1425813601231797675663481 * 10043648349847466047365644880494876051903464320508253734909562919897786766065 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G004082F01LogY ^ 2) * q11EdgeS005G004082F01LogH2) = N3.frac (18043146389262260404147693481874995769468018413890507069130234968669819081736316540442185763515232) (14320370423201817708395645775971556864359711916398914619725333761052777617243332175741339360210572265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (14320370423201817708395645775971556864359711916398914619725333761052777617243332175741339360210572265 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (14320370423201817708395645775971556864359711916398914619725333761052777617243332175741339360210572265 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 14320370423201817708395645775971556864359711916398914619725333761052777617243332175741339360210572265 + (18043146389262260404147693481874995769468018413890507069130234968669819081736316540442185763515232 : Int) * 3) * (14320370423201817708395645775971556864359711916398914619725333761052777617243332175741339360210572265 : Int) = (4791499954123201496536029618805727283889371990546862046977574821986262358162847041787555305833705987 : Int) * 3 * 14320370423201817708395645775971556864359711916398914619725333761052777617243332175741339360210572265 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G004082F01LogY ^ 2) * q11EdgeS005G004082F01LogH2)) = N3.frac (4791499954123201496536029618805727283889371990546862046977574821986262358162847041787555305833705987) (14320370423201817708395645775971556864359711916398914619725333761052777617243332175741339360210572265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14320370423201817708395645775971556864359711916398914619725333761052777617243332175741339360210572265 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (14320370423201817708395645775971556864359711916398914619725333761052777617243332175741339360210572265 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4791499954123201496536029618805727283889371990546862046977574821986262358162847041787555305833705987 : Int) * 14320370423201817708395645775971556864359711916398914619725333761052777617243332175741339360210572265 = (4791499954123201496536029618805727283889371990546862046977574821986262358162847041787555305833705987 : Int) * 14320370423201817708395645775971556864359711916398914619725333761052777617243332175741339360210572265 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G004082F01LogY ^ 2) * q11EdgeS005G004082F01LogH2)) = q11EdgeS005G004082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G004082F01LogY ^ 2) 1 4 q11EdgeS005G004082F01LogH2 q11EdgeS005G004082F01LogH1 q11EdgeS005G004082F01LogH2_exact hBridge32
theorem q11EdgeS005G004082F01LogH0_exact : hsum (q11EdgeS005G004082F01LogY ^ 2) 0 6 = q11EdgeS005G004082F01LogH0 := by
  have hBridge1 : q11EdgeS005G004082F01LogY = N3.frac (94562742283) (1194074370059) := by simp only [q11EdgeS005G004082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1194074370059 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1194074370059 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1425813601231797675663481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (94562742283 : Int) * (94562742283 : Int) * (1425813601231797675663481 : Int) = (8942112228081076052089 : Int) * 1194074370059 * 1194074370059 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082F01LogY * q11EdgeS005G004082F01LogY) = N3.frac (8942112228081076052089) (1425813601231797675663481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082F01LogY ^ 2) = (q11EdgeS005G004082F01LogY * q11EdgeS005G004082F01LogY) := pow_two q11EdgeS005G004082F01LogY
  have hBridge8 : (q11EdgeS005G004082F01LogY ^ 2) = N3.frac (8942112228081076052089) (1425813601231797675663481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082F01LogH0 = N3.frac (20461025054409321230311952389786498122918958529854753450986758921414028711617165079076081127840255669240771257406528495111308) (20418178924078706235291404725894748652326818609219603512255432564153644180714938715819026171600629299806214006498354571954465) := by simp only [q11EdgeS005G004082F01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G004082F01LogH1 = N3.frac (4791499954123201496536029618805727283889371990546862046977574821986262358162847041787555305833705987) (14320370423201817708395645775971556864359711916398914619725333761052777617243332175741339360210572265) := by simp only [q11EdgeS005G004082F01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1425813601231797675663481 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (14320370423201817708395645775971556864359711916398914619725333761052777617243332175741339360210572265 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (20418178924078706235291404725894748652326818609219603512255432564153644180714938715819026171600629299806214006498354571954465 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8942112228081076052089 : Int) * (4791499954123201496536029618805727283889371990546862046977574821986262358162847041787555305833705987 : Int) * (20418178924078706235291404725894748652326818609219603512255432564153644180714938715819026171600629299806214006498354571954465 : Int) = (42846130330614995020547663891749470592139920635149938731326357260384530902226363257054956239626369434557250908173923156843 : Int) * 1425813601231797675663481 * 14320370423201817708395645775971556864359711916398914619725333761052777617243332175741339360210572265 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G004082F01LogY ^ 2) * q11EdgeS005G004082F01LogH1) = N3.frac (42846130330614995020547663891749470592139920635149938731326357260384530902226363257054956239626369434557250908173923156843) (20418178924078706235291404725894748652326818609219603512255432564153644180714938715819026171600629299806214006498354571954465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (20418178924078706235291404725894748652326818609219603512255432564153644180714938715819026171600629299806214006498354571954465 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (20418178924078706235291404725894748652326818609219603512255432564153644180714938715819026171600629299806214006498354571954465 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 20418178924078706235291404725894748652326818609219603512255432564153644180714938715819026171600629299806214006498354571954465 + (42846130330614995020547663891749470592139920635149938731326357260384530902226363257054956239626369434557250908173923156843 : Int) * 1) * (20418178924078706235291404725894748652326818609219603512255432564153644180714938715819026171600629299806214006498354571954465 : Int) = (20461025054409321230311952389786498122918958529854753450986758921414028711617165079076081127840255669240771257406528495111308 : Int) * 1 * 20418178924078706235291404725894748652326818609219603512255432564153644180714938715819026171600629299806214006498354571954465 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G004082F01LogY ^ 2) * q11EdgeS005G004082F01LogH1)) = N3.frac (20461025054409321230311952389786498122918958529854753450986758921414028711617165079076081127840255669240771257406528495111308) (20418178924078706235291404725894748652326818609219603512255432564153644180714938715819026171600629299806214006498354571954465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20418178924078706235291404725894748652326818609219603512255432564153644180714938715819026171600629299806214006498354571954465 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (20418178924078706235291404725894748652326818609219603512255432564153644180714938715819026171600629299806214006498354571954465 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (20461025054409321230311952389786498122918958529854753450986758921414028711617165079076081127840255669240771257406528495111308 : Int) * 20418178924078706235291404725894748652326818609219603512255432564153644180714938715819026171600629299806214006498354571954465 = (20461025054409321230311952389786498122918958529854753450986758921414028711617165079076081127840255669240771257406528495111308 : Int) * 20418178924078706235291404725894748652326818609219603512255432564153644180714938715819026171600629299806214006498354571954465 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G004082F01LogY ^ 2) * q11EdgeS005G004082F01LogH1)) = q11EdgeS005G004082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G004082F01LogY ^ 2) 0 5 q11EdgeS005G004082F01LogH1 q11EdgeS005G004082F01LogH0 q11EdgeS005G004082F01LogH1_exact hBridge32
theorem q11EdgeS005G004082F01LogP0_exact : (q11EdgeS005G004082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G004082F01LogP0 := by
  have hBridge1 : q11EdgeS005G004082F01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G004082F01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G004082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G004082F01LogP1_exact : (q11EdgeS005G004082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G004082F01LogP1 := by
  have hBridge1 : q11EdgeS005G004082F01LogP1 = N3.frac (8942112228081076052089) (1425813601231797675663481) := by simp only [q11EdgeS005G004082F01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082F01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G004082F01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082F01LogY = N3.frac (94562742283) (1194074370059) := by simp only [q11EdgeS005G004082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1194074370059 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1194074370059 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1425813601231797675663481 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (94562742283 : Int) * (94562742283 : Int) * (1425813601231797675663481 : Int) = (8942112228081076052089 : Int) * 1194074370059 * 1194074370059 := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082F01LogY * q11EdgeS005G004082F01LogY) = N3.frac (8942112228081076052089) (1425813601231797675663481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082F01LogY ^ 2) = (q11EdgeS005G004082F01LogY * q11EdgeS005G004082F01LogY) := pow_two q11EdgeS005G004082F01LogY
  have hBridge10 : (q11EdgeS005G004082F01LogY ^ 2) = N3.frac (8942112228081076052089) (1425813601231797675663481) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1425813601231797675663481 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1425813601231797675663481 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (8942112228081076052089 : Int) * (1425813601231797675663481 : Int) = (8942112228081076052089 : Int) * 1 * 1425813601231797675663481 := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082F01LogP0 * (q11EdgeS005G004082F01LogY ^ 2)) = N3.frac (8942112228081076052089) (1425813601231797675663481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1425813601231797675663481 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1425813601231797675663481 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8942112228081076052089 : Int) * 1425813601231797675663481 = (8942112228081076052089 : Int) * 1425813601231797675663481 := by decide +kernel
  have hBridge19 : (q11EdgeS005G004082F01LogP0 * (q11EdgeS005G004082F01LogY ^ 2)) = q11EdgeS005G004082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082F01LogY ^ 2) 0 q11EdgeS005G004082F01LogP0 q11EdgeS005G004082F01LogP1 q11EdgeS005G004082F01LogP0_exact hBridge19
theorem q11EdgeS005G004082F01LogP2_exact : (q11EdgeS005G004082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G004082F01LogP2 := by
  have hBridge1 : q11EdgeS005G004082F01LogP2 = N3.frac (79961371099597106297572597014806338241263921) (2032944425457587758336085980053154331853557037361) := by simp only [q11EdgeS005G004082F01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082F01LogP1 = N3.frac (8942112228081076052089) (1425813601231797675663481) := by simp only [q11EdgeS005G004082F01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082F01LogY = N3.frac (94562742283) (1194074370059) := by simp only [q11EdgeS005G004082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1194074370059 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1194074370059 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1425813601231797675663481 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (94562742283 : Int) * (94562742283 : Int) * (1425813601231797675663481 : Int) = (8942112228081076052089 : Int) * 1194074370059 * 1194074370059 := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082F01LogY * q11EdgeS005G004082F01LogY) = N3.frac (8942112228081076052089) (1425813601231797675663481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082F01LogY ^ 2) = (q11EdgeS005G004082F01LogY * q11EdgeS005G004082F01LogY) := pow_two q11EdgeS005G004082F01LogY
  have hBridge10 : (q11EdgeS005G004082F01LogY ^ 2) = N3.frac (8942112228081076052089) (1425813601231797675663481) := hBridge9.trans hBridge8
  have hInt11 : (1425813601231797675663481 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1425813601231797675663481 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2032944425457587758336085980053154331853557037361 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8942112228081076052089 : Int) * (8942112228081076052089 : Int) * (2032944425457587758336085980053154331853557037361 : Int) = (79961371099597106297572597014806338241263921 : Int) * 1425813601231797675663481 * 1425813601231797675663481 := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082F01LogP1 * (q11EdgeS005G004082F01LogY ^ 2)) = N3.frac (79961371099597106297572597014806338241263921) (2032944425457587758336085980053154331853557037361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2032944425457587758336085980053154331853557037361 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2032944425457587758336085980053154331853557037361 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (79961371099597106297572597014806338241263921 : Int) * 2032944425457587758336085980053154331853557037361 = (79961371099597106297572597014806338241263921 : Int) * 2032944425457587758336085980053154331853557037361 := by decide +kernel
  have hBridge19 : (q11EdgeS005G004082F01LogP1 * (q11EdgeS005G004082F01LogY ^ 2)) = q11EdgeS005G004082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082F01LogY ^ 2) 1 q11EdgeS005G004082F01LogP1 q11EdgeS005G004082F01LogP2 q11EdgeS005G004082F01LogP1_exact hBridge19
theorem q11EdgeS005G004082F01LogP3_exact : (q11EdgeS005G004082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G004082F01LogP3 := by
  have hBridge1 : q11EdgeS005G004082F01LogP3 = N3.frac (715023554283836042385318520680911720048941566732822054308192380969) (2898599812365791067060792173302994531573871376770058797953697812380313641) := by simp only [q11EdgeS005G004082F01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082F01LogP2 = N3.frac (79961371099597106297572597014806338241263921) (2032944425457587758336085980053154331853557037361) := by simp only [q11EdgeS005G004082F01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082F01LogY = N3.frac (94562742283) (1194074370059) := by simp only [q11EdgeS005G004082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1194074370059 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1194074370059 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1425813601231797675663481 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (94562742283 : Int) * (94562742283 : Int) * (1425813601231797675663481 : Int) = (8942112228081076052089 : Int) * 1194074370059 * 1194074370059 := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082F01LogY * q11EdgeS005G004082F01LogY) = N3.frac (8942112228081076052089) (1425813601231797675663481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082F01LogY ^ 2) = (q11EdgeS005G004082F01LogY * q11EdgeS005G004082F01LogY) := pow_two q11EdgeS005G004082F01LogY
  have hBridge10 : (q11EdgeS005G004082F01LogY ^ 2) = N3.frac (8942112228081076052089) (1425813601231797675663481) := hBridge9.trans hBridge8
  have hInt11 : (2032944425457587758336085980053154331853557037361 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1425813601231797675663481 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2898599812365791067060792173302994531573871376770058797953697812380313641 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (79961371099597106297572597014806338241263921 : Int) * (8942112228081076052089 : Int) * (2898599812365791067060792173302994531573871376770058797953697812380313641 : Int) = (715023554283836042385318520680911720048941566732822054308192380969 : Int) * 2032944425457587758336085980053154331853557037361 * 1425813601231797675663481 := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082F01LogP2 * (q11EdgeS005G004082F01LogY ^ 2)) = N3.frac (715023554283836042385318520680911720048941566732822054308192380969) (2898599812365791067060792173302994531573871376770058797953697812380313641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2898599812365791067060792173302994531573871376770058797953697812380313641 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2898599812365791067060792173302994531573871376770058797953697812380313641 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (715023554283836042385318520680911720048941566732822054308192380969 : Int) * 2898599812365791067060792173302994531573871376770058797953697812380313641 = (715023554283836042385318520680911720048941566732822054308192380969 : Int) * 2898599812365791067060792173302994531573871376770058797953697812380313641 := by decide +kernel
  have hBridge19 : (q11EdgeS005G004082F01LogP2 * (q11EdgeS005G004082F01LogY ^ 2)) = q11EdgeS005G004082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082F01LogY ^ 2) 2 q11EdgeS005G004082F01LogP2 q11EdgeS005G004082F01LogP3 q11EdgeS005G004082F01LogP2_exact hBridge19
theorem q11EdgeS005G004082F01LogP4_exact : (q11EdgeS005G004082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G004082F01LogP4 := by
  have hBridge1 : q11EdgeS005G004082F01LogP4 = N3.frac (6393820868127483344292861241518819274229735164701744672871114720860388381270875576294241) (4132863036999081589724573095518486829541042400115126874379605703045534665871091537010487549844321) := by simp only [q11EdgeS005G004082F01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082F01LogP3 = N3.frac (715023554283836042385318520680911720048941566732822054308192380969) (2898599812365791067060792173302994531573871376770058797953697812380313641) := by simp only [q11EdgeS005G004082F01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082F01LogY = N3.frac (94562742283) (1194074370059) := by simp only [q11EdgeS005G004082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1194074370059 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1194074370059 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1425813601231797675663481 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (94562742283 : Int) * (94562742283 : Int) * (1425813601231797675663481 : Int) = (8942112228081076052089 : Int) * 1194074370059 * 1194074370059 := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082F01LogY * q11EdgeS005G004082F01LogY) = N3.frac (8942112228081076052089) (1425813601231797675663481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082F01LogY ^ 2) = (q11EdgeS005G004082F01LogY * q11EdgeS005G004082F01LogY) := pow_two q11EdgeS005G004082F01LogY
  have hBridge10 : (q11EdgeS005G004082F01LogY ^ 2) = N3.frac (8942112228081076052089) (1425813601231797675663481) := hBridge9.trans hBridge8
  have hInt11 : (2898599812365791067060792173302994531573871376770058797953697812380313641 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1425813601231797675663481 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4132863036999081589724573095518486829541042400115126874379605703045534665871091537010487549844321 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (715023554283836042385318520680911720048941566732822054308192380969 : Int) * (8942112228081076052089 : Int) * (4132863036999081589724573095518486829541042400115126874379605703045534665871091537010487549844321 : Int) = (6393820868127483344292861241518819274229735164701744672871114720860388381270875576294241 : Int) * 2898599812365791067060792173302994531573871376770058797953697812380313641 * 1425813601231797675663481 := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082F01LogP3 * (q11EdgeS005G004082F01LogY ^ 2)) = N3.frac (6393820868127483344292861241518819274229735164701744672871114720860388381270875576294241) (4132863036999081589724573095518486829541042400115126874379605703045534665871091537010487549844321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4132863036999081589724573095518486829541042400115126874379605703045534665871091537010487549844321 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4132863036999081589724573095518486829541042400115126874379605703045534665871091537010487549844321 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6393820868127483344292861241518819274229735164701744672871114720860388381270875576294241 : Int) * 4132863036999081589724573095518486829541042400115126874379605703045534665871091537010487549844321 = (6393820868127483344292861241518819274229735164701744672871114720860388381270875576294241 : Int) * 4132863036999081589724573095518486829541042400115126874379605703045534665871091537010487549844321 := by decide +kernel
  have hBridge19 : (q11EdgeS005G004082F01LogP3 * (q11EdgeS005G004082F01LogY ^ 2)) = q11EdgeS005G004082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082F01LogY ^ 2) 3 q11EdgeS005G004082F01LogP3 q11EdgeS005G004082F01LogP4 q11EdgeS005G004082F01LogP3_exact hBridge19
theorem q11EdgeS005G004082F01LogP5_exact : (q11EdgeS005G004082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G004082F01LogP5 := by
  have hBridge1 : q11EdgeS005G004082F01LogP5 = N3.frac (57174263769042730029619567560407063063100029098432292195780688458643362387283394214343967272321217776906719449) (5892692330181444800949900353793578254639774490395267968904886742901484612038943352328723281847223463147536509811934941401) := by simp only [q11EdgeS005G004082F01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082F01LogP4 = N3.frac (6393820868127483344292861241518819274229735164701744672871114720860388381270875576294241) (4132863036999081589724573095518486829541042400115126874379605703045534665871091537010487549844321) := by simp only [q11EdgeS005G004082F01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082F01LogY = N3.frac (94562742283) (1194074370059) := by simp only [q11EdgeS005G004082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1194074370059 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1194074370059 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1425813601231797675663481 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (94562742283 : Int) * (94562742283 : Int) * (1425813601231797675663481 : Int) = (8942112228081076052089 : Int) * 1194074370059 * 1194074370059 := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082F01LogY * q11EdgeS005G004082F01LogY) = N3.frac (8942112228081076052089) (1425813601231797675663481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082F01LogY ^ 2) = (q11EdgeS005G004082F01LogY * q11EdgeS005G004082F01LogY) := pow_two q11EdgeS005G004082F01LogY
  have hBridge10 : (q11EdgeS005G004082F01LogY ^ 2) = N3.frac (8942112228081076052089) (1425813601231797675663481) := hBridge9.trans hBridge8
  have hInt11 : (4132863036999081589724573095518486829541042400115126874379605703045534665871091537010487549844321 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1425813601231797675663481 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5892692330181444800949900353793578254639774490395267968904886742901484612038943352328723281847223463147536509811934941401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6393820868127483344292861241518819274229735164701744672871114720860388381270875576294241 : Int) * (8942112228081076052089 : Int) * (5892692330181444800949900353793578254639774490395267968904886742901484612038943352328723281847223463147536509811934941401 : Int) = (57174263769042730029619567560407063063100029098432292195780688458643362387283394214343967272321217776906719449 : Int) * 4132863036999081589724573095518486829541042400115126874379605703045534665871091537010487549844321 * 1425813601231797675663481 := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082F01LogP4 * (q11EdgeS005G004082F01LogY ^ 2)) = N3.frac (57174263769042730029619567560407063063100029098432292195780688458643362387283394214343967272321217776906719449) (5892692330181444800949900353793578254639774490395267968904886742901484612038943352328723281847223463147536509811934941401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5892692330181444800949900353793578254639774490395267968904886742901484612038943352328723281847223463147536509811934941401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5892692330181444800949900353793578254639774490395267968904886742901484612038943352328723281847223463147536509811934941401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (57174263769042730029619567560407063063100029098432292195780688458643362387283394214343967272321217776906719449 : Int) * 5892692330181444800949900353793578254639774490395267968904886742901484612038943352328723281847223463147536509811934941401 = (57174263769042730029619567560407063063100029098432292195780688458643362387283394214343967272321217776906719449 : Int) * 5892692330181444800949900353793578254639774490395267968904886742901484612038943352328723281847223463147536509811934941401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G004082F01LogP4 * (q11EdgeS005G004082F01LogY ^ 2)) = q11EdgeS005G004082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082F01LogY ^ 2) 4 q11EdgeS005G004082F01LogP4 q11EdgeS005G004082F01LogP5 q11EdgeS005G004082F01LogP4_exact hBridge19
theorem q11EdgeS005G004082F01LogP6_exact : (q11EdgeS005G004082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G004082F01LogP6 := by
  have hBridge1 : q11EdgeS005G004082F01LogP6 = N3.frac (511258683180689827639853071115536327846495123487194621526961376502598066377855361476615134604382240148262178300688724339341233378961) (8401880872246999180561186276955735693393301529969791719468817758249594793357203821604752668629841684639049581060251607081295672735545449530676881) := by simp only [q11EdgeS005G004082F01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082F01LogP5 = N3.frac (57174263769042730029619567560407063063100029098432292195780688458643362387283394214343967272321217776906719449) (5892692330181444800949900353793578254639774490395267968904886742901484612038943352328723281847223463147536509811934941401) := by simp only [q11EdgeS005G004082F01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082F01LogY = N3.frac (94562742283) (1194074370059) := by simp only [q11EdgeS005G004082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1194074370059 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1194074370059 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1425813601231797675663481 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (94562742283 : Int) * (94562742283 : Int) * (1425813601231797675663481 : Int) = (8942112228081076052089 : Int) * 1194074370059 * 1194074370059 := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082F01LogY * q11EdgeS005G004082F01LogY) = N3.frac (8942112228081076052089) (1425813601231797675663481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082F01LogY ^ 2) = (q11EdgeS005G004082F01LogY * q11EdgeS005G004082F01LogY) := pow_two q11EdgeS005G004082F01LogY
  have hBridge10 : (q11EdgeS005G004082F01LogY ^ 2) = N3.frac (8942112228081076052089) (1425813601231797675663481) := hBridge9.trans hBridge8
  have hInt11 : (5892692330181444800949900353793578254639774490395267968904886742901484612038943352328723281847223463147536509811934941401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1425813601231797675663481 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8401880872246999180561186276955735693393301529969791719468817758249594793357203821604752668629841684639049581060251607081295672735545449530676881 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (57174263769042730029619567560407063063100029098432292195780688458643362387283394214343967272321217776906719449 : Int) * (8942112228081076052089 : Int) * (8401880872246999180561186276955735693393301529969791719468817758249594793357203821604752668629841684639049581060251607081295672735545449530676881 : Int) = (511258683180689827639853071115536327846495123487194621526961376502598066377855361476615134604382240148262178300688724339341233378961 : Int) * 5892692330181444800949900353793578254639774490395267968904886742901484612038943352328723281847223463147536509811934941401 * 1425813601231797675663481 := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082F01LogP5 * (q11EdgeS005G004082F01LogY ^ 2)) = N3.frac (511258683180689827639853071115536327846495123487194621526961376502598066377855361476615134604382240148262178300688724339341233378961) (8401880872246999180561186276955735693393301529969791719468817758249594793357203821604752668629841684639049581060251607081295672735545449530676881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8401880872246999180561186276955735693393301529969791719468817758249594793357203821604752668629841684639049581060251607081295672735545449530676881 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (8401880872246999180561186276955735693393301529969791719468817758249594793357203821604752668629841684639049581060251607081295672735545449530676881 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (511258683180689827639853071115536327846495123487194621526961376502598066377855361476615134604382240148262178300688724339341233378961 : Int) * 8401880872246999180561186276955735693393301529969791719468817758249594793357203821604752668629841684639049581060251607081295672735545449530676881 = (511258683180689827639853071115536327846495123487194621526961376502598066377855361476615134604382240148262178300688724339341233378961 : Int) * 8401880872246999180561186276955735693393301529969791719468817758249594793357203821604752668629841684639049581060251607081295672735545449530676881 := by decide +kernel
  have hBridge19 : (q11EdgeS005G004082F01LogP5 * (q11EdgeS005G004082F01LogY ^ 2)) = q11EdgeS005G004082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082F01LogY ^ 2) 5 q11EdgeS005G004082F01LogP5 q11EdgeS005G004082F01LogP6 q11EdgeS005G004082F01LogP5_exact hBridge19
def q11EdgeS005G004082F01LogPositive : QI := ⟨((615220899217 : Rat) / 274877906944), ((1230441798435 : Rat) / 549755813888)⟩
theorem q11EdgeS005G004082F01LogPositive_exact : logPos q11EdgeS005G004082F01LogArgument q11EdgeS005G004082F01LogK = q11EdgeS005G004082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G004082F01LogArgument q11EdgeS005G004082F01LogK q11EdgeS005G004082F01LogDown q11EdgeS005G004082F01LogUp q11EdgeS005G004082F01LogY q11EdgeS005G004082F01LogH0 q11EdgeS005G004082F01LogP6 q11EdgeS005G004082F01LogPositive
    q11EdgeS005G004082F01LogDown_exact q11EdgeS005G004082F01LogUp_exact q11EdgeS005G004082F01LogY_exact q11EdgeS005G004082F01LogH0_exact q11EdgeS005G004082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G004082F01LogDown = N3.frac (644318556171) (549755813888) := by simp only [q11EdgeS005G004082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G004082F01LogUp = N3.frac (1288637112343) (1099511627776) := by simp only [q11EdgeS005G004082F01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G004082F01LogY = N3.frac (94562742283) (1194074370059) := by simp only [q11EdgeS005G004082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G004082F01LogH0 = N3.frac (20461025054409321230311952389786498122918958529854753450986758921414028711617165079076081127840255669240771257406528495111308) (20418178924078706235291404725894748652326818609219603512255432564153644180714938715819026171600629299806214006498354571954465) := by simp only [q11EdgeS005G004082F01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G004082F01LogP6 = N3.frac (511258683180689827639853071115536327846495123487194621526961376502598066377855361476615134604382240148262178300688724339341233378961) (8401880872246999180561186276955735693393301529969791719468817758249594793357203821604752668629841684639049581060251607081295672735545449530676881) := by simp only [q11EdgeS005G004082F01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (644318556171 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G004082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (1194074370059 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 1194074370059 ≤ (94562742283 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G004082F01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1194074370059 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (20418178924078706235291404725894748652326818609219603512255432564153644180714938715819026171600629299806214006498354571954465 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (24380824136521231534841299532369987562163285135395456553490149525342317779576421603342394094100855866894083240583265267926550383307363435 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (94562742283 : Int) * (20461025054409321230311952389786498122918958529854753450986758921414028711617165079076081127840255669240771257406528495111308 : Int) * (24380824136521231534841299532369987562163285135395456553490149525342317779576421603342394094100855866894083240583265267926550383307363435 : Int) = (1934850639066114696294949641529946583390648731153419612008165755931125846997416509531738775441558073243244742690287409044906443803036164 : Int) * 1194074370059 * 20418178924078706235291404725894748652326818609219603512255432564153644180714938715819026171600629299806214006498354571954465 := by decide +kernel
  have hBridge21 : (q11EdgeS005G004082F01LogY * q11EdgeS005G004082F01LogH0) = N3.frac (1934850639066114696294949641529946583390648731153419612008165755931125846997416509531738775441558073243244742690287409044906443803036164) (24380824136521231534841299532369987562163285135395456553490149525342317779576421603342394094100855866894083240583265267926550383307363435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (24380824136521231534841299532369987562163285135395456553490149525342317779576421603342394094100855866894083240583265267926550383307363435 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (24380824136521231534841299532369987562163285135395456553490149525342317779576421603342394094100855866894083240583265267926550383307363435 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (1934850639066114696294949641529946583390648731153419612008165755931125846997416509531738775441558073243244742690287409044906443803036164 : Int) * (24380824136521231534841299532369987562163285135395456553490149525342317779576421603342394094100855866894083240583265267926550383307363435 : Int) = (3869701278132229392589899283059893166781297462306839224016331511862251693994833019063477550883116146486489485380574818089812887606072328 : Int) * 1 * 24380824136521231534841299532369987562163285135395456553490149525342317779576421603342394094100855866894083240583265267926550383307363435 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G004082F01LogY * q11EdgeS005G004082F01LogH0)) = N3.frac (3869701278132229392589899283059893166781297462306839224016331511862251693994833019063477550883116146486489485380574818089812887606072328) (24380824136521231534841299532369987562163285135395456553490149525342317779576421603342394094100855866894083240583265267926550383307363435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1194074370059 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (8401880872246999180561186276955735693393301529969791719468817758249594793357203821604752668629841684639049581060251607081295672735545449530676881 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (10032470609839097002381687701761675606315508092528919956724163010775357453370009431052362457274677380234272465296987795049640514023219053946106973875949905979 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (94562742283 : Int) * (511258683180689827639853071115536327846495123487194621526961376502598066377855361476615134604382240148262178300688724339341233378961 : Int) * (10032470609839097002381687701761675606315508092528919956724163010775357453370009431052362457274677380234272465296987795049640514023219053946106973875949905979 : Int) = (48346023097561518893267116103884533087472314747135845246117772582310112830823263845562963304771552937562332076964222721105154490010046317307963 : Int) * 1194074370059 * 8401880872246999180561186276955735693393301529969791719468817758249594793357203821604752668629841684639049581060251607081295672735545449530676881 := by decide +kernel
  have hBridge31 : (q11EdgeS005G004082F01LogY * q11EdgeS005G004082F01LogP6) = N3.frac (48346023097561518893267116103884533087472314747135845246117772582310112830823263845562963304771552937562332076964222721105154490010046317307963) (10032470609839097002381687701761675606315508092528919956724163010775357453370009431052362457274677380234272465296987795049640514023219053946106973875949905979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1194074370059 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1194074370059 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1425813601231797675663481 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (94562742283 : Int) * (94562742283 : Int) * (1425813601231797675663481 : Int) = (8942112228081076052089 : Int) * 1194074370059 * 1194074370059 := by decide +kernel
  have hBridge36 : (q11EdgeS005G004082F01LogY * q11EdgeS005G004082F01LogY) = N3.frac (8942112228081076052089) (1425813601231797675663481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G004082F01LogY ^ 2) = (q11EdgeS005G004082F01LogY * q11EdgeS005G004082F01LogY) := pow_two q11EdgeS005G004082F01LogY
  have hBridge38 : (q11EdgeS005G004082F01LogY ^ 2) = N3.frac (8942112228081076052089) (1425813601231797675663481) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1425813601231797675663481 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1425813601231797675663481 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 1425813601231797675663481 - (8942112228081076052089 : Int) * 1) * (1425813601231797675663481 : Int) = (1416871489003716599611392 : Int) * 1 * 1425813601231797675663481 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G004082F01LogY ^ 2)) = N3.frac (1416871489003716599611392) (1425813601231797675663481) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (10032470609839097002381687701761675606315508092528919956724163010775357453370009431052362457274677380234272465296987795049640514023219053946106973875949905979 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1425813601231797675663481 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (9969551110375350755092513405541476596151276316888204060535485468610492622351170417874416045535017045817910442473220618094964285127970863702396528307709411328 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1416871489003716599611392 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (48346023097561518893267116103884533087472314747135845246117772582310112830823263845562963304771552937562332076964222721105154490010046317307963 : Int) * 1425813601231797675663481 * (9969551110375350755092513405541476596151276316888204060535485468610492622351170417874416045535017045817910442473220618094964285127970863702396528307709411328 : Int) = (48346023097561518893267116103884533087472314747135845246117772582310112830823263845562963304771552937562332076964222721105154490010046317307963 : Int) * 10032470609839097002381687701761675606315508092528919956724163010775357453370009431052362457274677380234272465296987795049640514023219053946106973875949905979 * (1416871489003716599611392 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G004082F01LogY * q11EdgeS005G004082F01LogP6) / ((1 : Rat) - (q11EdgeS005G004082F01LogY ^ 2))) = N3.frac (48346023097561518893267116103884533087472314747135845246117772582310112830823263845562963304771552937562332076964222721105154490010046317307963) (9969551110375350755092513405541476596151276316888204060535485468610492622351170417874416045535017045817910442473220618094964285127970863702396528307709411328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (9969551110375350755092513405541476596151276316888204060535485468610492622351170417874416045535017045817910442473220618094964285127970863702396528307709411328 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (4984775555187675377546256702770738298075638158444102030267742734305246311175585208937208022767508522908955221236610309047482142563985431851198264153854705664 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (48346023097561518893267116103884533087472314747135845246117772582310112830823263845562963304771552937562332076964222721105154490010046317307963 : Int) * (4984775555187675377546256702770738298075638158444102030267742734305246311175585208937208022767508522908955221236610309047482142563985431851198264153854705664 : Int) = (48346023097561518893267116103884533087472314747135845246117772582310112830823263845562963304771552937562332076964222721105154490010046317307963 : Int) * 1 * 9969551110375350755092513405541476596151276316888204060535485468610492622351170417874416045535017045817910442473220618094964285127970863702396528307709411328 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G004082F01LogY * q11EdgeS005G004082F01LogP6) / ((1 : Rat) - (q11EdgeS005G004082F01LogY ^ 2)))) = N3.frac (48346023097561518893267116103884533087472314747135845246117772582310112830823263845562963304771552937562332076964222721105154490010046317307963) (4984775555187675377546256702770738298075638158444102030267742734305246311175585208937208022767508522908955221236610309047482142563985431851198264153854705664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS005G004082F01LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS005G004082F01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS005G004082F01LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G004082F01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1288637112343 : Int) * 549755813888 - (644318556171 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge70 : (q11EdgeS005G004082F01LogUp - q11EdgeS005G004082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1288637112342 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (644318556171 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 549755813888 * (1288637112342 : Int) = (1 : Int) * 1099511627776 * (644318556171 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G004082F01LogUp - q11EdgeS005G004082F01LogDown) / q11EdgeS005G004082F01LogDown) = N3.frac (1) (1288637112342) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (24380824136521231534841299532369987562163285135395456553490149525342317779576421603342394094100855866894083240583265267926550383307363435 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (4984775555187675377546256702770738298075638158444102030267742734305246311175585208937208022767508522908955221236610309047482142563985431851198264153854705664 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (5757415766241765061065926491700202734277362073002937844959242858122559489407800916322475266296472343959843280528284906949841874661403173788133995097702185041920 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((3869701278132229392589899283059893166781297462306839224016331511862251693994833019063477550883116146486489485380574818089812887606072328 : Int) * 4984775555187675377546256702770738298075638158444102030267742734305246311175585208937208022767508522908955221236610309047482142563985431851198264153854705664 - (48346023097561518893267116103884533087472314747135845246117772582310112830823263845562963304771552937562332076964222721105154490010046317307963 : Int) * 24380824136521231534841299532369987562163285135395456553490149525342317779576421603342394094100855866894083240583265267926550383307363435) * (5757415766241765061065926491700202734277362073002937844959242858122559489407800916322475266296472343959843280528284906949841874661403173788133995097702185041920 : Int) = (913811568657743681782476571948543864360597861884772814911048282091696174154947449571508751319681923148324119008101192431511283027414377627378557361074216762831 : Int) * 24380824136521231534841299532369987562163285135395456553490149525342317779576421603342394094100855866894083240583265267926550383307363435 * 4984775555187675377546256702770738298075638158444102030267742734305246311175585208937208022767508522908955221236610309047482142563985431851198264153854705664 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G004082F01LogY * q11EdgeS005G004082F01LogH0)) - ((2 : Rat) * ((q11EdgeS005G004082F01LogY * q11EdgeS005G004082F01LogP6) / ((1 : Rat) - (q11EdgeS005G004082F01LogY ^ 2))))) = N3.frac (913811568657743681782476571948543864360597861884772814911048282091696174154947449571508751319681923148324119008101192431511283027414377627378557361074216762831) (5757415766241765061065926491700202734277362073002937844959242858122559489407800916322475266296472343959843280528284906949841874661403173788133995097702185041920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G004082F01LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (5757415766241765061065926491700202734277362073002937844959242858122559489407800916322475266296472343959843280528284906949841874661403173788133995097702185041920 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (549069954513718134028046273393650315692650039005559715743946348011260937634258357650992895726821169277176216175869456000312983957424466494382285604257792000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((913811568657743681782476571948543864360597861884772814911048282091696174154947449571508751319681923148324119008101192431511283027414377627378557361074216762831 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 5757415766241765061065926491700202734277362073002937844959242858122559489407800916322475266296472343959843280528284906949841874661403173788133995097702185041920) * (549069954513718134028046273393650315692650039005559715743946348011260937634258357650992895726821169277176216175869456000312983957424466494382285604257792000000000000000000000 : Int) = (1228906735010463093823936332551646326459032854599694740806187554364894870318142956737122508070974548993369423228361421881939281840981517649628805409997943930805561333069291167 : Int) * 5757415766241765061065926491700202734277362073002937844959242858122559489407800916322475266296472343959843280528284906949841874661403173788133995097702185041920 * 1000000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G004082F01LogY * q11EdgeS005G004082F01LogH0)) - ((2 : Rat) * ((q11EdgeS005G004082F01LogY * q11EdgeS005G004082F01LogP6) / ((1 : Rat) - (q11EdgeS005G004082F01LogY ^ 2))))) + ((q11EdgeS005G004082F01LogK : Rat) * L2.lo)) = N3.frac (1228906735010463093823936332551646326459032854599694740806187554364894870318142956737122508070974548993369423228361421881939281840981517649628805409997943930805561333069291167) (549069954513718134028046273393650315692650039005559715743946348011260937634258357650992895726821169277176216175869456000312983957424466494382285604257792000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (24380824136521231534841299532369987562163285135395456553490149525342317779576421603342394094100855866894083240583265267926550383307363435 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (4984775555187675377546256702770738298075638158444102030267742734305246311175585208937208022767508522908955221236610309047482142563985431851198264153854705664 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (5757415766241765061065926491700202734277362073002937844959242858122559489407800916322475266296472343959843280528284906949841874661403173788133995097702185041920 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((3869701278132229392589899283059893166781297462306839224016331511862251693994833019063477550883116146486489485380574818089812887606072328 : Int) * 4984775555187675377546256702770738298075638158444102030267742734305246311175585208937208022767508522908955221236610309047482142563985431851198264153854705664 + (48346023097561518893267116103884533087472314747135845246117772582310112830823263845562963304771552937562332076964222721105154490010046317307963 : Int) * 24380824136521231534841299532369987562163285135395456553490149525342317779576421603342394094100855866894083240583265267926550383307363435) * (5757415766241765061065926491700202734277362073002937844959242858122559489407800916322475266296472343959843280528284906949841874661403173788133995097702185041920 : Int) = (913811568657855361095831939057187311398797835156204875958114165894214706209612585932147953059165173593558141295386961418609070381900130534250480568067198157361 : Int) * 24380824136521231534841299532369987562163285135395456553490149525342317779576421603342394094100855866894083240583265267926550383307363435 * 4984775555187675377546256702770738298075638158444102030267742734305246311175585208937208022767508522908955221236610309047482142563985431851198264153854705664 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G004082F01LogY * q11EdgeS005G004082F01LogH0)) + ((2 : Rat) * ((q11EdgeS005G004082F01LogY * q11EdgeS005G004082F01LogP6) / ((1 : Rat) - (q11EdgeS005G004082F01LogY ^ 2))))) = N3.frac (913811568657855361095831939057187311398797835156204875958114165894214706209612585932147953059165173593558141295386961418609070381900130534250480568067198157361) (5757415766241765061065926491700202734277362073002937844959242858122559489407800916322475266296472343959843280528284906949841874661403173788133995097702185041920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (5757415766241765061065926491700202734277362073002937844959242858122559489407800916322475266296472343959843280528284906949841874661403173788133995097702185041920 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1288637112342 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (5757415766241765061065926491700202734277362073002937844959242858122559489407800916322475266296472343959843280528284906949841874661403173788133995097702185041920 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((913811568657855361095831939057187311398797835156204875958114165894214706209612585932147953059165173593558141295386961418609070381900130534250480568067198157361 : Int) * 1288637112342 + (1 : Int) * 5757415766241765061065926491700202734277362073002937844959242858122559489407800916322475266296472343959843280528284906949841874661403173788133995097702185041920) * (5757415766241765061065926491700202734277362073002937844959242858122559489407800916322475266296472343959843280528284906949841874661403173788133995097702185041920 : Int) = (913811568662323194367976413879663568083242387260798713895967879725648479729377713529721075939978548182337094787607540260815228218300651563643606552891143619121 : Int) * 5757415766241765061065926491700202734277362073002937844959242858122559489407800916322475266296472343959843280528284906949841874661403173788133995097702185041920 * 1288637112342 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G004082F01LogY * q11EdgeS005G004082F01LogH0)) + ((2 : Rat) * ((q11EdgeS005G004082F01LogY * q11EdgeS005G004082F01LogP6) / ((1 : Rat) - (q11EdgeS005G004082F01LogY ^ 2))))) + ((q11EdgeS005G004082F01LogUp - q11EdgeS005G004082F01LogDown) / q11EdgeS005G004082F01LogDown)) = N3.frac (913811568662323194367976413879663568083242387260798713895967879725648479729377713529721075939978548182337094787607540260815228218300651563643606552891143619121) (5757415766241765061065926491700202734277362073002937844959242858122559489407800916322475266296472343959843280528284906949841874661403173788133995097702185041920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G004082F01LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (5757415766241765061065926491700202734277362073002937844959242858122559489407800916322475266296472343959843280528284906949841874661403173788133995097702185041920 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (549069954513718134028046273393650315692650039005559715743946348011260937634258357650992895726821169277176216175869456000312983957424466494382285604257792000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((913811568662323194367976413879663568083242387260798713895967879725648479729377713529721075939978548182337094787607540260815228218300651563643606552891143619121 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 5757415766241765061065926491700202734277362073002937844959242858122559489407800916322475266296472343959843280528284906949841874661403173788133995097702185041920) * (549069954513718134028046273393650315692650039005559715743946348011260937634258357650992895726821169277176216175869456000312983957424466494382285604257792000000000000000000000 : Int) = (1228906735010899830179028580441150282195750298528520739797939385787029376458785885102122279483682834113664032448713190839190208338676594464005119078802221005395710448182845793 : Int) * 5757415766241765061065926491700202734277362073002937844959242858122559489407800916322475266296472343959843280528284906949841874661403173788133995097702185041920 * 500000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G004082F01LogY * q11EdgeS005G004082F01LogH0)) + ((2 : Rat) * ((q11EdgeS005G004082F01LogY * q11EdgeS005G004082F01LogP6) / ((1 : Rat) - (q11EdgeS005G004082F01LogY ^ 2))))) + ((q11EdgeS005G004082F01LogUp - q11EdgeS005G004082F01LogDown) / q11EdgeS005G004082F01LogDown)) + ((q11EdgeS005G004082F01LogK : Rat) * L2.hi)) = N3.frac (1228906735010899830179028580441150282195750298528520739797939385787029376458785885102122279483682834113664032448713190839190208338676594464005119078802221005395710448182845793) (549069954513718134028046273393650315692650039005559715743946348011260937634258357650992895726821169277176216175869456000312983957424466494382285604257792000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (549069954513718134028046273393650315692650039005559715743946348011260937634258357650992895726821169277176216175869456000312983957424466494382285604257792000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (2460883596868 : Int) * 549069954513718134028046273393650315692650039005559715743946348011260937634258357650992895726821169277176216175869456000312983957424466494382285604257792000000000000000000000 ≤ (1228906735010463093823936332551646326459032854599694740806187554364894870318142956737122508070974548993369423228361421881939281840981517649628805409997943930805561333069291167 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (1228906735010463093823936332551646326459032854599694740806187554364894870318142956737122508070974548993369423228361421881939281840981517649628805409997943930805561333069291167 : Int) * 1099511627776 < ((2460883596868 : Int)+1) * 549069954513718134028046273393650315692650039005559715743946348011260937634258357650992895726821169277176216175869456000312983957424466494382285604257792000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G004082F01LogY * q11EdgeS005G004082F01LogH0)) - ((2 : Rat) * ((q11EdgeS005G004082F01LogY * q11EdgeS005G004082F01LogP6) / ((1 : Rat) - (q11EdgeS005G004082F01LogY ^ 2))))) + ((q11EdgeS005G004082F01LogK : Rat) * L2.lo))) = N3.frac (2460883596868) 1099511627776 := root129_rdn_cert (2460883596868 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (549069954513718134028046273393650315692650039005559715743946348011260937634258357650992895726821169277176216175869456000312983957424466494382285604257792000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((2460883596870 : Int)-1) * 549069954513718134028046273393650315692650039005559715743946348011260937634258357650992895726821169277176216175869456000312983957424466494382285604257792000000000000000000000 < (1228906735010899830179028580441150282195750298528520739797939385787029376458785885102122279483682834113664032448713190839190208338676594464005119078802221005395710448182845793 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (1228906735010899830179028580441150282195750298528520739797939385787029376458785885102122279483682834113664032448713190839190208338676594464005119078802221005395710448182845793 : Int) * 1099511627776 ≤ (2460883596870 : Int) * 549069954513718134028046273393650315692650039005559715743946348011260937634258357650992895726821169277176216175869456000312983957424466494382285604257792000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G004082F01LogY * q11EdgeS005G004082F01LogH0)) + ((2 : Rat) * ((q11EdgeS005G004082F01LogY * q11EdgeS005G004082F01LogP6) / ((1 : Rat) - (q11EdgeS005G004082F01LogY ^ 2))))) + ((q11EdgeS005G004082F01LogUp - q11EdgeS005G004082F01LogDown) / q11EdgeS005G004082F01LogDown)) + ((q11EdgeS005G004082F01LogK : Rat) * L2.hi))) = N3.frac (2460883596870) 1099511627776 := root129_rup_cert (2460883596870 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G004082F01LogPositive.lo = N3.frac (615220899217) (274877906944) := by simp only [q11EdgeS005G004082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G004082F01LogPositive.hi = N3.frac (1230441798435) (549755813888) := by simp only [q11EdgeS005G004082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (2460883596868 : Int) * 274877906944 = (615220899217 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G004082F01LogY * q11EdgeS005G004082F01LogH0)) - ((2 : Rat) * ((q11EdgeS005G004082F01LogY * q11EdgeS005G004082F01LogP6) / ((1 : Rat) - (q11EdgeS005G004082F01LogY ^ 2))))) + ((q11EdgeS005G004082F01LogK : Rat) * L2.lo))) = q11EdgeS005G004082F01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (2460883596870 : Int) * 549755813888 = (1230441798435 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G004082F01LogY * q11EdgeS005G004082F01LogH0)) + ((2 : Rat) * ((q11EdgeS005G004082F01LogY * q11EdgeS005G004082F01LogP6) / ((1 : Rat) - (q11EdgeS005G004082F01LogY ^ 2))))) + ((q11EdgeS005G004082F01LogUp - q11EdgeS005G004082F01LogDown) / q11EdgeS005G004082F01LogDown)) + ((q11EdgeS005G004082F01LogK : Rat) * L2.hi))) = q11EdgeS005G004082F01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G004082F01LogValue : QI := ⟨((615220899217 : Rat) / 274877906944), ((1230441798435 : Rat) / 549755813888)⟩
theorem q11EdgeS005G004082F01LogValue_exact : logI q11EdgeS005G004082F01LogArgument = q11EdgeS005G004082F01LogValue := by
  refine q11LogI082_exact q11EdgeS005G004082F01LogArgument q11EdgeS005G004082F01LogK q11EdgeS005G004082F01LogPositive q11EdgeS005G004082F01LogValue q11EdgeS005G004082F01LogK_exact q11EdgeS005G004082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G004082F01LogArgument = N3.frac (2671131747682204930378770461916285411762281) (284888234609376841934138048887332025000000) := by simp only [q11EdgeS005G004082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (284888234609376841934138048887332025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 284888234609376841934138048887332025000000 < (2671131747682204930378770461916285411762281 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G004082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G004082F01LogPositive.lo = N3.frac (615220899217) (274877906944) := by simp only [q11EdgeS005G004082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G004082F01LogPositive.hi = N3.frac (1230441798435) (549755813888) := by simp only [q11EdgeS005G004082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G004082F01LogValue.lo = N3.frac (615220899217) (274877906944) := by simp only [q11EdgeS005G004082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G004082F01LogValue.hi = N3.frac (1230441798435) (549755813888) := by simp only [q11EdgeS005G004082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (615220899217 : Int) * 274877906944 = (615220899217 : Int) * 274877906944 := by decide +kernel
  have hBridge16 : q11EdgeS005G004082F01LogPositive.lo = q11EdgeS005G004082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1230441798435 : Int) * 549755813888 = (1230441798435 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G004082F01LogPositive.hi = q11EdgeS005G004082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G004082F01AtanMagnitude : Rat := ((1519392203173231852909 : Rat) / 602145398237500000000)
def q11EdgeS005G004082F01AtanReduced : Rat := ((602145398237500000000 : Rat) / 1519392203173231852909)
def q11EdgeS005G004082F01AtanRatio : Rat := ((-315101406698231852909 : Rat) / 3640929804583963705818)
def q11EdgeS005G004082F01AtanDown : Rat := ((-95156369167 : Rat) / 1099511627776)
def q11EdgeS005G004082F01AtanUp : Rat := ((-47578184583 : Rat) / 549755813888)
def q11EdgeS005G004082F01AtanIndex : Nat := 2
theorem q11EdgeS005G004082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G004082F01AtanArgument = q11EdgeS005G004082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS005G004082F01AtanArgument = N3.frac (1519392203173231852909) (602145398237500000000) := by simp only [q11EdgeS005G004082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (602145398237500000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 602145398237500000000 ≤ (1519392203173231852909 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G004082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G004082F01AtanMagnitude = N3.frac (1519392203173231852909) (602145398237500000000) := by simp only [q11EdgeS005G004082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1519392203173231852909 : Int) * 602145398237500000000 = (1519392203173231852909 : Int) * 602145398237500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G004082F01AtanArgument = q11EdgeS005G004082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G004082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS005G004082F01AtanMagnitude = q11EdgeS005G004082F01AtanReduced := by
  have hBridge1 : q11EdgeS005G004082F01AtanMagnitude = N3.frac (1519392203173231852909) (602145398237500000000) := by simp only [q11EdgeS005G004082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (602145398237500000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 602145398237500000000 < (1519392203173231852909 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G004082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1519392203173231852909 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1519392203173231852909 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 602145398237500000000 * (1519392203173231852909 : Int) = (602145398237500000000 : Int) * 1 * (1519392203173231852909 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G004082F01AtanMagnitude) = N3.frac (602145398237500000000) (1519392203173231852909) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G004082F01AtanReduced = N3.frac (602145398237500000000) (1519392203173231852909) := by simp only [q11EdgeS005G004082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (1519392203173231852909 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1519392203173231852909 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (602145398237500000000 : Int) * 1519392203173231852909 = (602145398237500000000 : Int) * 1519392203173231852909 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G004082F01AtanMagnitude) = q11EdgeS005G004082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G004082F01AtanIndex_exact : atIdx q11EdgeS005G004082F01AtanReduced = q11EdgeS005G004082F01AtanIndex := by
  have hBridge1 : q11EdgeS005G004082F01AtanReduced = N3.frac (602145398237500000000) (1519392203173231852909) := by simp only [q11EdgeS005G004082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (1519392203173231852909 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 1519392203173231852909 ≤ (602145398237500000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G004082F01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (1519392203173231852909 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 1519392203173231852909 ≤ (602145398237500000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G004082F01AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (1519392203173231852909 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (602145398237500000000 : Int) * 8 < (5 : Int) * 1519392203173231852909 := by decide +kernel
  have hBridge37 : q11EdgeS005G004082F01AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G004082F01AtanIndex]
theorem q11EdgeS005G004082F01AtanRatio_exact : (q11EdgeS005G004082F01AtanReduced - (q11EdgeS005G004082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS005G004082F01AtanReduced * ((q11EdgeS005G004082F01AtanIndex : Rat) / 4)) = q11EdgeS005G004082F01AtanRatio := by
  have hBridge1 : q11EdgeS005G004082F01AtanReduced = N3.frac (602145398237500000000) (1519392203173231852909) := by simp only [q11EdgeS005G004082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G004082F01AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G004082F01AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G004082F01AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G004082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1519392203173231852909 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3038784406346463705818 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((602145398237500000000 : Int) * 2 - (1 : Int) * 1519392203173231852909) * (3038784406346463705818 : Int) = (-315101406698231852909 : Int) * 1519392203173231852909 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G004082F01AtanReduced - ((q11EdgeS005G004082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-315101406698231852909) (3038784406346463705818) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1519392203173231852909 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1519392203173231852909 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (602145398237500000000 : Int) * (1 : Int) * (1519392203173231852909 : Int) = (301072699118750000000 : Int) * 1519392203173231852909 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G004082F01AtanReduced * ((q11EdgeS005G004082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (301072699118750000000) (1519392203173231852909) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1519392203173231852909 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1519392203173231852909 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1519392203173231852909 + (301072699118750000000 : Int) * 1) * (1519392203173231852909 : Int) = (1820464902291981852909 : Int) * 1 * 1519392203173231852909 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G004082F01AtanReduced * ((q11EdgeS005G004082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1820464902291981852909) (1519392203173231852909) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3038784406346463705818 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1519392203173231852909 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3640929804583963705818 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1820464902291981852909 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-315101406698231852909 : Int) * 1519392203173231852909 * (3640929804583963705818 : Int) = (-315101406698231852909 : Int) * 3038784406346463705818 * (1820464902291981852909 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G004082F01AtanReduced - ((q11EdgeS005G004082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G004082F01AtanReduced * ((q11EdgeS005G004082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-315101406698231852909) (3640929804583963705818) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G004082F01AtanRatio = N3.frac (-315101406698231852909) (3640929804583963705818) := by simp only [q11EdgeS005G004082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (3640929804583963705818 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (3640929804583963705818 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-315101406698231852909 : Int) * 3640929804583963705818 = (-315101406698231852909 : Int) * 3640929804583963705818 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G004082F01AtanReduced - ((q11EdgeS005G004082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G004082F01AtanReduced * ((q11EdgeS005G004082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G004082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G004082F01AtanDown_exact : rdn q11EdgeS005G004082F01AtanRatio = q11EdgeS005G004082F01AtanDown := by
  have hBridge1 : q11EdgeS005G004082F01AtanRatio = N3.frac (-315101406698231852909) (3640929804583963705818) := by simp only [q11EdgeS005G004082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (3640929804583963705818 : Nat) := by decide +kernel
  have hInt3 : (-95156369167 : Int) * 3640929804583963705818 ≤ (-315101406698231852909 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-315101406698231852909 : Int) * 1099511627776 < ((-95156369167 : Int)+1) * 3640929804583963705818 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G004082F01AtanRatio) = N3.frac (-95156369167) 1099511627776 := root129_rdn_cert (-95156369167 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G004082F01AtanDown = N3.frac (-95156369167) (1099511627776) := by simp only [q11EdgeS005G004082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-95156369167 : Int) * 1099511627776 = (-95156369167 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G004082F01AtanRatio) = q11EdgeS005G004082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G004082F01AtanUp_exact : rup q11EdgeS005G004082F01AtanRatio = q11EdgeS005G004082F01AtanUp := by
  have hBridge1 : q11EdgeS005G004082F01AtanRatio = N3.frac (-315101406698231852909) (3640929804583963705818) := by simp only [q11EdgeS005G004082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (3640929804583963705818 : Nat) := by decide +kernel
  have hInt3 : ((-95156369166 : Int)-1) * 3640929804583963705818 < (-315101406698231852909 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-315101406698231852909 : Int) * 1099511627776 ≤ (-95156369166 : Int) * 3640929804583963705818 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G004082F01AtanRatio) = N3.frac (-95156369166) 1099511627776 := root129_rup_cert (-95156369166 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G004082F01AtanUp = N3.frac (-47578184583) (549755813888) := by simp only [q11EdgeS005G004082F01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-95156369166 : Int) * 549755813888 = (-47578184583 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G004082F01AtanRatio) = q11EdgeS005G004082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G004082F01AtanH0 : Rat := ((8925257062996848134555089434862668821552341835246386662192613544166847694401751423486085975213944083540137956859544128521893 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G004082F01AtanH1 : Rat := ((2456037153354937355315049088871569445577308114643939151964018365502318220227856904891039809149038523 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G004082F01AtanH2 : Rat := ((1217912355176338297704565831266790325129629544798602437629887532046889315813 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G004082F01AtanH3 : Rat := ((143850946665702622457721197288465563149691846805119 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G004082F01AtanH4 : Rat := ((13216691404423503427302935 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G004082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G004082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G004082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G004082F01AtanP1 : Rat := ((9054734593046388273889 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G004082F01AtanP2 : Rat := ((81988218550510942665586725756308400879184321 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G004082F01AtanP3 : Rat := ((742381558731559042316920048536512578186528249751451563681462494369 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G004082F01AtanP4 : Rat := ((6722067981086346660365549132981771293635601468690022325009987011906425014157870292231041 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G004082F01AtanP5 : Rat := ((60866541485152037956209070480490639324937286244922677663701061880843897306824430845867022080902262998775588449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G004082F01AtanP6 : Rat := ((551130378744699247743624703183592873657790917925550344953780290930401908468991433148331537080755184790958942265318628725619356708161 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G004082F01AtanH6_exact : hsum (-q11EdgeS005G004082F01AtanDown ^ 2) 6 0 = q11EdgeS005G004082F01AtanH6 := by
  have hBridge1 : q11EdgeS005G004082F01AtanDown = N3.frac (-95156369167) (1099511627776) := by simp only [q11EdgeS005G004082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-95156369167 : Int) * (-95156369167 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9054734593046388273889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G004082F01AtanDown * q11EdgeS005G004082F01AtanDown) = N3.frac (9054734593046388273889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082F01AtanDown ^ 2) = (q11EdgeS005G004082F01AtanDown * q11EdgeS005G004082F01AtanDown) := pow_two q11EdgeS005G004082F01AtanDown
  have hBridge8 : (q11EdgeS005G004082F01AtanDown ^ 2) = N3.frac (9054734593046388273889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082F01AtanDown ^ 2)) = N3.frac (-9054734593046388273889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9054734593046388273889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082F01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G004082F01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G004082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G004082F01AtanH5_exact : hsum (-q11EdgeS005G004082F01AtanDown ^ 2) 5 1 = q11EdgeS005G004082F01AtanH5 := by
  have hBridge1 : q11EdgeS005G004082F01AtanDown = N3.frac (-95156369167) (1099511627776) := by simp only [q11EdgeS005G004082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-95156369167 : Int) * (-95156369167 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9054734593046388273889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G004082F01AtanDown * q11EdgeS005G004082F01AtanDown) = N3.frac (9054734593046388273889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082F01AtanDown ^ 2) = (q11EdgeS005G004082F01AtanDown * q11EdgeS005G004082F01AtanDown) := pow_two q11EdgeS005G004082F01AtanDown
  have hBridge8 : (q11EdgeS005G004082F01AtanDown ^ 2) = N3.frac (9054734593046388273889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082F01AtanDown ^ 2)) = N3.frac (-9054734593046388273889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9054734593046388273889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082F01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G004082F01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G004082F01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G004082F01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-9054734593046388273889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G004082F01AtanDown ^ 2)) * q11EdgeS005G004082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G004082F01AtanDown ^ 2)) * q11EdgeS005G004082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G004082F01AtanDown ^ 2)) * q11EdgeS005G004082F01AtanH6)) = q11EdgeS005G004082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G004082F01AtanDown ^ 2) 5 0 q11EdgeS005G004082F01AtanH6 q11EdgeS005G004082F01AtanH5 q11EdgeS005G004082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_841eed499094ef7f : q11EdgeS005G004082F01AtanH4 = N3.frac (13216691404423503427302935) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G004082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082F01AtanH4_exact : hsum (-q11EdgeS005G004082F01AtanDown ^ 2) 4 2 = q11EdgeS005G004082F01AtanH4 := by
  have hBridge1 : q11EdgeS005G004082F01AtanDown = N3.frac (-95156369167) (1099511627776) := by simp only [q11EdgeS005G004082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-95156369167 : Int) * (-95156369167 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9054734593046388273889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G004082F01AtanDown * q11EdgeS005G004082F01AtanDown) = N3.frac (9054734593046388273889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082F01AtanDown ^ 2) = (q11EdgeS005G004082F01AtanDown * q11EdgeS005G004082F01AtanDown) := pow_two q11EdgeS005G004082F01AtanDown
  have hBridge8 : (q11EdgeS005G004082F01AtanDown ^ 2) = N3.frac (9054734593046388273889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082F01AtanDown ^ 2)) = N3.frac (-9054734593046388273889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9054734593046388273889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082F01AtanH4 = N3.frac (13216691404423503427302935) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_841eed499094ef7f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G004082F01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G004082F01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9054734593046388273889 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-9054734593046388273889 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G004082F01AtanDown ^ 2)) * q11EdgeS005G004082F01AtanH5) = N3.frac (-9054734593046388273889) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-9054734593046388273889 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13216691404423503427302935 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G004082F01AtanDown ^ 2)) * q11EdgeS005G004082F01AtanH5)) = N3.frac (13216691404423503427302935) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13216691404423503427302935 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13216691404423503427302935 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G004082F01AtanDown ^ 2)) * q11EdgeS005G004082F01AtanH5)) = q11EdgeS005G004082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G004082F01AtanDown ^ 2) 4 1 q11EdgeS005G004082F01AtanH5 q11EdgeS005G004082F01AtanH4 q11EdgeS005G004082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a8e05747f31d45ec : q11EdgeS005G004082F01AtanH3 = N3.frac (143850946665702622457721197288465563149691846805119) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G004082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082F01AtanH3_exact : hsum (-q11EdgeS005G004082F01AtanDown ^ 2) 3 3 = q11EdgeS005G004082F01AtanH3 := by
  have hBridge1 : q11EdgeS005G004082F01AtanDown = N3.frac (-95156369167) (1099511627776) := by simp only [q11EdgeS005G004082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-95156369167 : Int) * (-95156369167 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9054734593046388273889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G004082F01AtanDown * q11EdgeS005G004082F01AtanDown) = N3.frac (9054734593046388273889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082F01AtanDown ^ 2) = (q11EdgeS005G004082F01AtanDown * q11EdgeS005G004082F01AtanDown) := pow_two q11EdgeS005G004082F01AtanDown
  have hBridge8 : (q11EdgeS005G004082F01AtanDown ^ 2) = N3.frac (9054734593046388273889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082F01AtanDown ^ 2)) = N3.frac (-9054734593046388273889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9054734593046388273889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082F01AtanH3 = N3.frac (143850946665702622457721197288465563149691846805119) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a8e05747f31d45ec
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G004082F01AtanH4 = N3.frac (13216691404423503427302935) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_841eed499094ef7f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-9054734593046388273889 : Int) * (13216691404423503427302935 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-119673632865252349206228735778065113749353564215 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G004082F01AtanDown ^ 2)) * q11EdgeS005G004082F01AtanH4) = N3.frac (-119673632865252349206228735778065113749353564215) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-119673632865252349206228735778065113749353564215 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143850946665702622457721197288465563149691846805119 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G004082F01AtanDown ^ 2)) * q11EdgeS005G004082F01AtanH4)) = N3.frac (143850946665702622457721197288465563149691846805119) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143850946665702622457721197288465563149691846805119 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143850946665702622457721197288465563149691846805119 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G004082F01AtanDown ^ 2)) * q11EdgeS005G004082F01AtanH4)) = q11EdgeS005G004082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G004082F01AtanDown ^ 2) 3 2 q11EdgeS005G004082F01AtanH4 q11EdgeS005G004082F01AtanH3 q11EdgeS005G004082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2332e0e4895bd152 : q11EdgeS005G004082F01AtanH2 = N3.frac (1217912355176338297704565831266790325129629544798602437629887532046889315813) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G004082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082F01AtanH2_exact : hsum (-q11EdgeS005G004082F01AtanDown ^ 2) 2 4 = q11EdgeS005G004082F01AtanH2 := by
  have hBridge1 : q11EdgeS005G004082F01AtanDown = N3.frac (-95156369167) (1099511627776) := by simp only [q11EdgeS005G004082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-95156369167 : Int) * (-95156369167 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9054734593046388273889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G004082F01AtanDown * q11EdgeS005G004082F01AtanDown) = N3.frac (9054734593046388273889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082F01AtanDown ^ 2) = (q11EdgeS005G004082F01AtanDown * q11EdgeS005G004082F01AtanDown) := pow_two q11EdgeS005G004082F01AtanDown
  have hBridge8 : (q11EdgeS005G004082F01AtanDown ^ 2) = N3.frac (9054734593046388273889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082F01AtanDown ^ 2)) = N3.frac (-9054734593046388273889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9054734593046388273889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082F01AtanH2 = N3.frac (1217912355176338297704565831266790325129629544798602437629887532046889315813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2332e0e4895bd152
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G004082F01AtanH3 = N3.frac (143850946665702622457721197288465563149691846805119) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a8e05747f31d45ec
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-9054734593046388273889 : Int) * (143850946665702622457721197288465563149691846805119 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1302532143016408539331867349610441267763359147240300069677113089779237791 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G004082F01AtanDown ^ 2)) * q11EdgeS005G004082F01AtanH3) = N3.frac (-1302532143016408539331867349610441267763359147240300069677113089779237791) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1302532143016408539331867349610441267763359147240300069677113089779237791 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1217912355176338297704565831266790325129629544798602437629887532046889315813 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G004082F01AtanDown ^ 2)) * q11EdgeS005G004082F01AtanH3)) = N3.frac (1217912355176338297704565831266790325129629544798602437629887532046889315813) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1217912355176338297704565831266790325129629544798602437629887532046889315813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1217912355176338297704565831266790325129629544798602437629887532046889315813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G004082F01AtanDown ^ 2)) * q11EdgeS005G004082F01AtanH3)) = q11EdgeS005G004082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G004082F01AtanDown ^ 2) 2 3 q11EdgeS005G004082F01AtanH3 q11EdgeS005G004082F01AtanH2 q11EdgeS005G004082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f3edf07200f3c283 : q11EdgeS005G004082F01AtanH1 = N3.frac (2456037153354937355315049088871569445577308114643939151964018365502318220227856904891039809149038523) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G004082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082F01AtanH1_exact : hsum (-q11EdgeS005G004082F01AtanDown ^ 2) 1 5 = q11EdgeS005G004082F01AtanH1 := by
  have hBridge1 : q11EdgeS005G004082F01AtanDown = N3.frac (-95156369167) (1099511627776) := by simp only [q11EdgeS005G004082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-95156369167 : Int) * (-95156369167 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9054734593046388273889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G004082F01AtanDown * q11EdgeS005G004082F01AtanDown) = N3.frac (9054734593046388273889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082F01AtanDown ^ 2) = (q11EdgeS005G004082F01AtanDown * q11EdgeS005G004082F01AtanDown) := pow_two q11EdgeS005G004082F01AtanDown
  have hBridge8 : (q11EdgeS005G004082F01AtanDown ^ 2) = N3.frac (9054734593046388273889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082F01AtanDown ^ 2)) = N3.frac (-9054734593046388273889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9054734593046388273889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082F01AtanH1 = N3.frac (2456037153354937355315049088871569445577308114643939151964018365502318220227856904891039809149038523) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f3edf07200f3c283
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G004082F01AtanH2 = N3.frac (1217912355176338297704565831266790325129629544798602437629887532046889315813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2332e0e4895bd152
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-9054734593046388273889 : Int) * (1217912355176338297704565831266790325129629544798602437629887532046889315813 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-11027873133713789851200981754263246788815608677994797324814691532345563048782930385481401262706757 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G004082F01AtanDown ^ 2)) * q11EdgeS005G004082F01AtanH2) = N3.frac (-11027873133713789851200981754263246788815608677994797324814691532345563048782930385481401262706757) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-11027873133713789851200981754263246788815608677994797324814691532345563048782930385481401262706757 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2456037153354937355315049088871569445577308114643939151964018365502318220227856904891039809149038523 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G004082F01AtanDown ^ 2)) * q11EdgeS005G004082F01AtanH2)) = N3.frac (2456037153354937355315049088871569445577308114643939151964018365502318220227856904891039809149038523) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2456037153354937355315049088871569445577308114643939151964018365502318220227856904891039809149038523 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2456037153354937355315049088871569445577308114643939151964018365502318220227856904891039809149038523 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G004082F01AtanDown ^ 2)) * q11EdgeS005G004082F01AtanH2)) = q11EdgeS005G004082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G004082F01AtanDown ^ 2) 1 4 q11EdgeS005G004082F01AtanH2 q11EdgeS005G004082F01AtanH1 q11EdgeS005G004082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_32456a5269f76561 : q11EdgeS005G004082F01AtanH0 = N3.frac (8925257062996848134555089434862668821552341835246386662192613544166847694401751423486085975213944083540137956859544128521893) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G004082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082F01AtanH0_exact : hsum (-q11EdgeS005G004082F01AtanDown ^ 2) 0 6 = q11EdgeS005G004082F01AtanH0 := by
  have hBridge1 : q11EdgeS005G004082F01AtanDown = N3.frac (-95156369167) (1099511627776) := by simp only [q11EdgeS005G004082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-95156369167 : Int) * (-95156369167 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9054734593046388273889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G004082F01AtanDown * q11EdgeS005G004082F01AtanDown) = N3.frac (9054734593046388273889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082F01AtanDown ^ 2) = (q11EdgeS005G004082F01AtanDown * q11EdgeS005G004082F01AtanDown) := pow_two q11EdgeS005G004082F01AtanDown
  have hBridge8 : (q11EdgeS005G004082F01AtanDown ^ 2) = N3.frac (9054734593046388273889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082F01AtanDown ^ 2)) = N3.frac (-9054734593046388273889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9054734593046388273889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082F01AtanH0 = N3.frac (8925257062996848134555089434862668821552341835246386662192613544166847694401751423486085975213944083540137956859544128521893) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_32456a5269f76561
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G004082F01AtanH1 = N3.frac (2456037153354937355315049088871569445577308114643939151964018365502318220227856904891039809149038523) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f3edf07200f3c283
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-9054734593046388273889 : Int) * (2456037153354937355315049088871569445577308114643939151964018365502318220227856904891039809149038523 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-22238764574290128602670496127767323000088736906872809765621126246496315886603315905635173901733502385266534026025936025947 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G004082F01AtanDown ^ 2)) * q11EdgeS005G004082F01AtanH1) = N3.frac (-22238764574290128602670496127767323000088736906872809765621126246496315886603315905635173901733502385266534026025936025947) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-22238764574290128602670496127767323000088736906872809765621126246496315886603315905635173901733502385266534026025936025947 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8925257062996848134555089434862668821552341835246386662192613544166847694401751423486085975213944083540137956859544128521893 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G004082F01AtanDown ^ 2)) * q11EdgeS005G004082F01AtanH1)) = N3.frac (8925257062996848134555089434862668821552341835246386662192613544166847694401751423486085975213944083540137956859544128521893) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8925257062996848134555089434862668821552341835246386662192613544166847694401751423486085975213944083540137956859544128521893 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8925257062996848134555089434862668821552341835246386662192613544166847694401751423486085975213944083540137956859544128521893 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G004082F01AtanDown ^ 2)) * q11EdgeS005G004082F01AtanH1)) = q11EdgeS005G004082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G004082F01AtanDown ^ 2) 0 5 q11EdgeS005G004082F01AtanH1 q11EdgeS005G004082F01AtanH0 q11EdgeS005G004082F01AtanH1_exact hBridge33
theorem q11EdgeS005G004082F01AtanP0_exact : (q11EdgeS005G004082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G004082F01AtanP0 := by
  have hBridge1 : q11EdgeS005G004082F01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G004082F01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G004082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8ce9cf8e70cb5a65 : q11EdgeS005G004082F01AtanP1 = N3.frac (9054734593046388273889) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G004082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082F01AtanP1_exact : (q11EdgeS005G004082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G004082F01AtanP1 := by
  have hBridge1 : q11EdgeS005G004082F01AtanP1 = N3.frac (9054734593046388273889) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8ce9cf8e70cb5a65
  have hBridge2 : q11EdgeS005G004082F01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G004082F01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082F01AtanDown = N3.frac (-95156369167) (1099511627776) := by simp only [q11EdgeS005G004082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-95156369167 : Int) * (-95156369167 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9054734593046388273889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G004082F01AtanDown * q11EdgeS005G004082F01AtanDown) = N3.frac (9054734593046388273889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082F01AtanDown ^ 2) = (q11EdgeS005G004082F01AtanDown * q11EdgeS005G004082F01AtanDown) := pow_two q11EdgeS005G004082F01AtanDown
  have hBridge10 : (q11EdgeS005G004082F01AtanDown ^ 2) = N3.frac (9054734593046388273889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (9054734593046388273889 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9054734593046388273889 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G004082F01AtanP0 * (q11EdgeS005G004082F01AtanDown ^ 2)) = N3.frac (9054734593046388273889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9054734593046388273889 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (9054734593046388273889 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082F01AtanP0 * (q11EdgeS005G004082F01AtanDown ^ 2)) = q11EdgeS005G004082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082F01AtanDown ^ 2) 0 q11EdgeS005G004082F01AtanP0 q11EdgeS005G004082F01AtanP1 q11EdgeS005G004082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_01f5e69f9e902ad2 : q11EdgeS005G004082F01AtanP2 = N3.frac (81988218550510942665586725756308400879184321) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G004082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082F01AtanP2_exact : (q11EdgeS005G004082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G004082F01AtanP2 := by
  have hBridge1 : q11EdgeS005G004082F01AtanP2 = N3.frac (81988218550510942665586725756308400879184321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_01f5e69f9e902ad2
  have hBridge2 : q11EdgeS005G004082F01AtanP1 = N3.frac (9054734593046388273889) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8ce9cf8e70cb5a65
  have hBridge3 : q11EdgeS005G004082F01AtanDown = N3.frac (-95156369167) (1099511627776) := by simp only [q11EdgeS005G004082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-95156369167 : Int) * (-95156369167 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9054734593046388273889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G004082F01AtanDown * q11EdgeS005G004082F01AtanDown) = N3.frac (9054734593046388273889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082F01AtanDown ^ 2) = (q11EdgeS005G004082F01AtanDown * q11EdgeS005G004082F01AtanDown) := pow_two q11EdgeS005G004082F01AtanDown
  have hBridge10 : (q11EdgeS005G004082F01AtanDown ^ 2) = N3.frac (9054734593046388273889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9054734593046388273889 : Int) * (9054734593046388273889 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (81988218550510942665586725756308400879184321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G004082F01AtanP1 * (q11EdgeS005G004082F01AtanDown ^ 2)) = N3.frac (81988218550510942665586725756308400879184321) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (81988218550510942665586725756308400879184321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (81988218550510942665586725756308400879184321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082F01AtanP1 * (q11EdgeS005G004082F01AtanDown ^ 2)) = q11EdgeS005G004082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082F01AtanDown ^ 2) 1 q11EdgeS005G004082F01AtanP1 q11EdgeS005G004082F01AtanP2 q11EdgeS005G004082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_fcfa1b1868a49af6 : q11EdgeS005G004082F01AtanP3 = N3.frac (742381558731559042316920048536512578186528249751451563681462494369) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G004082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082F01AtanP3_exact : (q11EdgeS005G004082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G004082F01AtanP3 := by
  have hBridge1 : q11EdgeS005G004082F01AtanP3 = N3.frac (742381558731559042316920048536512578186528249751451563681462494369) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fcfa1b1868a49af6
  have hBridge2 : q11EdgeS005G004082F01AtanP2 = N3.frac (81988218550510942665586725756308400879184321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_01f5e69f9e902ad2
  have hBridge3 : q11EdgeS005G004082F01AtanDown = N3.frac (-95156369167) (1099511627776) := by simp only [q11EdgeS005G004082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-95156369167 : Int) * (-95156369167 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9054734593046388273889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G004082F01AtanDown * q11EdgeS005G004082F01AtanDown) = N3.frac (9054734593046388273889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082F01AtanDown ^ 2) = (q11EdgeS005G004082F01AtanDown * q11EdgeS005G004082F01AtanDown) := pow_two q11EdgeS005G004082F01AtanDown
  have hBridge10 : (q11EdgeS005G004082F01AtanDown ^ 2) = N3.frac (9054734593046388273889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (81988218550510942665586725756308400879184321 : Int) * (9054734593046388273889 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (742381558731559042316920048536512578186528249751451563681462494369 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G004082F01AtanP2 * (q11EdgeS005G004082F01AtanDown ^ 2)) = N3.frac (742381558731559042316920048536512578186528249751451563681462494369) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (742381558731559042316920048536512578186528249751451563681462494369 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (742381558731559042316920048536512578186528249751451563681462494369 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082F01AtanP2 * (q11EdgeS005G004082F01AtanDown ^ 2)) = q11EdgeS005G004082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082F01AtanDown ^ 2) 2 q11EdgeS005G004082F01AtanP2 q11EdgeS005G004082F01AtanP3 q11EdgeS005G004082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_68d8f0122e0154a6 : q11EdgeS005G004082F01AtanP4 = N3.frac (6722067981086346660365549132981771293635601468690022325009987011906425014157870292231041) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G004082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082F01AtanP4_exact : (q11EdgeS005G004082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G004082F01AtanP4 := by
  have hBridge1 : q11EdgeS005G004082F01AtanP4 = N3.frac (6722067981086346660365549132981771293635601468690022325009987011906425014157870292231041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_68d8f0122e0154a6
  have hBridge2 : q11EdgeS005G004082F01AtanP3 = N3.frac (742381558731559042316920048536512578186528249751451563681462494369) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fcfa1b1868a49af6
  have hBridge3 : q11EdgeS005G004082F01AtanDown = N3.frac (-95156369167) (1099511627776) := by simp only [q11EdgeS005G004082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-95156369167 : Int) * (-95156369167 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9054734593046388273889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G004082F01AtanDown * q11EdgeS005G004082F01AtanDown) = N3.frac (9054734593046388273889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082F01AtanDown ^ 2) = (q11EdgeS005G004082F01AtanDown * q11EdgeS005G004082F01AtanDown) := pow_two q11EdgeS005G004082F01AtanDown
  have hBridge10 : (q11EdgeS005G004082F01AtanDown ^ 2) = N3.frac (9054734593046388273889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (742381558731559042316920048536512578186528249751451563681462494369 : Int) * (9054734593046388273889 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (6722067981086346660365549132981771293635601468690022325009987011906425014157870292231041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G004082F01AtanP3 * (q11EdgeS005G004082F01AtanDown ^ 2)) = N3.frac (6722067981086346660365549132981771293635601468690022325009987011906425014157870292231041) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6722067981086346660365549132981771293635601468690022325009987011906425014157870292231041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (6722067981086346660365549132981771293635601468690022325009987011906425014157870292231041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082F01AtanP3 * (q11EdgeS005G004082F01AtanDown ^ 2)) = q11EdgeS005G004082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082F01AtanDown ^ 2) 3 q11EdgeS005G004082F01AtanP3 q11EdgeS005G004082F01AtanP4 q11EdgeS005G004082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_793529b03e0dc19c : q11EdgeS005G004082F01AtanP5 = N3.frac (60866541485152037956209070480490639324937286244922677663701061880843897306824430845867022080902262998775588449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G004082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082F01AtanP5_exact : (q11EdgeS005G004082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G004082F01AtanP5 := by
  have hBridge1 : q11EdgeS005G004082F01AtanP5 = N3.frac (60866541485152037956209070480490639324937286244922677663701061880843897306824430845867022080902262998775588449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_793529b03e0dc19c
  have hBridge2 : q11EdgeS005G004082F01AtanP4 = N3.frac (6722067981086346660365549132981771293635601468690022325009987011906425014157870292231041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_68d8f0122e0154a6
  have hBridge3 : q11EdgeS005G004082F01AtanDown = N3.frac (-95156369167) (1099511627776) := by simp only [q11EdgeS005G004082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-95156369167 : Int) * (-95156369167 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9054734593046388273889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G004082F01AtanDown * q11EdgeS005G004082F01AtanDown) = N3.frac (9054734593046388273889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082F01AtanDown ^ 2) = (q11EdgeS005G004082F01AtanDown * q11EdgeS005G004082F01AtanDown) := pow_two q11EdgeS005G004082F01AtanDown
  have hBridge10 : (q11EdgeS005G004082F01AtanDown ^ 2) = N3.frac (9054734593046388273889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6722067981086346660365549132981771293635601468690022325009987011906425014157870292231041 : Int) * (9054734593046388273889 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (60866541485152037956209070480490639324937286244922677663701061880843897306824430845867022080902262998775588449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G004082F01AtanP4 * (q11EdgeS005G004082F01AtanDown ^ 2)) = N3.frac (60866541485152037956209070480490639324937286244922677663701061880843897306824430845867022080902262998775588449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (60866541485152037956209070480490639324937286244922677663701061880843897306824430845867022080902262998775588449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (60866541485152037956209070480490639324937286244922677663701061880843897306824430845867022080902262998775588449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082F01AtanP4 * (q11EdgeS005G004082F01AtanDown ^ 2)) = q11EdgeS005G004082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082F01AtanDown ^ 2) 4 q11EdgeS005G004082F01AtanP4 q11EdgeS005G004082F01AtanP5 q11EdgeS005G004082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_172f19693e672379 : q11EdgeS005G004082F01AtanP6 = N3.frac (551130378744699247743624703183592873657790917925550344953780290930401908468991433148331537080755184790958942265318628725619356708161) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G004082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082F01AtanP6_exact : (q11EdgeS005G004082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G004082F01AtanP6 := by
  have hBridge1 : q11EdgeS005G004082F01AtanP6 = N3.frac (551130378744699247743624703183592873657790917925550344953780290930401908468991433148331537080755184790958942265318628725619356708161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_172f19693e672379
  have hBridge2 : q11EdgeS005G004082F01AtanP5 = N3.frac (60866541485152037956209070480490639324937286244922677663701061880843897306824430845867022080902262998775588449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_793529b03e0dc19c
  have hBridge3 : q11EdgeS005G004082F01AtanDown = N3.frac (-95156369167) (1099511627776) := by simp only [q11EdgeS005G004082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-95156369167 : Int) * (-95156369167 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9054734593046388273889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G004082F01AtanDown * q11EdgeS005G004082F01AtanDown) = N3.frac (9054734593046388273889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082F01AtanDown ^ 2) = (q11EdgeS005G004082F01AtanDown * q11EdgeS005G004082F01AtanDown) := pow_two q11EdgeS005G004082F01AtanDown
  have hBridge10 : (q11EdgeS005G004082F01AtanDown ^ 2) = N3.frac (9054734593046388273889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (60866541485152037956209070480490639324937286244922677663701061880843897306824430845867022080902262998775588449 : Int) * (9054734593046388273889 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (551130378744699247743624703183592873657790917925550344953780290930401908468991433148331537080755184790958942265318628725619356708161 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G004082F01AtanP5 * (q11EdgeS005G004082F01AtanDown ^ 2)) = N3.frac (551130378744699247743624703183592873657790917925550344953780290930401908468991433148331537080755184790958942265318628725619356708161) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (551130378744699247743624703183592873657790917925550344953780290930401908468991433148331537080755184790958942265318628725619356708161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (551130378744699247743624703183592873657790917925550344953780290930401908468991433148331537080755184790958942265318628725619356708161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082F01AtanP5 * (q11EdgeS005G004082F01AtanDown ^ 2)) = q11EdgeS005G004082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082F01AtanDown ^ 2) 5 q11EdgeS005G004082F01AtanP5 q11EdgeS005G004082F01AtanP6 q11EdgeS005G004082F01AtanP5_exact hBridge19
def q11EdgeS005G004082F01AtanSeries : QI := ⟨((-13347551381654378452427498971828531374010588162060620336318302049426614186601942204324131700531042747822919993219973788780709775353186284177411649801663303530183 : Rat) / (45045 * 2 ^ 520)), ((-13347551381513395855067666776383524957554448993185988679766430487313692223193109579186667078293110735765313922692383418364005434228898262196372644205877596375353 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G004082F01AtanShifted : QI := ⟨((5563556733864728071860929033946805772030052005071998317608143746595502106062477171188707535254068210365013452611759582648182426267356703480039997118841664340330444421419444713 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1112711346775634644018381115488879321401284354063524235041248164958222422087814332026685198658975677452251050584653323020557133776756303342610250201404085074202767552347751531 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS005G004082F01AtanPositive : QI := ⟨((3519563248916464741976212610084200369984602208722861076536308300376301008749125998495035990881001792845084314614917295861488709315190115738810504194318903754494216394081450901 : Rat) / (859165191650390625 * 2 ^ 520)), ((17597816244595768858185764533884933540166752873806727842185437900559119974843361911257843585875343423784021824040503688141477634535638363626368870520327983568198067073358288407 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G004082F01AtanValue : QI := ⟨((1312242749415 : Rat) / 1099511627776), ((1312242749417 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_82ce8386d3dd5000 : q11EdgeS005G004082F01AtanSeries.lo = N3.frac (-13347551381654378452427498971828531374010588162060620336318302049426614186601942204324131700531042747822919993219973788780709775353186284177411649801663303530183) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G004082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_afbe0bdf14a66306 : q11EdgeS005G004082F01AtanSeries.hi = N3.frac (-13347551381513395855067666776383524957554448993185988679766430487313692223193109579186667078293110735765313922692383418364005434228898262196372644205877596375353) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G004082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082F01AtanSeries_exact : atser q11EdgeS005G004082F01AtanRatio = q11EdgeS005G004082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G004082F01AtanRatio q11EdgeS005G004082F01AtanDown q11EdgeS005G004082F01AtanUp q11EdgeS005G004082F01AtanH0 q11EdgeS005G004082F01AtanP6 q11EdgeS005G004082F01AtanSeries
    q11EdgeS005G004082F01AtanDown_exact q11EdgeS005G004082F01AtanUp_exact q11EdgeS005G004082F01AtanH0_exact q11EdgeS005G004082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G004082F01AtanDown = N3.frac (-95156369167) (1099511627776) := by simp only [q11EdgeS005G004082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G004082F01AtanUp = N3.frac (-47578184583) (549755813888) := by simp only [q11EdgeS005G004082F01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G004082F01AtanH0 = N3.frac (8925257062996848134555089434862668821552341835246386662192613544166847694401751423486085975213944083540137956859544128521893) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_32456a5269f76561
  have hBridge7 : q11EdgeS005G004082F01AtanP6 = N3.frac (551130378744699247743624703183592873657790917925550344953780290930401908468991433148331537080755184790958942265318628725619356708161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_172f19693e672379
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-95156369167 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G004082F01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-95156369167 : Int) * (8925257062996848134555089434862668821552341835246386662192613544166847694401751423486085975213944083540137956859544128521893 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-849295055996902256449159379562493514330495485688083461630425256069304818651155857664609751145359275019440855685035901060956544349673131 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G004082F01AtanDown * q11EdgeS005G004082F01AtanH0) = N3.frac (-849295055996902256449159379562493514330495485688083461630425256069304818651155857664609751145359275019440855685035901060956544349673131) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G004082F01AtanDown) = N3.frac (95156369167) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-95156369167) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (95156369167 : Int) * (551130378744699247743624703183592873657790917925550344953780290930401908468991433148331537080755184790958942265318628725619356708161 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (52443565778979131662679544026838763663211142211823466446066112915981985905956692584823036812564889855117792834138498695897246257642825997671887 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G004082F01AtanDown) * q11EdgeS005G004082F01AtanP6) = N3.frac (52443565778979131662679544026838763663211142211823466446066112915981985905956692584823036812564889855117792834138498695897246257642825997671887) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (52443565778979131662679544026838763663211142211823466446066112915981985905956692584823036812564889855117792834138498695897246257642825997671887 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (52443565778979131662679544026838763663211142211823466446066112915981985905956692584823036812564889855117792834138498695897246257642825997671887 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G004082F01AtanDown) * q11EdgeS005G004082F01AtanP6) / (13 : Rat)) = N3.frac (52443565778979131662679544026838763663211142211823466446066112915981985905956692584823036812564889855117792834138498695897246257642825997671887) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-849295055996902256449159379562493514330495485688083461630425256069304818651155857664609751145359275019440855685035901060956544349673131 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (52443565778979131662679544026838763663211142211823466446066112915981985905956692584823036812564889855117792834138498695897246257642825997671887 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-13347551381654378452427498971828531374010588162060620336318302049426614186601942204324131700531042747822919993219973788780709775353186284177411649801663303530183 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G004082F01AtanDown * q11EdgeS005G004082F01AtanH0) - (((-q11EdgeS005G004082F01AtanDown) * q11EdgeS005G004082F01AtanP6) / (13 : Rat))) = N3.frac (-13347551381654378452427498971828531374010588162060620336318302049426614186601942204324131700531042747822919993219973788780709775353186284177411649801663303530183) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-849295055996902256449159379562493514330495485688083461630425256069304818651155857664609751145359275019440855685035901060956544349673131 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (52443565778979131662679544026838763663211142211823466446066112915981985905956692584823036812564889855117792834138498695897246257642825997671887 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-13347551381654015018516650646446109004770482169428434283102774112804142948439434449161803420651429924177808918533277822476369195557223716260846185017499437353273 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G004082F01AtanDown * q11EdgeS005G004082F01AtanH0) + (((-q11EdgeS005G004082F01AtanDown) * q11EdgeS005G004082F01AtanP6) / (13 : Rat))) = N3.frac (-13347551381654015018516650646446109004770482169428434283102774112804142948439434449161803420651429924177808918533277822476369195557223716260846185017499437353273) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-47578184583 : Int) * 1099511627776 - (-95156369167 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G004082F01AtanUp - q11EdgeS005G004082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-13347551381654015018516650646446109004770482169428434283102774112804142948439434449161803420651429924177808918533277822476369195557223716260846185017499437353273 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-13347551381513395855067666776383524957554448993185988679766430487313692223193109579186667078293110735765313922692383418364005434228898262196372644205877596375353 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G004082F01AtanDown * q11EdgeS005G004082F01AtanH0) + (((-q11EdgeS005G004082F01AtanDown) * q11EdgeS005G004082F01AtanP6) / (13 : Rat))) + (q11EdgeS005G004082F01AtanUp - q11EdgeS005G004082F01AtanDown)) = N3.frac (-13347551381513395855067666776383524957554448993185988679766430487313692223193109579186667078293110735765313922692383418364005434228898262196372644205877596375353) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G004082F01AtanSeries.lo = N3.frac (-13347551381654378452427498971828531374010588162060620336318302049426614186601942204324131700531042747822919993219973788780709775353186284177411649801663303530183) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_82ce8386d3dd5000
  have hBridge53 : q11EdgeS005G004082F01AtanSeries.hi = N3.frac (-13347551381513395855067666776383524957554448993185988679766430487313692223193109579186667078293110735765313922692383418364005434228898262196372644205877596375353) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_afbe0bdf14a66306
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-13347551381654378452427498971828531374010588162060620336318302049426614186601942204324131700531042747822919993219973788780709775353186284177411649801663303530183 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-13347551381654378452427498971828531374010588162060620336318302049426614186601942204324131700531042747822919993219973788780709775353186284177411649801663303530183 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G004082F01AtanDown * q11EdgeS005G004082F01AtanH0) - (((-q11EdgeS005G004082F01AtanDown) * q11EdgeS005G004082F01AtanP6) / (13 : Rat))) = q11EdgeS005G004082F01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-13347551381513395855067666776383524957554448993185988679766430487313692223193109579186667078293110735765313922692383418364005434228898262196372644205877596375353 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-13347551381513395855067666776383524957554448993185988679766430487313692223193109579186667078293110735765313922692383418364005434228898262196372644205877596375353 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G004082F01AtanDown * q11EdgeS005G004082F01AtanH0) + (((-q11EdgeS005G004082F01AtanDown) * q11EdgeS005G004082F01AtanP6) / (13 : Rat))) + (q11EdgeS005G004082F01AtanUp - q11EdgeS005G004082F01AtanDown)) = q11EdgeS005G004082F01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_5660ae3e4214ec0e : q11EdgeS005G004082F01AtanShifted.lo = N3.frac (5563556733864728071860929033946805772030052005071998317608143746595502106062477171188707535254068210365013452611759582648182426267356703480039997118841664340330444421419444713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G004082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9ecab2b895afd63b : q11EdgeS005G004082F01AtanShifted.hi = N3.frac (1112711346775634644018381115488879321401284354063524235041248164958222422087814332026685198658975677452251050584653323020557133776756303342610250201404085074202767552347751531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G004082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082F01AtanShifted_exact : atanS q11EdgeS005G004082F01AtanReduced = q11EdgeS005G004082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G004082F01AtanReduced q11EdgeS005G004082F01AtanRatio q11EdgeS005G004082F01AtanIndex q11EdgeS005G004082F01AtanSeries q11EdgeS005G004082F01AtanShifted
    q11EdgeS005G004082F01AtanIndex_exact q11EdgeS005G004082F01AtanRatio_exact q11EdgeS005G004082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G004082F01AtanSeries.lo = N3.frac (-13347551381654378452427498971828531374010588162060620336318302049426614186601942204324131700531042747822919993219973788780709775353186284177411649801663303530183) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_82ce8386d3dd5000
  have hBridge9 : q11EdgeS005G004082F01AtanSeries.hi = N3.frac (-13347551381513395855067666776383524957554448993185988679766430487313692223193109579186667078293110735765313922692383418364005434228898262196372644205877596375353) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_afbe0bdf14a66306
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-13347551381654378452427498971828531374010588162060620336318302049426614186601942204324131700531042747822919993219973788780709775353186284177411649801663303530183 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (5563556733864728071860929033946805772030052005071998317608143746595502106062477171188707535254068210365013452611759582648182426267356703480039997118841664340330444421419444713 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G004082F01AtanSeries.lo) = N3.frac (5563556733864728071860929033946805772030052005071998317608143746595502106062477171188707535254068210365013452611759582648182426267356703480039997118841664340330444421419444713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-13347551381513395855067666776383524957554448993185988679766430487313692223193109579186667078293110735765313922692383418364005434228898262196372644205877596375353 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1112711346775634644018381115488879321401284354063524235041248164958222422087814332026685198658975677452251050584653323020557133776756303342610250201404085074202767552347751531 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G004082F01AtanSeries.hi) = N3.frac (1112711346775634644018381115488879321401284354063524235041248164958222422087814332026685198658975677452251050584653323020557133776756303342610250201404085074202767552347751531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G004082F01AtanShifted.lo = N3.frac (5563556733864728071860929033946805772030052005071998317608143746595502106062477171188707535254068210365013452611759582648182426267356703480039997118841664340330444421419444713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5660ae3e4214ec0e
  have hBridge21 : q11EdgeS005G004082F01AtanShifted.hi = N3.frac (1112711346775634644018381115488879321401284354063524235041248164958222422087814332026685198658975677452251050584653323020557133776756303342610250201404085074202767552347751531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9ecab2b895afd63b
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (5563556733864728071860929033946805772030052005071998317608143746595502106062477171188707535254068210365013452611759582648182426267356703480039997118841664340330444421419444713 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (5563556733864728071860929033946805772030052005071998317608143746595502106062477171188707535254068210365013452611759582648182426267356703480039997118841664340330444421419444713 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G004082F01AtanSeries.lo) = q11EdgeS005G004082F01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1112711346775634644018381115488879321401284354063524235041248164958222422087814332026685198658975677452251050584653323020557133776756303342610250201404085074202767552347751531 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1112711346775634644018381115488879321401284354063524235041248164958222422087814332026685198658975677452251050584653323020557133776756303342610250201404085074202767552347751531 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G004082F01AtanSeries.hi) = q11EdgeS005G004082F01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G004082F01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_50f61cf964875eba : q11EdgeS005G004082F01AtanPositive.lo = N3.frac (3519563248916464741976212610084200369984602208722861076536308300376301008749125998495035990881001792845084314614917295861488709315190115738810504194318903754494216394081450901) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G004082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7f9a14c0363c2b60 : q11EdgeS005G004082F01AtanPositive.hi = N3.frac (17597816244595768858185764533884933540166752873806727842185437900559119974843361911257843585875343423784021824040503688141477634535638363626368870520327983568198067073358288407) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G004082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082F01AtanPositive_exact : atanP q11EdgeS005G004082F01AtanMagnitude = q11EdgeS005G004082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G004082F01AtanMagnitude q11EdgeS005G004082F01AtanReduced q11EdgeS005G004082F01AtanShifted q11EdgeS005G004082F01AtanPositive
    q11EdgeS005G004082F01AtanReduced_exact q11EdgeS005G004082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G004082F01AtanMagnitude = N3.frac (1519392203173231852909) (602145398237500000000) := by simp only [q11EdgeS005G004082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (602145398237500000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 602145398237500000000 < (1519392203173231852909 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G004082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G004082F01AtanShifted.lo = N3.frac (5563556733864728071860929033946805772030052005071998317608143746595502106062477171188707535254068210365013452611759582648182426267356703480039997118841664340330444421419444713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5660ae3e4214ec0e
  have hBridge24 : q11EdgeS005G004082F01AtanShifted.hi = N3.frac (1112711346775634644018381115488879321401284354063524235041248164958222422087814332026685198658975677452251050584653323020557133776756303342610250201404085074202767552347751531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9ecab2b895afd63b
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) - (1112711346775634644018381115488879321401284354063524235041248164958222422087814332026685198658975677452251050584653323020557133776756303342610250201404085074202767552347751531 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (3519563248916464741976212610084200369984602208722861076536308300376301008749125998495035990881001792845084314614917295861488709315190115738810504194318903754494216394081450901 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G004082F01AtanShifted.hi) = N3.frac (3519563248916464741976212610084200369984602208722861076536308300376301008749125998495035990881001792845084314614917295861488709315190115738810504194318903754494216394081450901) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (5563556733864728071860929033946805772030052005071998317608143746595502106062477171188707535254068210365013452611759582648182426267356703480039997118841664340330444421419444713 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (17597816244595768858185764533884933540166752873806727842185437900559119974843361911257843585875343423784021824040503688141477634535638363626368870520327983568198067073358288407 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G004082F01AtanShifted.lo) = N3.frac (17597816244595768858185764533884933540166752873806727842185437900559119974843361911257843585875343423784021824040503688141477634535638363626368870520327983568198067073358288407) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G004082F01AtanPositive.lo = N3.frac (3519563248916464741976212610084200369984602208722861076536308300376301008749125998495035990881001792845084314614917295861488709315190115738810504194318903754494216394081450901) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_50f61cf964875eba
  have hBridge46 : q11EdgeS005G004082F01AtanPositive.hi = N3.frac (17597816244595768858185764533884933540166752873806727842185437900559119974843361911257843585875343423784021824040503688141477634535638363626368870520327983568198067073358288407) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7f9a14c0363c2b60
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (3519563248916464741976212610084200369984602208722861076536308300376301008749125998495035990881001792845084314614917295861488709315190115738810504194318903754494216394081450901 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (3519563248916464741976212610084200369984602208722861076536308300376301008749125998495035990881001792845084314614917295861488709315190115738810504194318903754494216394081450901 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G004082F01AtanShifted.hi) = q11EdgeS005G004082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (17597816244595768858185764533884933540166752873806727842185437900559119974843361911257843585875343423784021824040503688141477634535638363626368870520327983568198067073358288407 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (17597816244595768858185764533884933540166752873806727842185437900559119974843361911257843585875343423784021824040503688141477634535638363626368870520327983568198067073358288407 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G004082F01AtanShifted.lo) = q11EdgeS005G004082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G004082F01AtanValue_exact : atanI q11EdgeS005G004082F01AtanArgument = q11EdgeS005G004082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G004082F01AtanArgument q11EdgeS005G004082F01AtanMagnitude q11EdgeS005G004082F01AtanPositive q11EdgeS005G004082F01AtanValue
    q11EdgeS005G004082F01AtanMagnitude_exact q11EdgeS005G004082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G004082F01AtanArgument = N3.frac (1519392203173231852909) (602145398237500000000) := by simp only [q11EdgeS005G004082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (602145398237500000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 602145398237500000000 ≤ (1519392203173231852909 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G004082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G004082F01AtanPositive.lo = N3.frac (3519563248916464741976212610084200369984602208722861076536308300376301008749125998495035990881001792845084314614917295861488709315190115738810504194318903754494216394081450901) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_50f61cf964875eba
  have hBridge10 : q11EdgeS005G004082F01AtanPositive.hi = N3.frac (17597816244595768858185764533884933540166752873806727842185437900559119974843361911257843585875343423784021824040503688141477634535638363626368870520327983568198067073358288407) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7f9a14c0363c2b60
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1312242749415 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (3519563248916464741976212610084200369984602208722861076536308300376301008749125998495035990881001792845084314614917295861488709315190115738810504194318903754494216394081450901 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1251557773621224082966528825368460866923165441508782248053384455984367568243571989162739672696095118170965381903504028754377092819173447795030533012484207034081172486331826176 rfl
  have hInt13 : (3519563248916464741976212610084200369984602208722861076536308300376301008749125998495035990881001792845084314614917295861488709315190115738810504194318903754494216394081450901 : Int) * 1099511627776 < ((1312242749415 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1697439825032410127728353772503523209308807377771414820792112737533439368937399317331598353480311937006268431827014839217826733603014702806713137492784631365918827513668173823 rfl
  have hBridge14 : (rdn q11EdgeS005G004082F01AtanPositive.lo) = N3.frac (1312242749415) 1099511627776 := root129_rdn_cert (1312242749415 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1312242749417 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (17597816244595768858185764533884933540166752873806727842185437900559119974843361911257843585875343423784021824040503688141477634535638363626368870520327983568198067073358288407 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6295897773030004278547710862249981865427764860933496620528083056922107717711321220364830117020244714586404422824272885138745411659881964472569229250245563005000089241839992831 rfl
  have hInt17 : (17597816244595768858185764533884933540166752873806727842185437900559119974843361911257843585875343423784021824040503688141477634535638363626368870520327983568198067073358288407 : Int) * 1099511627776 ≤ (1312242749417 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8449090220238166774926702127109938515732099235467488723699402910666926968193535312106860013861790561299764645828321454722273720451058788536149123276098628994999910758160007168 rfl
  have hBridge18 : (rup q11EdgeS005G004082F01AtanPositive.hi) = N3.frac (1312242749417) 1099511627776 := root129_rup_cert (1312242749417 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G004082F01AtanValue.lo = N3.frac (1312242749415) (1099511627776) := by simp only [q11EdgeS005G004082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G004082F01AtanValue.hi = N3.frac (1312242749417) (1099511627776) := by simp only [q11EdgeS005G004082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1312242749415 : Int) * 1099511627776 = (1312242749415 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G004082F01AtanPositive.lo) = q11EdgeS005G004082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1312242749417 : Int) * 1099511627776 = (1312242749417 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G004082F01AtanPositive.hi) = q11EdgeS005G004082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G004082F01 : EV := ⟨⟨((926554239393 : Rat) / 549755813888), ((231638559849 : Rat) / 137438953472)⟩, ⟨((615220899217 : Rat) / 549755813888), ((1230441798435 : Rat) / 1099511627776)⟩, ⟨((1312242749415 : Rat) / 1099511627776), ((1312242749417 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G004082F01AtU_exact : edge q11EdgeS005G004082F01U q11EdgeS005G004082Y = q11EdgeS005G004082F01 := by
  refine q11Edge082_exact q11EdgeS005G004082F01U q11EdgeS005G004082Y q11EdgeS005G004082F01LogArgument q11EdgeS005G004082F01AtanArgument q11EdgeS005G004082F01LogValue q11EdgeS005G004082F01AtanValue q11EdgeS005G004082F01
    q11EdgeS005G004082F01LogArgument_exact q11EdgeS005G004082F01AtanArgument_exact q11EdgeS005G004082F01LogValue_exact q11EdgeS005G004082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G004082F01U = N3.frac (1519392203173231852909) (533749224457869205000) := by simp only [q11EdgeS005G004082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G004082Y = N3.frac (120429079647500000) (106749844891573841) := by simp only [q11EdgeS005G004082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (533749224457869205000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 533749224457869205000 ≤ (1519392203173231852909 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G004082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (106749844891573841 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 106749844891573841 ≤ (120429079647500000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G004082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G004082F01LogValue.lo = N3.frac (615220899217) (274877906944) := by simp only [q11EdgeS005G004082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G004082F01LogValue.hi = N3.frac (1230441798435) (549755813888) := by simp only [q11EdgeS005G004082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (615220899217 : Int) * (549755813888 : Int) = (615220899217 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082F01LogValue.lo) = N3.frac (615220899217) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (1230441798435 : Int) * (1099511627776 : Int) = (1230441798435 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082F01LogValue.hi) = N3.frac (1230441798435) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G004082F01AtanValue.lo = N3.frac (1312242749415) (1099511627776) := by simp only [q11EdgeS005G004082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G004082F01AtanValue.hi = N3.frac (1312242749417) (1099511627776) := by simp only [q11EdgeS005G004082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((615220899217 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (65465085329 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082F01LogValue.lo) - (1 : Rat)) = N3.frac (65465085329) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (293431739303924680361026519040000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1519392203173231852909 : Int) * (65465085329 : Int) * (293431739303924680361026519040000 : Int) = (99467140228952927819388461872061 : Int) * 533749224457869205000 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeS005G004082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082F01LogValue.lo) - (1 : Rat))) = N3.frac (99467140228952927819388461872061) (293431739303924680361026519040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (3667896741299058504512831488 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (120429079647500000 : Int) * (1312242749415 : Int) * (3667896741299058504512831488 : Int) = (4938505830817294344725390625 : Int) * 106749844891573841 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G004082Y * q11EdgeS005G004082F01AtanValue.lo) = N3.frac (4938505830817294344725390625) (3667896741299058504512831488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (293431739303924680361026519040000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (3667896741299058504512831488 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (293431739303924680361026519040000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((99467140228952927819388461872061 : Int) * 3667896741299058504512831488 + (4938505830817294344725390625 : Int) * 293431739303924680361026519040000) * (293431739303924680361026519040000 : Int) = (494547606694336475397419711872061 : Int) * 293431739303924680361026519040000 * 3667896741299058504512831488 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G004082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G004082Y * q11EdgeS005G004082F01AtanValue.lo)) = N3.frac (494547606694336475397419711872061) (293431739303924680361026519040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((1230441798435 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (130930170659 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082F01LogValue.hi) - (1 : Rat)) = N3.frac (130930170659) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (586863478607849360722053038080000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (1519392203173231852909 : Int) * (130930170659 : Int) * (586863478607849360722053038080000 : Int) = (198934280459425247841950155597031 : Int) * 533749224457869205000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G004082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082F01LogValue.hi) - (1 : Rat))) = N3.frac (198934280459425247841950155597031) (586863478607849360722053038080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (3667896741299058504512831488 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (120429079647500000 : Int) * (1312242749417 : Int) * (3667896741299058504512831488 : Int) = (4938505830824821162203359375 : Int) * 106749844891573841 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G004082Y * q11EdgeS005G004082F01AtanValue.hi) = N3.frac (4938505830824821162203359375) (3667896741299058504512831488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (586863478607849360722053038080000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (3667896741299058504512831488 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (586863478607849360722053038080000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((198934280459425247841950155597031 : Int) * 3667896741299058504512831488 + (4938505830824821162203359375 : Int) * 586863478607849360722053038080000) * (586863478607849360722053038080000 : Int) = (989095213391396633794487655597031 : Int) * 586863478607849360722053038080000 * 3667896741299058504512831488 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G004082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G004082Y * q11EdgeS005G004082F01AtanValue.hi)) = N3.frac (989095213391396633794487655597031) (586863478607849360722053038080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (293431739303924680361026519040000 : Nat) := by decide +kernel
  have hInt79 : (1853108478786 : Int) * 293431739303924680361026519040000 ≤ (494547606694336475397419711872061 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (494547606694336475397419711872061 : Int) * 1099511627776 < ((1853108478786 : Int)+1) * 293431739303924680361026519040000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G004082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G004082Y * q11EdgeS005G004082F01AtanValue.lo))) = N3.frac (1853108478786) 1099511627776 := root129_rdn_cert (1853108478786 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (586863478607849360722053038080000 : Nat) := by decide +kernel
  have hInt83 : ((1853108478792 : Int)-1) * 586863478607849360722053038080000 < (989095213391396633794487655597031 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (989095213391396633794487655597031 : Int) * 1099511627776 ≤ (1853108478792 : Int) * 586863478607849360722053038080000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G004082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G004082Y * q11EdgeS005G004082F01AtanValue.hi))) = N3.frac (1853108478792) 1099511627776 := root129_rup_cert (1853108478792 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G004082F01.g.lo = N3.frac (926554239393) (549755813888) := by simp only [q11EdgeS005G004082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1853108478786 : Int) * 549755813888 = (926554239393 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G004082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G004082Y * q11EdgeS005G004082F01AtanValue.lo))) = q11EdgeS005G004082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G004082F01.g.hi = N3.frac (231638559849) (137438953472) := by simp only [q11EdgeS005G004082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1853108478792 : Int) * 137438953472 = (231638559849 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G004082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G004082Y * q11EdgeS005G004082F01AtanValue.hi))) = q11EdgeS005G004082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G004082F01.l.lo = N3.frac (615220899217) (549755813888) := by simp only [q11EdgeS005G004082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (615220899217 : Int) * 549755813888 = (615220899217 : Int) * 549755813888 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082F01LogValue.lo) = q11EdgeS005G004082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G004082F01.l.hi = N3.frac (1230441798435) (1099511627776) := by simp only [q11EdgeS005G004082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1230441798435 : Int) * 1099511627776 = (1230441798435 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082F01LogValue.hi) = q11EdgeS005G004082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G004082F01.a.lo = N3.frac (1312242749415) (1099511627776) := by simp only [q11EdgeS005G004082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1312242749415 : Int) * 1099511627776 = (1312242749415 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G004082F01AtanValue.lo = q11EdgeS005G004082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G004082F01.a.hi = N3.frac (1312242749417) (1099511627776) := by simp only [q11EdgeS005G004082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (1312242749417 : Int) * 1099511627776 = (1312242749417 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G004082F01AtanValue.hi = q11EdgeS005G004082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G004082F01_exact : edge (q11EdgeS005G004082X + frequencyEdge 1) q11EdgeS005G004082Y = q11EdgeS005G004082F01 := by
  rw [q11EdgeS005G004082F01U_exact]
  exact q11EdgeS005G004082F01AtU_exact

end Li2Lean.P0.Q11Data
end
