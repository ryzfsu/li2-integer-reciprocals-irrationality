/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G032.Coordinates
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

def q11EdgeS005G032082F01U : Rat := ((8568961426742487631181 : Rat) / 5969507650572297845000)
def q11EdgeS005G032082F01LogArgument : Rat := ((79478274947073886644088395530668772683454761 : Rat) / 35635021590241195227939553323391644025000000)
def q11EdgeS005G032082F01AtanArgument : Rat := ((8568961426742487631181 : Rat) / 2459913619230000000000)
theorem q11EdgeS005G032082F01U_exact : q11EdgeS005G032082X + frequencyEdge 1 = q11EdgeS005G032082F01U := by
  have hBridge1 : q11EdgeS005G032082X = N3.frac (-385300049115959136319) (5969507650572297845000) := by simp only [q11EdgeS005G032082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-385300049115959136319 : Int) * 2 + (3 : Int) * 5969507650572297845000) * (5969507650572297845000 : Int) = (8568961426742487631181 : Int) * 5969507650572297845000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G032082X + frequencyEdge 1) = N3.frac (8568961426742487631181) (5969507650572297845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G032082F01U = N3.frac (8568961426742487631181) (5969507650572297845000) := by simp only [q11EdgeS005G032082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (8568961426742487631181 : Int) * 5969507650572297845000 = (8568961426742487631181 : Int) * 5969507650572297845000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G032082X + frequencyEdge 1) = q11EdgeS005G032082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G032082F01LogArgument_exact : q11EdgeS005G032082F01U ^ 2 + q11EdgeS005G032082Y ^ 2 = q11EdgeS005G032082F01LogArgument := by
  have hBridge1 : q11EdgeS005G032082F01U = N3.frac (8568961426742487631181) (5969507650572297845000) := by simp only [q11EdgeS005G032082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (35635021590241195227939553323391644025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8568961426742487631181 : Int) * (8568961426742487631181 : Int) * (35635021590241195227939553323391644025000000 : Int) = (73427099933000649218295495530668772683454761 : Int) * 5969507650572297845000 * 5969507650572297845000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082F01U * q11EdgeS005G032082F01U) = N3.frac (73427099933000649218295495530668772683454761) (35635021590241195227939553323391644025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082F01U ^ 2) = (q11EdgeS005G032082F01U * q11EdgeS005G032082F01U) := pow_two q11EdgeS005G032082F01U
  have hBridge8 : (q11EdgeS005G032082F01U ^ 2) = N3.frac (73427099933000649218295495530668772683454761) (35635021590241195227939553323391644025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082Y = N3.frac (2148396174000000) (5213543799626461) := by simp only [q11EdgeS005G032082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (5213543799626461 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (5213543799626461 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (27181038950623516125123131384521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2148396174000000 : Int) * (2148396174000000 : Int) * (27181038950623516125123131384521 : Int) = (4615606120457838276000000000000 : Int) * 5213543799626461 * 5213543799626461 := by decide +kernel
  have hBridge14 : (q11EdgeS005G032082Y * q11EdgeS005G032082Y) = N3.frac (4615606120457838276000000000000) (27181038950623516125123131384521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G032082Y ^ 2) = (q11EdgeS005G032082Y * q11EdgeS005G032082Y) := pow_two q11EdgeS005G032082Y
  have hBridge16 : (q11EdgeS005G032082Y ^ 2) = N3.frac (4615606120457838276000000000000) (27181038950623516125123131384521) := hBridge15.trans hBridge14
  have hInt17 : (35635021590241195227939553323391644025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (27181038950623516125123131384521 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (35635021590241195227939553323391644025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((73427099933000649218295495530668772683454761 : Int) * 27181038950623516125123131384521 + (4615606120457838276000000000000 : Int) * 35635021590241195227939553323391644025000000) * (35635021590241195227939553323391644025000000 : Int) = (79478274947073886644088395530668772683454761 : Int) * 35635021590241195227939553323391644025000000 * 27181038950623516125123131384521 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G032082F01U ^ 2) + (q11EdgeS005G032082Y ^ 2)) = N3.frac (79478274947073886644088395530668772683454761) (35635021590241195227939553323391644025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G032082F01LogArgument = N3.frac (79478274947073886644088395530668772683454761) (35635021590241195227939553323391644025000000) := by simp only [q11EdgeS005G032082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (35635021590241195227939553323391644025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (35635021590241195227939553323391644025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (79478274947073886644088395530668772683454761 : Int) * 35635021590241195227939553323391644025000000 = (79478274947073886644088395530668772683454761 : Int) * 35635021590241195227939553323391644025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G032082F01U ^ 2) + (q11EdgeS005G032082Y ^ 2)) = q11EdgeS005G032082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G032082F01AtanArgument_exact : q11EdgeS005G032082F01U / q11EdgeS005G032082Y = q11EdgeS005G032082F01AtanArgument := by
  have hBridge1 : q11EdgeS005G032082F01U = N3.frac (8568961426742487631181) (5969507650572297845000) := by simp only [q11EdgeS005G032082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082Y = N3.frac (2148396174000000) (5213543799626461) := by simp only [q11EdgeS005G032082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5213543799626461 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2459913619230000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2148396174000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8568961426742487631181 : Int) * 5213543799626461 * (2459913619230000000000 : Int) = (8568961426742487631181 : Int) * 5969507650572297845000 * (2148396174000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082F01U / q11EdgeS005G032082Y) = N3.frac (8568961426742487631181) (2459913619230000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G032082F01AtanArgument = N3.frac (8568961426742487631181) (2459913619230000000000) := by simp only [q11EdgeS005G032082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (2459913619230000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2459913619230000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (8568961426742487631181 : Int) * 2459913619230000000000 = (8568961426742487631181 : Int) * 2459913619230000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G032082F01U / q11EdgeS005G032082Y) = q11EdgeS005G032082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G032082F01LogK : Int := 1
def q11EdgeS005G032082F01LogDown : Rat := ((1226143321375 : Rat) / 1099511627776)
def q11EdgeS005G032082F01LogUp : Rat := ((38316978793 : Rat) / 34359738368)
def q11EdgeS005G032082F01LogY : Rat := ((126631693599 : Rat) / 2325654949151)
theorem q11EdgeS005G032082F01LogK_exact : logRed q11EdgeS005G032082F01LogArgument = q11EdgeS005G032082F01LogK := by
  have hBridge1 : q11EdgeS005G032082F01LogArgument = N3.frac (79478274947073886644088395530668772683454761) (35635021590241195227939553323391644025000000) := by simp only [q11EdgeS005G032082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (35635021590241195227939553323391644025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (3211612911684067115349905481180340039186841 : Int) * 79478274947073886644088395530668772683454761 + (-7162994229482972238806110897693690081488682 : Int) * 35635021590241195227939553323391644025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G032082F01LogArgument.num = (79478274947073886644088395530668772683454761 : Int) ∧ q11EdgeS005G032082F01LogArgument.den = (35635021590241195227939553323391644025000000 : Nat) := N3.canonical hInt2 (3211612911684067115349905481180340039186841) (-7162994229482972238806110897693690081488682) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 79478274947073886644088395530668772683454761 := by decide +kernel
  have hInt6 : (79478274947073886644088395530668772683454761 : Nat) < 2 ^ (145 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 79478274947073886644088395530668772683454761 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 35635021590241195227939553323391644025000000 := by decide +kernel
  have hInt9 : (35635021590241195227939553323391644025000000 : Nat) < 2 ^ (144 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 35635021590241195227939553323391644025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (35635021590241195227939553323391644025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (71270043180482390455879106646783288050000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (79478274947073886644088395530668772683454761 : Int) * 1 * (71270043180482390455879106646783288050000000 : Int) = (79478274947073886644088395530668772683454761 : Int) * 35635021590241195227939553323391644025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G032082F01LogArgument / pow2z (1 : Int)) = N3.frac (79478274947073886644088395530668772683454761) (71270043180482390455879106646783288050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (71270043180482390455879106646783288050000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (79478274947073886644088395530668772683454761 : Int) * 3 ≤ (4 : Int) * 71270043180482390455879106646783288050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G032082F01LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (71270043180482390455879106646783288050000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 71270043180482390455879106646783288050000000 ≤ (79478274947073886644088395530668772683454761 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G032082F01LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G032082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G032082F01LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 79478274947073886644088395530668772683454761 : Int) - (Nat.log2 35635021590241195227939553323391644025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G032082F01LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G032082F01LogDown_exact : rdn (q11EdgeS005G032082F01LogArgument / pow2z q11EdgeS005G032082F01LogK) = q11EdgeS005G032082F01LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G032082F01LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G032082F01LogK]
  have hBridge8 : pow2z q11EdgeS005G032082F01LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082F01LogArgument = N3.frac (79478274947073886644088395530668772683454761) (35635021590241195227939553323391644025000000) := by simp only [q11EdgeS005G032082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (35635021590241195227939553323391644025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (71270043180482390455879106646783288050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (79478274947073886644088395530668772683454761 : Int) * 1 * (71270043180482390455879106646783288050000000 : Int) = (79478274947073886644088395530668772683454761 : Int) * 35635021590241195227939553323391644025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082F01LogArgument / pow2z q11EdgeS005G032082F01LogK) = N3.frac (79478274947073886644088395530668772683454761) (71270043180482390455879106646783288050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (71270043180482390455879106646783288050000000 : Nat) := by decide +kernel
  have hInt17 : (1226143321375 : Int) * 71270043180482390455879106646783288050000000 ≤ (79478274947073886644088395530668772683454761 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (79478274947073886644088395530668772683454761 : Int) * 1099511627776 < ((1226143321375 : Int)+1) * 71270043180482390455879106646783288050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G032082F01LogArgument / pow2z q11EdgeS005G032082F01LogK)) = N3.frac (1226143321375) 1099511627776 := root129_rdn_cert (1226143321375 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G032082F01LogDown = N3.frac (1226143321375) (1099511627776) := by simp only [q11EdgeS005G032082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1226143321375 : Int) * 1099511627776 = (1226143321375 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G032082F01LogArgument / pow2z q11EdgeS005G032082F01LogK)) = q11EdgeS005G032082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G032082F01LogUp_exact : rup (q11EdgeS005G032082F01LogArgument / pow2z q11EdgeS005G032082F01LogK) = q11EdgeS005G032082F01LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G032082F01LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G032082F01LogK]
  have hBridge8 : pow2z q11EdgeS005G032082F01LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082F01LogArgument = N3.frac (79478274947073886644088395530668772683454761) (35635021590241195227939553323391644025000000) := by simp only [q11EdgeS005G032082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (35635021590241195227939553323391644025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (71270043180482390455879106646783288050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (79478274947073886644088395530668772683454761 : Int) * 1 * (71270043180482390455879106646783288050000000 : Int) = (79478274947073886644088395530668772683454761 : Int) * 35635021590241195227939553323391644025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082F01LogArgument / pow2z q11EdgeS005G032082F01LogK) = N3.frac (79478274947073886644088395530668772683454761) (71270043180482390455879106646783288050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (71270043180482390455879106646783288050000000 : Nat) := by decide +kernel
  have hInt17 : ((1226143321376 : Int)-1) * 71270043180482390455879106646783288050000000 < (79478274947073886644088395530668772683454761 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (79478274947073886644088395530668772683454761 : Int) * 1099511627776 ≤ (1226143321376 : Int) * 71270043180482390455879106646783288050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G032082F01LogArgument / pow2z q11EdgeS005G032082F01LogK)) = N3.frac (1226143321376) 1099511627776 := root129_rup_cert (1226143321376 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G032082F01LogUp = N3.frac (38316978793) (34359738368) := by simp only [q11EdgeS005G032082F01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1226143321376 : Int) * 34359738368 = (38316978793 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G032082F01LogArgument / pow2z q11EdgeS005G032082F01LogK)) = q11EdgeS005G032082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G032082F01LogY_exact : logCoordinate q11EdgeS005G032082F01LogDown = q11EdgeS005G032082F01LogY := by
  have hBridge1 : q11EdgeS005G032082F01LogDown = N3.frac (1226143321375) (1099511627776) := by simp only [q11EdgeS005G032082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1226143321375 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (126631693599 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G032082F01LogDown - (1 : Rat)) = N3.frac (126631693599) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1226143321375 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2325654949151 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G032082F01LogDown + (1 : Rat)) = N3.frac (2325654949151) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2325654949151 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2325654949151 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (126631693599 : Int) * 1099511627776 * (2325654949151 : Int) = (126631693599 : Int) * 1099511627776 * (2325654949151 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G032082F01LogDown - (1 : Rat)) / (q11EdgeS005G032082F01LogDown + (1 : Rat))) = N3.frac (126631693599) (2325654949151) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G032082F01LogDown = ((q11EdgeS005G032082F01LogDown - (1 : Rat)) / (q11EdgeS005G032082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G032082F01LogDown = N3.frac (126631693599) (2325654949151) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G032082F01LogY = N3.frac (126631693599) (2325654949151) := by simp only [q11EdgeS005G032082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2325654949151 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2325654949151 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (126631693599 : Int) * 2325654949151 = (126631693599 : Int) * 2325654949151 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G032082F01LogDown = q11EdgeS005G032082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G032082F01LogH0 : Rat := ((1783788176006292529231551252177370210889603818177469410677978054691839647538216473365740449546277485099966873782632948596185612 : Rat) / 1782023926304608798841436775084696014541550854844875977282640262003654321485657929401922470221847529204907127297801514434040385)
def q11EdgeS005G032082F01LogH1 : Rat := ((330062721950068432247783900530841682775424029592105711630261282219000755290464942865474459078030398881 : Rat) / 988426146781327877739585968618982217284396790341778456763385443138967600932375002459048854260203297155)
def q11EdgeS005G032082F01LogH2 : Rat := ((12209089128004114102008039367412417420647032744301619307345338915246807899232 : Rat) / 60916144790925325486725147344182177363289821573292117960941278471346561224385)
def q11EdgeS005G032082F01LogH3 : Rat := ((322534768648693331464545520691557466043523897862071 : Rat) / 2252536545055555017434827369755709056069160158883277)
def q11EdgeS005G032082F01LogH4 : Rat := ((59639700640029703509984020 : Rat) / 535458423308543499166459299)
def q11EdgeS005G032082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G032082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G032082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G032082F01LogP1 : Rat := ((16035585823751017572801 : Rat) / 5408670942510540395620801)
def q11EdgeS005G032082F01LogP2 : Rat := ((257140012710884600816027199395101905334985601 : Rat) / 29253721364357857369283472334489728000898183881601)
def q11EdgeS005G032082F01LogP3 : Rat := ((4123390742545817570850646830860950820059290257657465981891304238401 : Rat) / 158223752703702144121364019075797863281272263826732773924522801224276782401)
def q11EdgeS005G032082F01LogP4 : Rat := ((66120986136953894074253803366928132486237032941146037361537628978059121317555162877331201 : Rat) / 855780213663487340034273565903880707605538346616258404124143240812958961846212123341167839186323201)
def q11EdgeS005G032082F01LogP5 : Rat := ((1060288747950175422741531681473833776626041395703842884104720507984140076083955094231977170406722920879606264001 : Rat) / 4628633574817165711276459156064145492315716506090586953980883797412089146715994621823175247329474101830927603370913024504001)
def q11EdgeS005G032082F01LogP6 : Rat := ((17002351215712548801230889234816669874520621078873496875019538697056417652710748288178685611004079943704265910847965918153586643036801 : Rat) / 25034755919642291561850624552949597514812792761930036633223294710506171075354529450740106223818505362862748545066375377376255125580125526145503324801)
theorem q11EdgeS005G032082F01LogH6_exact : hsum (q11EdgeS005G032082F01LogY ^ 2) 6 0 = q11EdgeS005G032082F01LogH6 := by
  have hBridge1 : q11EdgeS005G032082F01LogY = N3.frac (126631693599) (2325654949151) := by simp only [q11EdgeS005G032082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2325654949151 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2325654949151 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5408670942510540395620801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (126631693599 : Int) * (126631693599 : Int) * (5408670942510540395620801 : Int) = (16035585823751017572801 : Int) * 2325654949151 * 2325654949151 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082F01LogY * q11EdgeS005G032082F01LogY) = N3.frac (16035585823751017572801) (5408670942510540395620801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082F01LogY ^ 2) = (q11EdgeS005G032082F01LogY * q11EdgeS005G032082F01LogY) := pow_two q11EdgeS005G032082F01LogY
  have hBridge8 : (q11EdgeS005G032082F01LogY ^ 2) = N3.frac (16035585823751017572801) (5408670942510540395620801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082F01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G032082F01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G032082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G032082F01LogH5_exact : hsum (q11EdgeS005G032082F01LogY ^ 2) 5 1 = q11EdgeS005G032082F01LogH5 := by
  have hBridge1 : q11EdgeS005G032082F01LogY = N3.frac (126631693599) (2325654949151) := by simp only [q11EdgeS005G032082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2325654949151 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2325654949151 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5408670942510540395620801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (126631693599 : Int) * (126631693599 : Int) * (5408670942510540395620801 : Int) = (16035585823751017572801 : Int) * 2325654949151 * 2325654949151 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082F01LogY * q11EdgeS005G032082F01LogY) = N3.frac (16035585823751017572801) (5408670942510540395620801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082F01LogY ^ 2) = (q11EdgeS005G032082F01LogY * q11EdgeS005G032082F01LogY) := pow_two q11EdgeS005G032082F01LogY
  have hBridge8 : (q11EdgeS005G032082F01LogY ^ 2) = N3.frac (16035585823751017572801) (5408670942510540395620801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082F01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G032082F01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G032082F01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G032082F01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5408670942510540395620801 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (16035585823751017572801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5408670942510540395620801 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G032082F01LogY ^ 2) * q11EdgeS005G032082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G032082F01LogY ^ 2) * q11EdgeS005G032082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G032082F01LogY ^ 2) * q11EdgeS005G032082F01LogH6)) = q11EdgeS005G032082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G032082F01LogY ^ 2) 5 0 q11EdgeS005G032082F01LogH6 q11EdgeS005G032082F01LogH5 q11EdgeS005G032082F01LogH6_exact hBridge32
theorem q11EdgeS005G032082F01LogH4_exact : hsum (q11EdgeS005G032082F01LogY ^ 2) 4 2 = q11EdgeS005G032082F01LogH4 := by
  have hBridge1 : q11EdgeS005G032082F01LogY = N3.frac (126631693599) (2325654949151) := by simp only [q11EdgeS005G032082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2325654949151 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2325654949151 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5408670942510540395620801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (126631693599 : Int) * (126631693599 : Int) * (5408670942510540395620801 : Int) = (16035585823751017572801 : Int) * 2325654949151 * 2325654949151 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082F01LogY * q11EdgeS005G032082F01LogY) = N3.frac (16035585823751017572801) (5408670942510540395620801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082F01LogY ^ 2) = (q11EdgeS005G032082F01LogY * q11EdgeS005G032082F01LogY) := pow_two q11EdgeS005G032082F01LogY
  have hBridge8 : (q11EdgeS005G032082F01LogY ^ 2) = N3.frac (16035585823751017572801) (5408670942510540395620801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082F01LogH4 = N3.frac (59639700640029703509984020) (535458423308543499166459299) := by simp only [q11EdgeS005G032082F01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G032082F01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G032082F01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5408670942510540395620801 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (59495380367615944351828811 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (16035585823751017572801 : Int) * (1 : Int) * (59495380367615944351828811 : Int) = (16035585823751017572801 : Int) * 5408670942510540395620801 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G032082F01LogY ^ 2) * q11EdgeS005G032082F01LogH5) = N3.frac (16035585823751017572801) (59495380367615944351828811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (59495380367615944351828811 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (535458423308543499166459299 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 59495380367615944351828811 + (16035585823751017572801 : Int) * 9) * (535458423308543499166459299 : Int) = (59639700640029703509984020 : Int) * 9 * 59495380367615944351828811 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G032082F01LogY ^ 2) * q11EdgeS005G032082F01LogH5)) = N3.frac (59639700640029703509984020) (535458423308543499166459299) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (535458423308543499166459299 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (535458423308543499166459299 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (59639700640029703509984020 : Int) * 535458423308543499166459299 = (59639700640029703509984020 : Int) * 535458423308543499166459299 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G032082F01LogY ^ 2) * q11EdgeS005G032082F01LogH5)) = q11EdgeS005G032082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G032082F01LogY ^ 2) 4 1 q11EdgeS005G032082F01LogH5 q11EdgeS005G032082F01LogH4 q11EdgeS005G032082F01LogH5_exact hBridge32
theorem q11EdgeS005G032082F01LogH3_exact : hsum (q11EdgeS005G032082F01LogY ^ 2) 3 3 = q11EdgeS005G032082F01LogH3 := by
  have hBridge1 : q11EdgeS005G032082F01LogY = N3.frac (126631693599) (2325654949151) := by simp only [q11EdgeS005G032082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2325654949151 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2325654949151 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5408670942510540395620801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (126631693599 : Int) * (126631693599 : Int) * (5408670942510540395620801 : Int) = (16035585823751017572801 : Int) * 2325654949151 * 2325654949151 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082F01LogY * q11EdgeS005G032082F01LogY) = N3.frac (16035585823751017572801) (5408670942510540395620801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082F01LogY ^ 2) = (q11EdgeS005G032082F01LogY * q11EdgeS005G032082F01LogY) := pow_two q11EdgeS005G032082F01LogY
  have hBridge8 : (q11EdgeS005G032082F01LogY ^ 2) = N3.frac (16035585823751017572801) (5408670942510540395620801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082F01LogH3 = N3.frac (322534768648693331464545520691557466043523897862071) (2252536545055555017434827369755709056069160158883277) := by simp only [q11EdgeS005G032082F01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G032082F01LogH4 = N3.frac (59639700640029703509984020) (535458423308543499166459299) := by simp only [q11EdgeS005G032082F01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5408670942510540395620801 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (535458423308543499166459299 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (321790935007936431062118195679387008009880022697611 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (16035585823751017572801 : Int) * (59639700640029703509984020 : Int) * (321790935007936431062118195679387008009880022697611 : Int) = (106261948679557200346760716024351147663410737780 : Int) * 5408670942510540395620801 * 535458423308543499166459299 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G032082F01LogY ^ 2) * q11EdgeS005G032082F01LogH4) = N3.frac (106261948679557200346760716024351147663410737780) (321790935007936431062118195679387008009880022697611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (321790935007936431062118195679387008009880022697611 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2252536545055555017434827369755709056069160158883277 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 321790935007936431062118195679387008009880022697611 + (106261948679557200346760716024351147663410737780 : Int) * 7) * (2252536545055555017434827369755709056069160158883277 : Int) = (322534768648693331464545520691557466043523897862071 : Int) * 7 * 321790935007936431062118195679387008009880022697611 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G032082F01LogY ^ 2) * q11EdgeS005G032082F01LogH4)) = N3.frac (322534768648693331464545520691557466043523897862071) (2252536545055555017434827369755709056069160158883277) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2252536545055555017434827369755709056069160158883277 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2252536545055555017434827369755709056069160158883277 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (322534768648693331464545520691557466043523897862071 : Int) * 2252536545055555017434827369755709056069160158883277 = (322534768648693331464545520691557466043523897862071 : Int) * 2252536545055555017434827369755709056069160158883277 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G032082F01LogY ^ 2) * q11EdgeS005G032082F01LogH4)) = q11EdgeS005G032082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G032082F01LogY ^ 2) 3 2 q11EdgeS005G032082F01LogH4 q11EdgeS005G032082F01LogH3 q11EdgeS005G032082F01LogH4_exact hBridge32
theorem q11EdgeS005G032082F01LogH2_exact : hsum (q11EdgeS005G032082F01LogY ^ 2) 2 4 = q11EdgeS005G032082F01LogH2 := by
  have hBridge1 : q11EdgeS005G032082F01LogY = N3.frac (126631693599) (2325654949151) := by simp only [q11EdgeS005G032082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2325654949151 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2325654949151 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5408670942510540395620801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (126631693599 : Int) * (126631693599 : Int) * (5408670942510540395620801 : Int) = (16035585823751017572801 : Int) * 2325654949151 * 2325654949151 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082F01LogY * q11EdgeS005G032082F01LogY) = N3.frac (16035585823751017572801) (5408670942510540395620801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082F01LogY ^ 2) = (q11EdgeS005G032082F01LogY * q11EdgeS005G032082F01LogY) := pow_two q11EdgeS005G032082F01LogY
  have hBridge8 : (q11EdgeS005G032082F01LogY ^ 2) = N3.frac (16035585823751017572801) (5408670942510540395620801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082F01LogH2 = N3.frac (12209089128004114102008039367412417420647032744301619307345338915246807899232) (60916144790925325486725147344182177363289821573292117960941278471346561224385) := by simp only [q11EdgeS005G032082F01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G032082F01LogH3 = N3.frac (322534768648693331464545520691557466043523897862071) (2252536545055555017434827369755709056069160158883277) := by simp only [q11EdgeS005G032082F01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5408670942510540395620801 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2252536545055555017434827369755709056069160158883277 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (12183228958185065097345029468836435472657964314658423592188255694269312244877 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (16035585823751017572801 : Int) * (322534768648693331464545520691557466043523897862071 : Int) * (12183228958185065097345029468836435472657964314658423592188255694269312244877 : Int) = (5172033963809800932601979715196389597813685928639143031416644195499130871 : Int) * 5408670942510540395620801 * 2252536545055555017434827369755709056069160158883277 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G032082F01LogY ^ 2) * q11EdgeS005G032082F01LogH3) = N3.frac (5172033963809800932601979715196389597813685928639143031416644195499130871) (12183228958185065097345029468836435472657964314658423592188255694269312244877) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (12183228958185065097345029468836435472657964314658423592188255694269312244877 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (60916144790925325486725147344182177363289821573292117960941278471346561224385 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 12183228958185065097345029468836435472657964314658423592188255694269312244877 + (5172033963809800932601979715196389597813685928639143031416644195499130871 : Int) * 5) * (60916144790925325486725147344182177363289821573292117960941278471346561224385 : Int) = (12209089128004114102008039367412417420647032744301619307345338915246807899232 : Int) * 5 * 12183228958185065097345029468836435472657964314658423592188255694269312244877 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G032082F01LogY ^ 2) * q11EdgeS005G032082F01LogH3)) = N3.frac (12209089128004114102008039367412417420647032744301619307345338915246807899232) (60916144790925325486725147344182177363289821573292117960941278471346561224385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (60916144790925325486725147344182177363289821573292117960941278471346561224385 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (60916144790925325486725147344182177363289821573292117960941278471346561224385 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (12209089128004114102008039367412417420647032744301619307345338915246807899232 : Int) * 60916144790925325486725147344182177363289821573292117960941278471346561224385 = (12209089128004114102008039367412417420647032744301619307345338915246807899232 : Int) * 60916144790925325486725147344182177363289821573292117960941278471346561224385 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G032082F01LogY ^ 2) * q11EdgeS005G032082F01LogH3)) = q11EdgeS005G032082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G032082F01LogY ^ 2) 2 3 q11EdgeS005G032082F01LogH3 q11EdgeS005G032082F01LogH2 q11EdgeS005G032082F01LogH3_exact hBridge32
theorem q11EdgeS005G032082F01LogH1_exact : hsum (q11EdgeS005G032082F01LogY ^ 2) 1 5 = q11EdgeS005G032082F01LogH1 := by
  have hBridge1 : q11EdgeS005G032082F01LogY = N3.frac (126631693599) (2325654949151) := by simp only [q11EdgeS005G032082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2325654949151 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2325654949151 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5408670942510540395620801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (126631693599 : Int) * (126631693599 : Int) * (5408670942510540395620801 : Int) = (16035585823751017572801 : Int) * 2325654949151 * 2325654949151 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082F01LogY * q11EdgeS005G032082F01LogY) = N3.frac (16035585823751017572801) (5408670942510540395620801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082F01LogY ^ 2) = (q11EdgeS005G032082F01LogY * q11EdgeS005G032082F01LogY) := pow_two q11EdgeS005G032082F01LogY
  have hBridge8 : (q11EdgeS005G032082F01LogY ^ 2) = N3.frac (16035585823751017572801) (5408670942510540395620801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082F01LogH1 = N3.frac (330062721950068432247783900530841682775424029592105711630261282219000755290464942865474459078030398881) (988426146781327877739585968618982217284396790341778456763385443138967600932375002459048854260203297155) := by simp only [q11EdgeS005G032082F01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G032082F01LogH2 = N3.frac (12209089128004114102008039367412417420647032744301619307345338915246807899232) (60916144790925325486725147344182177363289821573292117960941278471346561224385) := by simp only [q11EdgeS005G032082F01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5408670942510540395620801 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (60916144790925325486725147344182177363289821573292117960941278471346561224385 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (329475382260442625913195322872994072428132263447259485587795147712989200310791667486349618086734432385 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (16035585823751017572801 : Int) * (12209089128004114102008039367412417420647032744301619307345338915246807899232 : Int) * (329475382260442625913195322872994072428132263447259485587795147712989200310791667486349618086734432385 : Int) = (195779896541935444862859219282536782430588714948742014155378168670518326557758459708280330431988832 : Int) * 5408670942510540395620801 * 60916144790925325486725147344182177363289821573292117960941278471346561224385 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G032082F01LogY ^ 2) * q11EdgeS005G032082F01LogH2) = N3.frac (195779896541935444862859219282536782430588714948742014155378168670518326557758459708280330431988832) (329475382260442625913195322872994072428132263447259485587795147712989200310791667486349618086734432385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (329475382260442625913195322872994072428132263447259485587795147712989200310791667486349618086734432385 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (988426146781327877739585968618982217284396790341778456763385443138967600932375002459048854260203297155 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 329475382260442625913195322872994072428132263447259485587795147712989200310791667486349618086734432385 + (195779896541935444862859219282536782430588714948742014155378168670518326557758459708280330431988832 : Int) * 3) * (988426146781327877739585968618982217284396790341778456763385443138967600932375002459048854260203297155 : Int) = (330062721950068432247783900530841682775424029592105711630261282219000755290464942865474459078030398881 : Int) * 3 * 329475382260442625913195322872994072428132263447259485587795147712989200310791667486349618086734432385 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G032082F01LogY ^ 2) * q11EdgeS005G032082F01LogH2)) = N3.frac (330062721950068432247783900530841682775424029592105711630261282219000755290464942865474459078030398881) (988426146781327877739585968618982217284396790341778456763385443138967600932375002459048854260203297155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (988426146781327877739585968618982217284396790341778456763385443138967600932375002459048854260203297155 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (988426146781327877739585968618982217284396790341778456763385443138967600932375002459048854260203297155 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (330062721950068432247783900530841682775424029592105711630261282219000755290464942865474459078030398881 : Int) * 988426146781327877739585968618982217284396790341778456763385443138967600932375002459048854260203297155 = (330062721950068432247783900530841682775424029592105711630261282219000755290464942865474459078030398881 : Int) * 988426146781327877739585968618982217284396790341778456763385443138967600932375002459048854260203297155 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G032082F01LogY ^ 2) * q11EdgeS005G032082F01LogH2)) = q11EdgeS005G032082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G032082F01LogY ^ 2) 1 4 q11EdgeS005G032082F01LogH2 q11EdgeS005G032082F01LogH1 q11EdgeS005G032082F01LogH2_exact hBridge32
theorem q11EdgeS005G032082F01LogH0_exact : hsum (q11EdgeS005G032082F01LogY ^ 2) 0 6 = q11EdgeS005G032082F01LogH0 := by
  have hBridge1 : q11EdgeS005G032082F01LogY = N3.frac (126631693599) (2325654949151) := by simp only [q11EdgeS005G032082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2325654949151 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2325654949151 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5408670942510540395620801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (126631693599 : Int) * (126631693599 : Int) * (5408670942510540395620801 : Int) = (16035585823751017572801 : Int) * 2325654949151 * 2325654949151 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082F01LogY * q11EdgeS005G032082F01LogY) = N3.frac (16035585823751017572801) (5408670942510540395620801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082F01LogY ^ 2) = (q11EdgeS005G032082F01LogY * q11EdgeS005G032082F01LogY) := pow_two q11EdgeS005G032082F01LogY
  have hBridge8 : (q11EdgeS005G032082F01LogY ^ 2) = N3.frac (16035585823751017572801) (5408670942510540395620801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082F01LogH0 = N3.frac (1783788176006292529231551252177370210889603818177469410677978054691839647538216473365740449546277485099966873782632948596185612) (1782023926304608798841436775084696014541550854844875977282640262003654321485657929401922470221847529204907127297801514434040385) := by simp only [q11EdgeS005G032082F01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G032082F01LogH1 = N3.frac (330062721950068432247783900530841682775424029592105711630261282219000755290464942865474459078030398881) (988426146781327877739585968618982217284396790341778456763385443138967600932375002459048854260203297155) := by simp only [q11EdgeS005G032082F01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5408670942510540395620801 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (988426146781327877739585968618982217284396790341778456763385443138967600932375002459048854260203297155 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1782023926304608798841436775084696014541550854844875977282640262003654321485657929401922470221847529204907127297801514434040385 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (16035585823751017572801 : Int) * (330062721950068432247783900530841682775424029592105711630261282219000755290464942865474459078030398881 : Int) * (1782023926304608798841436775084696014541550854844875977282640262003654321485657929401922470221847529204907127297801514434040385 : Int) = (1764249701683730390114477092674196348052963332593433395337792688185326052558543963817979324429955895059746484831434162145227 : Int) * 5408670942510540395620801 * 988426146781327877739585968618982217284396790341778456763385443138967600932375002459048854260203297155 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G032082F01LogY ^ 2) * q11EdgeS005G032082F01LogH1) = N3.frac (1764249701683730390114477092674196348052963332593433395337792688185326052558543963817979324429955895059746484831434162145227) (1782023926304608798841436775084696014541550854844875977282640262003654321485657929401922470221847529204907127297801514434040385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1782023926304608798841436775084696014541550854844875977282640262003654321485657929401922470221847529204907127297801514434040385 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1782023926304608798841436775084696014541550854844875977282640262003654321485657929401922470221847529204907127297801514434040385 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1782023926304608798841436775084696014541550854844875977282640262003654321485657929401922470221847529204907127297801514434040385 + (1764249701683730390114477092674196348052963332593433395337792688185326052558543963817979324429955895059746484831434162145227 : Int) * 1) * (1782023926304608798841436775084696014541550854844875977282640262003654321485657929401922470221847529204907127297801514434040385 : Int) = (1783788176006292529231551252177370210889603818177469410677978054691839647538216473365740449546277485099966873782632948596185612 : Int) * 1 * 1782023926304608798841436775084696014541550854844875977282640262003654321485657929401922470221847529204907127297801514434040385 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G032082F01LogY ^ 2) * q11EdgeS005G032082F01LogH1)) = N3.frac (1783788176006292529231551252177370210889603818177469410677978054691839647538216473365740449546277485099966873782632948596185612) (1782023926304608798841436775084696014541550854844875977282640262003654321485657929401922470221847529204907127297801514434040385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1782023926304608798841436775084696014541550854844875977282640262003654321485657929401922470221847529204907127297801514434040385 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1782023926304608798841436775084696014541550854844875977282640262003654321485657929401922470221847529204907127297801514434040385 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1783788176006292529231551252177370210889603818177469410677978054691839647538216473365740449546277485099966873782632948596185612 : Int) * 1782023926304608798841436775084696014541550854844875977282640262003654321485657929401922470221847529204907127297801514434040385 = (1783788176006292529231551252177370210889603818177469410677978054691839647538216473365740449546277485099966873782632948596185612 : Int) * 1782023926304608798841436775084696014541550854844875977282640262003654321485657929401922470221847529204907127297801514434040385 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G032082F01LogY ^ 2) * q11EdgeS005G032082F01LogH1)) = q11EdgeS005G032082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G032082F01LogY ^ 2) 0 5 q11EdgeS005G032082F01LogH1 q11EdgeS005G032082F01LogH0 q11EdgeS005G032082F01LogH1_exact hBridge32
theorem q11EdgeS005G032082F01LogP0_exact : (q11EdgeS005G032082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G032082F01LogP0 := by
  have hBridge1 : q11EdgeS005G032082F01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G032082F01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G032082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G032082F01LogP1_exact : (q11EdgeS005G032082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G032082F01LogP1 := by
  have hBridge1 : q11EdgeS005G032082F01LogP1 = N3.frac (16035585823751017572801) (5408670942510540395620801) := by simp only [q11EdgeS005G032082F01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082F01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G032082F01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082F01LogY = N3.frac (126631693599) (2325654949151) := by simp only [q11EdgeS005G032082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2325654949151 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2325654949151 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5408670942510540395620801 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (126631693599 : Int) * (126631693599 : Int) * (5408670942510540395620801 : Int) = (16035585823751017572801 : Int) * 2325654949151 * 2325654949151 := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082F01LogY * q11EdgeS005G032082F01LogY) = N3.frac (16035585823751017572801) (5408670942510540395620801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082F01LogY ^ 2) = (q11EdgeS005G032082F01LogY * q11EdgeS005G032082F01LogY) := pow_two q11EdgeS005G032082F01LogY
  have hBridge10 : (q11EdgeS005G032082F01LogY ^ 2) = N3.frac (16035585823751017572801) (5408670942510540395620801) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5408670942510540395620801 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5408670942510540395620801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (16035585823751017572801 : Int) * (5408670942510540395620801 : Int) = (16035585823751017572801 : Int) * 1 * 5408670942510540395620801 := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082F01LogP0 * (q11EdgeS005G032082F01LogY ^ 2)) = N3.frac (16035585823751017572801) (5408670942510540395620801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5408670942510540395620801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5408670942510540395620801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (16035585823751017572801 : Int) * 5408670942510540395620801 = (16035585823751017572801 : Int) * 5408670942510540395620801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G032082F01LogP0 * (q11EdgeS005G032082F01LogY ^ 2)) = q11EdgeS005G032082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082F01LogY ^ 2) 0 q11EdgeS005G032082F01LogP0 q11EdgeS005G032082F01LogP1 q11EdgeS005G032082F01LogP0_exact hBridge19
theorem q11EdgeS005G032082F01LogP2_exact : (q11EdgeS005G032082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G032082F01LogP2 := by
  have hBridge1 : q11EdgeS005G032082F01LogP2 = N3.frac (257140012710884600816027199395101905334985601) (29253721364357857369283472334489728000898183881601) := by simp only [q11EdgeS005G032082F01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082F01LogP1 = N3.frac (16035585823751017572801) (5408670942510540395620801) := by simp only [q11EdgeS005G032082F01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082F01LogY = N3.frac (126631693599) (2325654949151) := by simp only [q11EdgeS005G032082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2325654949151 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2325654949151 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5408670942510540395620801 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (126631693599 : Int) * (126631693599 : Int) * (5408670942510540395620801 : Int) = (16035585823751017572801 : Int) * 2325654949151 * 2325654949151 := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082F01LogY * q11EdgeS005G032082F01LogY) = N3.frac (16035585823751017572801) (5408670942510540395620801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082F01LogY ^ 2) = (q11EdgeS005G032082F01LogY * q11EdgeS005G032082F01LogY) := pow_two q11EdgeS005G032082F01LogY
  have hBridge10 : (q11EdgeS005G032082F01LogY ^ 2) = N3.frac (16035585823751017572801) (5408670942510540395620801) := hBridge9.trans hBridge8
  have hInt11 : (5408670942510540395620801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5408670942510540395620801 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (29253721364357857369283472334489728000898183881601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (16035585823751017572801 : Int) * (16035585823751017572801 : Int) * (29253721364357857369283472334489728000898183881601 : Int) = (257140012710884600816027199395101905334985601 : Int) * 5408670942510540395620801 * 5408670942510540395620801 := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082F01LogP1 * (q11EdgeS005G032082F01LogY ^ 2)) = N3.frac (257140012710884600816027199395101905334985601) (29253721364357857369283472334489728000898183881601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (29253721364357857369283472334489728000898183881601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (29253721364357857369283472334489728000898183881601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (257140012710884600816027199395101905334985601 : Int) * 29253721364357857369283472334489728000898183881601 = (257140012710884600816027199395101905334985601 : Int) * 29253721364357857369283472334489728000898183881601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G032082F01LogP1 * (q11EdgeS005G032082F01LogY ^ 2)) = q11EdgeS005G032082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082F01LogY ^ 2) 1 q11EdgeS005G032082F01LogP1 q11EdgeS005G032082F01LogP2 q11EdgeS005G032082F01LogP1_exact hBridge19
theorem q11EdgeS005G032082F01LogP3_exact : (q11EdgeS005G032082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G032082F01LogP3 := by
  have hBridge1 : q11EdgeS005G032082F01LogP3 = N3.frac (4123390742545817570850646830860950820059290257657465981891304238401) (158223752703702144121364019075797863281272263826732773924522801224276782401) := by simp only [q11EdgeS005G032082F01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082F01LogP2 = N3.frac (257140012710884600816027199395101905334985601) (29253721364357857369283472334489728000898183881601) := by simp only [q11EdgeS005G032082F01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082F01LogY = N3.frac (126631693599) (2325654949151) := by simp only [q11EdgeS005G032082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2325654949151 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2325654949151 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5408670942510540395620801 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (126631693599 : Int) * (126631693599 : Int) * (5408670942510540395620801 : Int) = (16035585823751017572801 : Int) * 2325654949151 * 2325654949151 := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082F01LogY * q11EdgeS005G032082F01LogY) = N3.frac (16035585823751017572801) (5408670942510540395620801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082F01LogY ^ 2) = (q11EdgeS005G032082F01LogY * q11EdgeS005G032082F01LogY) := pow_two q11EdgeS005G032082F01LogY
  have hBridge10 : (q11EdgeS005G032082F01LogY ^ 2) = N3.frac (16035585823751017572801) (5408670942510540395620801) := hBridge9.trans hBridge8
  have hInt11 : (29253721364357857369283472334489728000898183881601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5408670942510540395620801 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (158223752703702144121364019075797863281272263826732773924522801224276782401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (257140012710884600816027199395101905334985601 : Int) * (16035585823751017572801 : Int) * (158223752703702144121364019075797863281272263826732773924522801224276782401 : Int) = (4123390742545817570850646830860950820059290257657465981891304238401 : Int) * 29253721364357857369283472334489728000898183881601 * 5408670942510540395620801 := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082F01LogP2 * (q11EdgeS005G032082F01LogY ^ 2)) = N3.frac (4123390742545817570850646830860950820059290257657465981891304238401) (158223752703702144121364019075797863281272263826732773924522801224276782401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (158223752703702144121364019075797863281272263826732773924522801224276782401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (158223752703702144121364019075797863281272263826732773924522801224276782401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4123390742545817570850646830860950820059290257657465981891304238401 : Int) * 158223752703702144121364019075797863281272263826732773924522801224276782401 = (4123390742545817570850646830860950820059290257657465981891304238401 : Int) * 158223752703702144121364019075797863281272263826732773924522801224276782401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G032082F01LogP2 * (q11EdgeS005G032082F01LogY ^ 2)) = q11EdgeS005G032082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082F01LogY ^ 2) 2 q11EdgeS005G032082F01LogP2 q11EdgeS005G032082F01LogP3 q11EdgeS005G032082F01LogP2_exact hBridge19
theorem q11EdgeS005G032082F01LogP4_exact : (q11EdgeS005G032082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G032082F01LogP4 := by
  have hBridge1 : q11EdgeS005G032082F01LogP4 = N3.frac (66120986136953894074253803366928132486237032941146037361537628978059121317555162877331201) (855780213663487340034273565903880707605538346616258404124143240812958961846212123341167839186323201) := by simp only [q11EdgeS005G032082F01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082F01LogP3 = N3.frac (4123390742545817570850646830860950820059290257657465981891304238401) (158223752703702144121364019075797863281272263826732773924522801224276782401) := by simp only [q11EdgeS005G032082F01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082F01LogY = N3.frac (126631693599) (2325654949151) := by simp only [q11EdgeS005G032082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2325654949151 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2325654949151 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5408670942510540395620801 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (126631693599 : Int) * (126631693599 : Int) * (5408670942510540395620801 : Int) = (16035585823751017572801 : Int) * 2325654949151 * 2325654949151 := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082F01LogY * q11EdgeS005G032082F01LogY) = N3.frac (16035585823751017572801) (5408670942510540395620801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082F01LogY ^ 2) = (q11EdgeS005G032082F01LogY * q11EdgeS005G032082F01LogY) := pow_two q11EdgeS005G032082F01LogY
  have hBridge10 : (q11EdgeS005G032082F01LogY ^ 2) = N3.frac (16035585823751017572801) (5408670942510540395620801) := hBridge9.trans hBridge8
  have hInt11 : (158223752703702144121364019075797863281272263826732773924522801224276782401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5408670942510540395620801 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (855780213663487340034273565903880707605538346616258404124143240812958961846212123341167839186323201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4123390742545817570850646830860950820059290257657465981891304238401 : Int) * (16035585823751017572801 : Int) * (855780213663487340034273565903880707605538346616258404124143240812958961846212123341167839186323201 : Int) = (66120986136953894074253803366928132486237032941146037361537628978059121317555162877331201 : Int) * 158223752703702144121364019075797863281272263826732773924522801224276782401 * 5408670942510540395620801 := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082F01LogP3 * (q11EdgeS005G032082F01LogY ^ 2)) = N3.frac (66120986136953894074253803366928132486237032941146037361537628978059121317555162877331201) (855780213663487340034273565903880707605538346616258404124143240812958961846212123341167839186323201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (855780213663487340034273565903880707605538346616258404124143240812958961846212123341167839186323201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (855780213663487340034273565903880707605538346616258404124143240812958961846212123341167839186323201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (66120986136953894074253803366928132486237032941146037361537628978059121317555162877331201 : Int) * 855780213663487340034273565903880707605538346616258404124143240812958961846212123341167839186323201 = (66120986136953894074253803366928132486237032941146037361537628978059121317555162877331201 : Int) * 855780213663487340034273565903880707605538346616258404124143240812958961846212123341167839186323201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G032082F01LogP3 * (q11EdgeS005G032082F01LogY ^ 2)) = q11EdgeS005G032082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082F01LogY ^ 2) 3 q11EdgeS005G032082F01LogP3 q11EdgeS005G032082F01LogP4 q11EdgeS005G032082F01LogP3_exact hBridge19
theorem q11EdgeS005G032082F01LogP5_exact : (q11EdgeS005G032082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G032082F01LogP5 := by
  have hBridge1 : q11EdgeS005G032082F01LogP5 = N3.frac (1060288747950175422741531681473833776626041395703842884104720507984140076083955094231977170406722920879606264001) (4628633574817165711276459156064145492315716506090586953980883797412089146715994621823175247329474101830927603370913024504001) := by simp only [q11EdgeS005G032082F01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082F01LogP4 = N3.frac (66120986136953894074253803366928132486237032941146037361537628978059121317555162877331201) (855780213663487340034273565903880707605538346616258404124143240812958961846212123341167839186323201) := by simp only [q11EdgeS005G032082F01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082F01LogY = N3.frac (126631693599) (2325654949151) := by simp only [q11EdgeS005G032082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2325654949151 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2325654949151 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5408670942510540395620801 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (126631693599 : Int) * (126631693599 : Int) * (5408670942510540395620801 : Int) = (16035585823751017572801 : Int) * 2325654949151 * 2325654949151 := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082F01LogY * q11EdgeS005G032082F01LogY) = N3.frac (16035585823751017572801) (5408670942510540395620801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082F01LogY ^ 2) = (q11EdgeS005G032082F01LogY * q11EdgeS005G032082F01LogY) := pow_two q11EdgeS005G032082F01LogY
  have hBridge10 : (q11EdgeS005G032082F01LogY ^ 2) = N3.frac (16035585823751017572801) (5408670942510540395620801) := hBridge9.trans hBridge8
  have hInt11 : (855780213663487340034273565903880707605538346616258404124143240812958961846212123341167839186323201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5408670942510540395620801 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4628633574817165711276459156064145492315716506090586953980883797412089146715994621823175247329474101830927603370913024504001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (66120986136953894074253803366928132486237032941146037361537628978059121317555162877331201 : Int) * (16035585823751017572801 : Int) * (4628633574817165711276459156064145492315716506090586953980883797412089146715994621823175247329474101830927603370913024504001 : Int) = (1060288747950175422741531681473833776626041395703842884104720507984140076083955094231977170406722920879606264001 : Int) * 855780213663487340034273565903880707605538346616258404124143240812958961846212123341167839186323201 * 5408670942510540395620801 := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082F01LogP4 * (q11EdgeS005G032082F01LogY ^ 2)) = N3.frac (1060288747950175422741531681473833776626041395703842884104720507984140076083955094231977170406722920879606264001) (4628633574817165711276459156064145492315716506090586953980883797412089146715994621823175247329474101830927603370913024504001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4628633574817165711276459156064145492315716506090586953980883797412089146715994621823175247329474101830927603370913024504001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4628633574817165711276459156064145492315716506090586953980883797412089146715994621823175247329474101830927603370913024504001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1060288747950175422741531681473833776626041395703842884104720507984140076083955094231977170406722920879606264001 : Int) * 4628633574817165711276459156064145492315716506090586953980883797412089146715994621823175247329474101830927603370913024504001 = (1060288747950175422741531681473833776626041395703842884104720507984140076083955094231977170406722920879606264001 : Int) * 4628633574817165711276459156064145492315716506090586953980883797412089146715994621823175247329474101830927603370913024504001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G032082F01LogP4 * (q11EdgeS005G032082F01LogY ^ 2)) = q11EdgeS005G032082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082F01LogY ^ 2) 4 q11EdgeS005G032082F01LogP4 q11EdgeS005G032082F01LogP5 q11EdgeS005G032082F01LogP4_exact hBridge19
theorem q11EdgeS005G032082F01LogP6_exact : (q11EdgeS005G032082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G032082F01LogP6 := by
  have hBridge1 : q11EdgeS005G032082F01LogP6 = N3.frac (17002351215712548801230889234816669874520621078873496875019538697056417652710748288178685611004079943704265910847965918153586643036801) (25034755919642291561850624552949597514812792761930036633223294710506171075354529450740106223818505362862748545066375377376255125580125526145503324801) := by simp only [q11EdgeS005G032082F01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082F01LogP5 = N3.frac (1060288747950175422741531681473833776626041395703842884104720507984140076083955094231977170406722920879606264001) (4628633574817165711276459156064145492315716506090586953980883797412089146715994621823175247329474101830927603370913024504001) := by simp only [q11EdgeS005G032082F01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082F01LogY = N3.frac (126631693599) (2325654949151) := by simp only [q11EdgeS005G032082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2325654949151 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2325654949151 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5408670942510540395620801 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (126631693599 : Int) * (126631693599 : Int) * (5408670942510540395620801 : Int) = (16035585823751017572801 : Int) * 2325654949151 * 2325654949151 := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082F01LogY * q11EdgeS005G032082F01LogY) = N3.frac (16035585823751017572801) (5408670942510540395620801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082F01LogY ^ 2) = (q11EdgeS005G032082F01LogY * q11EdgeS005G032082F01LogY) := pow_two q11EdgeS005G032082F01LogY
  have hBridge10 : (q11EdgeS005G032082F01LogY ^ 2) = N3.frac (16035585823751017572801) (5408670942510540395620801) := hBridge9.trans hBridge8
  have hInt11 : (4628633574817165711276459156064145492315716506090586953980883797412089146715994621823175247329474101830927603370913024504001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5408670942510540395620801 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (25034755919642291561850624552949597514812792761930036633223294710506171075354529450740106223818505362862748545066375377376255125580125526145503324801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1060288747950175422741531681473833776626041395703842884104720507984140076083955094231977170406722920879606264001 : Int) * (16035585823751017572801 : Int) * (25034755919642291561850624552949597514812792761930036633223294710506171075354529450740106223818505362862748545066375377376255125580125526145503324801 : Int) = (17002351215712548801230889234816669874520621078873496875019538697056417652710748288178685611004079943704265910847965918153586643036801 : Int) * 4628633574817165711276459156064145492315716506090586953980883797412089146715994621823175247329474101830927603370913024504001 * 5408670942510540395620801 := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082F01LogP5 * (q11EdgeS005G032082F01LogY ^ 2)) = N3.frac (17002351215712548801230889234816669874520621078873496875019538697056417652710748288178685611004079943704265910847965918153586643036801) (25034755919642291561850624552949597514812792761930036633223294710506171075354529450740106223818505362862748545066375377376255125580125526145503324801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (25034755919642291561850624552949597514812792761930036633223294710506171075354529450740106223818505362862748545066375377376255125580125526145503324801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (25034755919642291561850624552949597514812792761930036633223294710506171075354529450740106223818505362862748545066375377376255125580125526145503324801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (17002351215712548801230889234816669874520621078873496875019538697056417652710748288178685611004079943704265910847965918153586643036801 : Int) * 25034755919642291561850624552949597514812792761930036633223294710506171075354529450740106223818505362862748545066375377376255125580125526145503324801 = (17002351215712548801230889234816669874520621078873496875019538697056417652710748288178685611004079943704265910847965918153586643036801 : Int) * 25034755919642291561850624552949597514812792761930036633223294710506171075354529450740106223818505362862748545066375377376255125580125526145503324801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G032082F01LogP5 * (q11EdgeS005G032082F01LogY ^ 2)) = q11EdgeS005G032082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082F01LogY ^ 2) 5 q11EdgeS005G032082F01LogP5 q11EdgeS005G032082F01LogP6 q11EdgeS005G032082F01LogP5_exact hBridge19
def q11EdgeS005G032082F01LogPositive : QI := ⟨((440989268447 : Rat) / 549755813888), ((13780914639 : Rat) / 17179869184)⟩
theorem q11EdgeS005G032082F01LogPositive_exact : logPos q11EdgeS005G032082F01LogArgument q11EdgeS005G032082F01LogK = q11EdgeS005G032082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G032082F01LogArgument q11EdgeS005G032082F01LogK q11EdgeS005G032082F01LogDown q11EdgeS005G032082F01LogUp q11EdgeS005G032082F01LogY q11EdgeS005G032082F01LogH0 q11EdgeS005G032082F01LogP6 q11EdgeS005G032082F01LogPositive
    q11EdgeS005G032082F01LogDown_exact q11EdgeS005G032082F01LogUp_exact q11EdgeS005G032082F01LogY_exact q11EdgeS005G032082F01LogH0_exact q11EdgeS005G032082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082F01LogDown = N3.frac (1226143321375) (1099511627776) := by simp only [q11EdgeS005G032082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G032082F01LogUp = N3.frac (38316978793) (34359738368) := by simp only [q11EdgeS005G032082F01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G032082F01LogY = N3.frac (126631693599) (2325654949151) := by simp only [q11EdgeS005G032082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G032082F01LogH0 = N3.frac (1783788176006292529231551252177370210889603818177469410677978054691839647538216473365740449546277485099966873782632948596185612) (1782023926304608798841436775084696014541550854844875977282640262003654321485657929401922470221847529204907127297801514434040385) := by simp only [q11EdgeS005G032082F01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G032082F01LogP6 = N3.frac (17002351215712548801230889234816669874520621078873496875019538697056417652710748288178685611004079943704265910847965918153586643036801) (25034755919642291561850624552949597514812792761930036633223294710506171075354529450740106223818505362862748545066375377376255125580125526145503324801) := by simp only [q11EdgeS005G032082F01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1226143321375 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G032082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2325654949151 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2325654949151 ≤ (126631693599 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G032082F01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2325654949151 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1782023926304608798841436775084696014541550854844875977282640262003654321485657929401922470221847529204907127297801514434040385 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4144372763715810347406528830871380133416922809900940622940160169685134008410909198579007950325435127222313272595446065085188984120655463135 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (126631693599 : Int) * (1783788176006292529231551252177370210889603818177469410677978054691839647538216473365740449546277485099966873782632948596185612 : Int) * (4144372763715810347406528830871380133416922809900940622940160169685134008410909198579007950325435127222313272595446065085188984120655463135 : Int) = (225884117749547919057612549089189526146962323917949813018168815878583102612699583098184788870704729064211293045892281674114093598916297588 : Int) * 2325654949151 * 1782023926304608798841436775084696014541550854844875977282640262003654321485657929401922470221847529204907127297801514434040385 := by decide +kernel
  have hBridge21 : (q11EdgeS005G032082F01LogY * q11EdgeS005G032082F01LogH0) = N3.frac (225884117749547919057612549089189526146962323917949813018168815878583102612699583098184788870704729064211293045892281674114093598916297588) (4144372763715810347406528830871380133416922809900940622940160169685134008410909198579007950325435127222313272595446065085188984120655463135) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (4144372763715810347406528830871380133416922809900940622940160169685134008410909198579007950325435127222313272595446065085188984120655463135 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (4144372763715810347406528830871380133416922809900940622940160169685134008410909198579007950325435127222313272595446065085188984120655463135 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (225884117749547919057612549089189526146962323917949813018168815878583102612699583098184788870704729064211293045892281674114093598916297588 : Int) * (4144372763715810347406528830871380133416922809900940622940160169685134008410909198579007950325435127222313272595446065085188984120655463135 : Int) = (451768235499095838115225098178379052293924647835899626036337631757166205225399166196369577741409458128422586091784563348228187197832595176 : Int) * 1 * 4144372763715810347406528830871380133416922809900940622940160169685134008410909198579007950325435127222313272595446065085188984120655463135 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G032082F01LogY * q11EdgeS005G032082F01LogH0)) = N3.frac (451768235499095838115225098178379052293924647835899626036337631757166205225399166196369577741409458128422586091784563348228187197832595176) (4144372763715810347406528830871380133416922809900940622940160169685134008410909198579007950325435127222313272595446065085188984120655463135) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2325654949151 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (25034755919642291561850624552949597514812792761930036633223294710506171075354529450740106223818505362862748545066375377376255125580125526145503324801 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (58222204005303389824384830616147588315377861520030700194858488697190916557725345179058513699270964714721386271368440460191853049875849949884117655867371092193951 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (126631693599 : Int) * (17002351215712548801230889234816669874520621078873496875019538697056417652710748288178685611004079943704265910847965918153586643036801 : Int) * (58222204005303389824384830616147588315377861520030700194858488697190916557725345179058513699270964714721386271368440460191853049875849949884117655867371092193951 : Int) = (2153036529610696634256804719637612102487829065467089468359158221423971963414642269002657070055218754170059769891720270420019695603935171113136799 : Int) * 2325654949151 * 25034755919642291561850624552949597514812792761930036633223294710506171075354529450740106223818505362862748545066375377376255125580125526145503324801 := by decide +kernel
  have hBridge31 : (q11EdgeS005G032082F01LogY * q11EdgeS005G032082F01LogP6) = N3.frac (2153036529610696634256804719637612102487829065467089468359158221423971963414642269002657070055218754170059769891720270420019695603935171113136799) (58222204005303389824384830616147588315377861520030700194858488697190916557725345179058513699270964714721386271368440460191853049875849949884117655867371092193951) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2325654949151 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2325654949151 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (5408670942510540395620801 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (126631693599 : Int) * (126631693599 : Int) * (5408670942510540395620801 : Int) = (16035585823751017572801 : Int) * 2325654949151 * 2325654949151 := by decide +kernel
  have hBridge36 : (q11EdgeS005G032082F01LogY * q11EdgeS005G032082F01LogY) = N3.frac (16035585823751017572801) (5408670942510540395620801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G032082F01LogY ^ 2) = (q11EdgeS005G032082F01LogY * q11EdgeS005G032082F01LogY) := pow_two q11EdgeS005G032082F01LogY
  have hBridge38 : (q11EdgeS005G032082F01LogY ^ 2) = N3.frac (16035585823751017572801) (5408670942510540395620801) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (5408670942510540395620801 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (5408670942510540395620801 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 5408670942510540395620801 - (16035585823751017572801 : Int) * 1) * (5408670942510540395620801 : Int) = (5392635356686789378048000 : Int) * 1 * 5408670942510540395620801 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G032082F01LogY ^ 2)) = N3.frac (5392635356686789378048000) (5408670942510540395620801) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (58222204005303389824384830616147588315377861520030700194858488697190916557725345179058513699270964714721386271368440460191853049875849949884117655867371092193951 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (5408670942510540395620801 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (58049587264684737684172837736389614393633326693785638801593932338353930715361625064911285095169641996717551937990266549306777021994169067369146791627480629248000 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5392635356686789378048000 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (2153036529610696634256804719637612102487829065467089468359158221423971963414642269002657070055218754170059769891720270420019695603935171113136799 : Int) * 5408670942510540395620801 * (58049587264684737684172837736389614393633326693785638801593932338353930715361625064911285095169641996717551937990266549306777021994169067369146791627480629248000 : Int) = (2153036529610696634256804719637612102487829065467089468359158221423971963414642269002657070055218754170059769891720270420019695603935171113136799 : Int) * 58222204005303389824384830616147588315377861520030700194858488697190916557725345179058513699270964714721386271368440460191853049875849949884117655867371092193951 * (5392635356686789378048000 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G032082F01LogY * q11EdgeS005G032082F01LogP6) / ((1 : Rat) - (q11EdgeS005G032082F01LogY ^ 2))) = N3.frac (2153036529610696634256804719637612102487829065467089468359158221423971963414642269002657070055218754170059769891720270420019695603935171113136799) (58049587264684737684172837736389614393633326693785638801593932338353930715361625064911285095169641996717551937990266549306777021994169067369146791627480629248000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (58049587264684737684172837736389614393633326693785638801593932338353930715361625064911285095169641996717551937990266549306777021994169067369146791627480629248000 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (29024793632342368842086418868194807196816663346892819400796966169176965357680812532455642547584820998358775968995133274653388510997084533684573395813740314624000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (2153036529610696634256804719637612102487829065467089468359158221423971963414642269002657070055218754170059769891720270420019695603935171113136799 : Int) * (29024793632342368842086418868194807196816663346892819400796966169176965357680812532455642547584820998358775968995133274653388510997084533684573395813740314624000 : Int) = (2153036529610696634256804719637612102487829065467089468359158221423971963414642269002657070055218754170059769891720270420019695603935171113136799 : Int) * 1 * 58049587264684737684172837736389614393633326693785638801593932338353930715361625064911285095169641996717551937990266549306777021994169067369146791627480629248000 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G032082F01LogY * q11EdgeS005G032082F01LogP6) / ((1 : Rat) - (q11EdgeS005G032082F01LogY ^ 2)))) = N3.frac (2153036529610696634256804719637612102487829065467089468359158221423971963414642269002657070055218754170059769891720270420019695603935171113136799) (29024793632342368842086418868194807196816663346892819400796966169176965357680812532455642547584820998358775968995133274653388510997084533684573395813740314624000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS005G032082F01LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G032082F01LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS005G032082F01LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G032082F01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((38316978793 : Int) * 1099511627776 - (1226143321375 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G032082F01LogUp - q11EdgeS005G032082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1226143321375 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1226143321375 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1226143321375 : Int) = (1 : Int) * 1099511627776 * (1226143321375 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G032082F01LogUp - q11EdgeS005G032082F01LogDown) / q11EdgeS005G032082F01LogDown) = N3.frac (1) (1226143321375) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (4144372763715810347406528830871380133416922809900940622940160169685134008410909198579007950325435127222313272595446065085188984120655463135 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (29024793632342368842086418868194807196816663346892819400796966169176965357680812532455642547584820998358775968995133274653388510997084533684573395813740314624000 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (319272729955766057262950607550142879164983296815821013408766627860946618934488937857012068023433030981946535658946466021187273620967929870530307353951143460864000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((451768235499095838115225098178379052293924647835899626036337631757166205225399166196369577741409458128422586091784563348228187197832595176 : Int) * 29024793632342368842086418868194807196816663346892819400796966169176965357680812532455642547584820998358775968995133274653388510997084533684573395813740314624000 - (2153036529610696634256804719637612102487829065467089468359158221423971963414642269002657070055218754170059769891720270420019695603935171113136799 : Int) * 4144372763715810347406528830871380133416922809900940622940160169685134008410909198579007950325435127222313272595446065085188984120655463135) * (319272729955766057262950607550142879164983296815821013408766627860946618934488937857012068023433030981946535658946466021187273620967929870530307353951143460864000 : Int) = (34803162282577521289925055594634149030968650372059121005407813963430919395389291826268100221444436932325146715314209035913524298836389843264985594292357828301611 : Int) * 4144372763715810347406528830871380133416922809900940622940160169685134008410909198579007950325435127222313272595446065085188984120655463135 * 29024793632342368842086418868194807196816663346892819400796966169176965357680812532455642547584820998358775968995133274653388510997084533684573395813740314624000 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G032082F01LogY * q11EdgeS005G032082F01LogH0)) - ((2 : Rat) * ((q11EdgeS005G032082F01LogY * q11EdgeS005G032082F01LogP6) / ((1 : Rat) - (q11EdgeS005G032082F01LogY ^ 2))))) = N3.frac (34803162282577521289925055594634149030968650372059121005407813963430919395389291826268100221444436932325146715314209035913524298836389843264985594292357828301611) (319272729955766057262950607550142879164983296815821013408766627860946618934488937857012068023433030981946535658946466021187273620967929870530307353951143460864000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G032082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (319272729955766057262950607550142879164983296815821013408766627860946618934488937857012068023433030981946535658946466021187273620967929870530307353951143460864000 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1217928809950889805843164854240962521228726565612110189089838515704905009973483802249954483121616481712137358318124641499280065997955054742928723731808256000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((34803162282577521289925055594634149030968650372059121005407813963430919395389291826268100221444436932325146715314209035913524298836389843264985594292357828301611 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 319272729955766057262950607550142879164983296815821013408766627860946618934488937857012068023433030981946535658946466021187273620967929870530307353951143460864000) * (1217928809950889805843164854240962521228726565612110189089838515704905009973483802249954483121616481712137358318124641499280065997955054742928723731808256000000000000000000000 : Int) = (976967448734640335788534154337583207688562271589829447027619314412757247079110531741499548183302015719597926932703376693593239446911179004121256681842439564358583550317568627 : Int) * 319272729955766057262950607550142879164983296815821013408766627860946618934488937857012068023433030981946535658946466021187273620967929870530307353951143460864000 * 1000000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G032082F01LogY * q11EdgeS005G032082F01LogH0)) - ((2 : Rat) * ((q11EdgeS005G032082F01LogY * q11EdgeS005G032082F01LogP6) / ((1 : Rat) - (q11EdgeS005G032082F01LogY ^ 2))))) + ((q11EdgeS005G032082F01LogK : Rat) * L2.lo)) = N3.frac (976967448734640335788534154337583207688562271589829447027619314412757247079110531741499548183302015719597926932703376693593239446911179004121256681842439564358583550317568627) (1217928809950889805843164854240962521228726565612110189089838515704905009973483802249954483121616481712137358318124641499280065997955054742928723731808256000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (4144372763715810347406528830871380133416922809900940622940160169685134008410909198579007950325435127222313272595446065085188984120655463135 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (29024793632342368842086418868194807196816663346892819400796966169176965357680812532455642547584820998358775968995133274653388510997084533684573395813740314624000 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (319272729955766057262950607550142879164983296815821013408766627860946618934488937857012068023433030981946535658946466021187273620967929870530307353951143460864000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((451768235499095838115225098178379052293924647835899626036337631757166205225399166196369577741409458128422586091784563348228187197832595176 : Int) * 29024793632342368842086418868194807196816663346892819400796966169176965357680812532455642547584820998358775968995133274653388510997084533684573395813740314624000 + (2153036529610696634256804719637612102487829065467089468359158221423971963414642269002657070055218754170059769891720270420019695603935171113136799 : Int) * 4144372763715810347406528830871380133416922809900940622940160169685134008410909198579007950325435127222313272595446065085188984120655463135) * (319272729955766057262950607550142879164983296815821013408766627860946618934488937857012068023433030981946535658946466021187273620967929870530307353951143460864000 : Int) = (34803162282577568656728707029960102680672482399525375737647254239399223296870163153651295343574354990780687930126800777228461916682339083698288880866122317311189 : Int) * 4144372763715810347406528830871380133416922809900940622940160169685134008410909198579007950325435127222313272595446065085188984120655463135 * 29024793632342368842086418868194807196816663346892819400796966169176965357680812532455642547584820998358775968995133274653388510997084533684573395813740314624000 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G032082F01LogY * q11EdgeS005G032082F01LogH0)) + ((2 : Rat) * ((q11EdgeS005G032082F01LogY * q11EdgeS005G032082F01LogP6) / ((1 : Rat) - (q11EdgeS005G032082F01LogY ^ 2))))) = N3.frac (34803162282577568656728707029960102680672482399525375737647254239399223296870163153651295343574354990780687930126800777228461916682339083698288880866122317311189) (319272729955766057262950607550142879164983296815821013408766627860946618934488937857012068023433030981946535658946466021187273620967929870530307353951143460864000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (319272729955766057262950607550142879164983296815821013408766627860946618934488937857012068023433030981946535658946466021187273620967929870530307353951143460864000 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1226143321375 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (319272729955766057262950607550142879164983296815821013408766627860946618934488937857012068023433030981946535658946466021187273620967929870530307353951143460864000 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((34803162282577568656728707029960102680672482399525375737647254239399223296870163153651295343574354990780687930126800777228461916682339083698288880866122317311189 : Int) * 1226143321375 + (1 : Int) * 319272729955766057262950607550142879164983296815821013408766627860946618934488937857012068023433030981946535658946466021187273620967929870530307353951143460864000) * (319272729955766057262950607550142879164983296815821013408766627860946618934488937857012068023433030981946535658946466021187273620967929870530307353951143460864000 : Int) = (34803162282837956430645489342265465913520554706438799100594632927035935237168029557249956740603254228358148760164954795273012117559289379700522349680729803599061 : Int) * 319272729955766057262950607550142879164983296815821013408766627860946618934488937857012068023433030981946535658946466021187273620967929870530307353951143460864000 * 1226143321375 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G032082F01LogY * q11EdgeS005G032082F01LogH0)) + ((2 : Rat) * ((q11EdgeS005G032082F01LogY * q11EdgeS005G032082F01LogP6) / ((1 : Rat) - (q11EdgeS005G032082F01LogY ^ 2))))) + ((q11EdgeS005G032082F01LogUp - q11EdgeS005G032082F01LogDown) / q11EdgeS005G032082F01LogDown)) = N3.frac (34803162282837956430645489342265465913520554706438799100594632927035935237168029557249956740603254228358148760164954795273012117559289379700522349680729803599061) (319272729955766057262950607550142879164983296815821013408766627860946618934488937857012068023433030981946535658946466021187273620967929870530307353951143460864000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G032082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (319272729955766057262950607550142879164983296815821013408766627860946618934488937857012068023433030981946535658946466021187273620967929870530307353951143460864000 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1217928809950889805843164854240962521228726565612110189089838515704905009973483802249954483121616481712137358318124641499280065997955054742928723731808256000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((34803162282837956430645489342265465913520554706438799100594632927035935237168029557249956740603254228358148760164954795273012117559289379700522349680729803599061 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 319272729955766057262950607550142879164983296815821013408766627860946618934488937857012068023433030981946535658946466021187273620967929870530307353951143460864000) * (1217928809950889805843164854240962521228726565612110189089838515704905009973483802249954483121616481712137358318124641499280065997955054742928723731808256000000000000000000000 : Int) = (976967448735633817008930983857187253326894085180565153259124907752375307592368528715844958103396720286133930476077166634776079238712044186832758867699601678189074835084533133 : Int) * 319272729955766057262950607550142879164983296815821013408766627860946618934488937857012068023433030981946535658946466021187273620967929870530307353951143460864000 * 500000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G032082F01LogY * q11EdgeS005G032082F01LogH0)) + ((2 : Rat) * ((q11EdgeS005G032082F01LogY * q11EdgeS005G032082F01LogP6) / ((1 : Rat) - (q11EdgeS005G032082F01LogY ^ 2))))) + ((q11EdgeS005G032082F01LogUp - q11EdgeS005G032082F01LogDown) / q11EdgeS005G032082F01LogDown)) + ((q11EdgeS005G032082F01LogK : Rat) * L2.hi)) = N3.frac (976967448735633817008930983857187253326894085180565153259124907752375307592368528715844958103396720286133930476077166634776079238712044186832758867699601678189074835084533133) (1217928809950889805843164854240962521228726565612110189089838515704905009973483802249954483121616481712137358318124641499280065997955054742928723731808256000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1217928809950889805843164854240962521228726565612110189089838515704905009973483802249954483121616481712137358318124641499280065997955054742928723731808256000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (881978536894 : Int) * 1217928809950889805843164854240962521228726565612110189089838515704905009973483802249954483121616481712137358318124641499280065997955054742928723731808256000000000000000000000 ≤ (976967448734640335788534154337583207688562271589829447027619314412757247079110531741499548183302015719597926932703376693593239446911179004121256681842439564358583550317568627 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (976967448734640335788534154337583207688562271589829447027619314412757247079110531741499548183302015719597926932703376693593239446911179004121256681842439564358583550317568627 : Int) * 1099511627776 < ((881978536894 : Int)+1) * 1217928809950889805843164854240962521228726565612110189089838515704905009973483802249954483121616481712137358318124641499280065997955054742928723731808256000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G032082F01LogY * q11EdgeS005G032082F01LogH0)) - ((2 : Rat) * ((q11EdgeS005G032082F01LogY * q11EdgeS005G032082F01LogP6) / ((1 : Rat) - (q11EdgeS005G032082F01LogY ^ 2))))) + ((q11EdgeS005G032082F01LogK : Rat) * L2.lo))) = N3.frac (881978536894) 1099511627776 := root129_rdn_cert (881978536894 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1217928809950889805843164854240962521228726565612110189089838515704905009973483802249954483121616481712137358318124641499280065997955054742928723731808256000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((881978536896 : Int)-1) * 1217928809950889805843164854240962521228726565612110189089838515704905009973483802249954483121616481712137358318124641499280065997955054742928723731808256000000000000000000000 < (976967448735633817008930983857187253326894085180565153259124907752375307592368528715844958103396720286133930476077166634776079238712044186832758867699601678189074835084533133 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (976967448735633817008930983857187253326894085180565153259124907752375307592368528715844958103396720286133930476077166634776079238712044186832758867699601678189074835084533133 : Int) * 1099511627776 ≤ (881978536896 : Int) * 1217928809950889805843164854240962521228726565612110189089838515704905009973483802249954483121616481712137358318124641499280065997955054742928723731808256000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G032082F01LogY * q11EdgeS005G032082F01LogH0)) + ((2 : Rat) * ((q11EdgeS005G032082F01LogY * q11EdgeS005G032082F01LogP6) / ((1 : Rat) - (q11EdgeS005G032082F01LogY ^ 2))))) + ((q11EdgeS005G032082F01LogUp - q11EdgeS005G032082F01LogDown) / q11EdgeS005G032082F01LogDown)) + ((q11EdgeS005G032082F01LogK : Rat) * L2.hi))) = N3.frac (881978536896) 1099511627776 := root129_rup_cert (881978536896 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G032082F01LogPositive.lo = N3.frac (440989268447) (549755813888) := by simp only [q11EdgeS005G032082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G032082F01LogPositive.hi = N3.frac (13780914639) (17179869184) := by simp only [q11EdgeS005G032082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (881978536894 : Int) * 549755813888 = (440989268447 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G032082F01LogY * q11EdgeS005G032082F01LogH0)) - ((2 : Rat) * ((q11EdgeS005G032082F01LogY * q11EdgeS005G032082F01LogP6) / ((1 : Rat) - (q11EdgeS005G032082F01LogY ^ 2))))) + ((q11EdgeS005G032082F01LogK : Rat) * L2.lo))) = q11EdgeS005G032082F01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (881978536896 : Int) * 17179869184 = (13780914639 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G032082F01LogY * q11EdgeS005G032082F01LogH0)) + ((2 : Rat) * ((q11EdgeS005G032082F01LogY * q11EdgeS005G032082F01LogP6) / ((1 : Rat) - (q11EdgeS005G032082F01LogY ^ 2))))) + ((q11EdgeS005G032082F01LogUp - q11EdgeS005G032082F01LogDown) / q11EdgeS005G032082F01LogDown)) + ((q11EdgeS005G032082F01LogK : Rat) * L2.hi))) = q11EdgeS005G032082F01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G032082F01LogValue : QI := ⟨((440989268447 : Rat) / 549755813888), ((13780914639 : Rat) / 17179869184)⟩
theorem q11EdgeS005G032082F01LogValue_exact : logI q11EdgeS005G032082F01LogArgument = q11EdgeS005G032082F01LogValue := by
  refine q11LogI082_exact q11EdgeS005G032082F01LogArgument q11EdgeS005G032082F01LogK q11EdgeS005G032082F01LogPositive q11EdgeS005G032082F01LogValue q11EdgeS005G032082F01LogK_exact q11EdgeS005G032082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082F01LogArgument = N3.frac (79478274947073886644088395530668772683454761) (35635021590241195227939553323391644025000000) := by simp only [q11EdgeS005G032082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (35635021590241195227939553323391644025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 35635021590241195227939553323391644025000000 < (79478274947073886644088395530668772683454761 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G032082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G032082F01LogPositive.lo = N3.frac (440989268447) (549755813888) := by simp only [q11EdgeS005G032082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G032082F01LogPositive.hi = N3.frac (13780914639) (17179869184) := by simp only [q11EdgeS005G032082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G032082F01LogValue.lo = N3.frac (440989268447) (549755813888) := by simp only [q11EdgeS005G032082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G032082F01LogValue.hi = N3.frac (13780914639) (17179869184) := by simp only [q11EdgeS005G032082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (440989268447 : Int) * 549755813888 = (440989268447 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G032082F01LogPositive.lo = q11EdgeS005G032082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (13780914639 : Int) * 17179869184 = (13780914639 : Int) * 17179869184 := by decide +kernel
  have hBridge20 : q11EdgeS005G032082F01LogPositive.hi = q11EdgeS005G032082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G032082F01AtanMagnitude : Rat := ((8568961426742487631181 : Rat) / 2459913619230000000000)
def q11EdgeS005G032082F01AtanReduced : Rat := ((2459913619230000000000 : Rat) / 8568961426742487631181)
def q11EdgeS005G032082F01AtanRatio : Rat := ((1270693050177512368819 : Rat) / 36735759326199950524724)
def q11EdgeS005G032082F01AtanDown : Rat := ((19016100519 : Rat) / 549755813888)
def q11EdgeS005G032082F01AtanUp : Rat := ((38032201039 : Rat) / 1099511627776)
def q11EdgeS005G032082F01AtanIndex : Nat := 1
theorem q11EdgeS005G032082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G032082F01AtanArgument = q11EdgeS005G032082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS005G032082F01AtanArgument = N3.frac (8568961426742487631181) (2459913619230000000000) := by simp only [q11EdgeS005G032082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (2459913619230000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 2459913619230000000000 ≤ (8568961426742487631181 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G032082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G032082F01AtanMagnitude = N3.frac (8568961426742487631181) (2459913619230000000000) := by simp only [q11EdgeS005G032082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (2459913619230000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (2459913619230000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (8568961426742487631181 : Int) * 2459913619230000000000 = (8568961426742487631181 : Int) * 2459913619230000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G032082F01AtanArgument = q11EdgeS005G032082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G032082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS005G032082F01AtanMagnitude = q11EdgeS005G032082F01AtanReduced := by
  have hBridge1 : q11EdgeS005G032082F01AtanMagnitude = N3.frac (8568961426742487631181) (2459913619230000000000) := by simp only [q11EdgeS005G032082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (2459913619230000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 2459913619230000000000 < (8568961426742487631181 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G032082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2459913619230000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (8568961426742487631181 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (8568961426742487631181 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 2459913619230000000000 * (8568961426742487631181 : Int) = (2459913619230000000000 : Int) * 1 * (8568961426742487631181 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G032082F01AtanMagnitude) = N3.frac (2459913619230000000000) (8568961426742487631181) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G032082F01AtanReduced = N3.frac (2459913619230000000000) (8568961426742487631181) := by simp only [q11EdgeS005G032082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (8568961426742487631181 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (8568961426742487631181 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2459913619230000000000 : Int) * 8568961426742487631181 = (2459913619230000000000 : Int) * 8568961426742487631181 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G032082F01AtanMagnitude) = q11EdgeS005G032082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G032082F01AtanIndex_exact : atIdx q11EdgeS005G032082F01AtanReduced = q11EdgeS005G032082F01AtanIndex := by
  have hBridge1 : q11EdgeS005G032082F01AtanReduced = N3.frac (2459913619230000000000) (8568961426742487631181) := by simp only [q11EdgeS005G032082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (8568961426742487631181 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 8568961426742487631181 ≤ (2459913619230000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G032082F01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8568961426742487631181 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (2459913619230000000000 : Int) * 8 < (3 : Int) * 8568961426742487631181 := by decide +kernel
  have hBridge25 : q11EdgeS005G032082F01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G032082F01AtanIndex]
theorem q11EdgeS005G032082F01AtanRatio_exact : (q11EdgeS005G032082F01AtanReduced - (q11EdgeS005G032082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS005G032082F01AtanReduced * ((q11EdgeS005G032082F01AtanIndex : Rat) / 4)) = q11EdgeS005G032082F01AtanRatio := by
  have hBridge1 : q11EdgeS005G032082F01AtanReduced = N3.frac (2459913619230000000000) (8568961426742487631181) := by simp only [q11EdgeS005G032082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G032082F01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G032082F01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G032082F01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G032082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8568961426742487631181 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (34275845706969950524724 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((2459913619230000000000 : Int) * 4 - (1 : Int) * 8568961426742487631181) * (34275845706969950524724 : Int) = (1270693050177512368819 : Int) * 8568961426742487631181 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G032082F01AtanReduced - ((q11EdgeS005G032082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (1270693050177512368819) (34275845706969950524724) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8568961426742487631181 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8568961426742487631181 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2459913619230000000000 : Int) * (1 : Int) * (8568961426742487631181 : Int) = (614978404807500000000 : Int) * 8568961426742487631181 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G032082F01AtanReduced * ((q11EdgeS005G032082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (614978404807500000000) (8568961426742487631181) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (8568961426742487631181 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (8568961426742487631181 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 8568961426742487631181 + (614978404807500000000 : Int) * 1) * (8568961426742487631181 : Int) = (9183939831549987631181 : Int) * 1 * 8568961426742487631181 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G032082F01AtanReduced * ((q11EdgeS005G032082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (9183939831549987631181) (8568961426742487631181) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (34275845706969950524724 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (8568961426742487631181 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (36735759326199950524724 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9183939831549987631181 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1270693050177512368819 : Int) * 8568961426742487631181 * (36735759326199950524724 : Int) = (1270693050177512368819 : Int) * 34275845706969950524724 * (9183939831549987631181 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G032082F01AtanReduced - ((q11EdgeS005G032082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G032082F01AtanReduced * ((q11EdgeS005G032082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1270693050177512368819) (36735759326199950524724) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G032082F01AtanRatio = N3.frac (1270693050177512368819) (36735759326199950524724) := by simp only [q11EdgeS005G032082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (36735759326199950524724 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (36735759326199950524724 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (1270693050177512368819 : Int) * 36735759326199950524724 = (1270693050177512368819 : Int) * 36735759326199950524724 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G032082F01AtanReduced - ((q11EdgeS005G032082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G032082F01AtanReduced * ((q11EdgeS005G032082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G032082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G032082F01AtanDown_exact : rdn q11EdgeS005G032082F01AtanRatio = q11EdgeS005G032082F01AtanDown := by
  have hBridge1 : q11EdgeS005G032082F01AtanRatio = N3.frac (1270693050177512368819) (36735759326199950524724) := by simp only [q11EdgeS005G032082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (36735759326199950524724 : Nat) := by decide +kernel
  have hInt3 : (38032201038 : Int) * 36735759326199950524724 ≤ (1270693050177512368819 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (1270693050177512368819 : Int) * 1099511627776 < ((38032201038 : Int)+1) * 36735759326199950524724 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G032082F01AtanRatio) = N3.frac (38032201038) 1099511627776 := root129_rdn_cert (38032201038 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G032082F01AtanDown = N3.frac (19016100519) (549755813888) := by simp only [q11EdgeS005G032082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (38032201038 : Int) * 549755813888 = (19016100519 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G032082F01AtanRatio) = q11EdgeS005G032082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G032082F01AtanUp_exact : rup q11EdgeS005G032082F01AtanRatio = q11EdgeS005G032082F01AtanUp := by
  have hBridge1 : q11EdgeS005G032082F01AtanRatio = N3.frac (1270693050177512368819) (36735759326199950524724) := by simp only [q11EdgeS005G032082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (36735759326199950524724 : Nat) := by decide +kernel
  have hInt3 : ((38032201039 : Int)-1) * 36735759326199950524724 < (1270693050177512368819 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (1270693050177512368819 : Int) * 1099511627776 ≤ (38032201039 : Int) * 36735759326199950524724 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G032082F01AtanRatio) = N3.frac (38032201039) 1099511627776 := root129_rup_cert (38032201039 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G032082F01AtanUp = N3.frac (38032201039) (1099511627776) := by simp only [q11EdgeS005G032082F01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (38032201039 : Int) * 1099511627776 = (38032201039 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G032082F01AtanRatio) = q11EdgeS005G032082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G032082F01AtanH0 : Rat := ((970478505326488498220684303901127020001347584423948741827218228516998366131261450973493702786173858725059439859394041293 : Rat) / (385 * 2 ^ 390))
def q11EdgeS005G032082F01AtanH1 : Rat := ((3210020144761381159914315128202338697126330066024683478922331982106031188343796978067208333680681 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS005G032082F01AtanH2 : Rat := ((2123922856548912932395700174124041567474367331846682635486614347145186413 : Rat) / (385 * 2 ^ 234))
def q11EdgeS005G032082F01AtanH3 : Rat := ((1003848249680918778829406325408863207099793687591 : Rat) / (77 * 2 ^ 156))
def q11EdgeS005G032082F01AtanH4 : Rat := ((3321291495229691821817735 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G032082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G032082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G032082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G032082F01AtanP1 : Rat := ((361612078948712069361 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G032082F01AtanP2 : Rat := ((130763295641609570550677274867230874948321 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G032082F01AtanP3 : Rat := ((47285587187147496876133661566072092555187299321010229842492881 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G032082F01AtanP4 : Rat := ((17099039487054988509145890908744112843867895943221763106381988777538376224420719041 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G032082F01AtanP5 : Rat := ((6183219216940073630907757736782141454422143515248202031329461861604912110135682142132119702870685402801 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G032082F01AtanP6 : Rat := ((2235926755633327525761478542224574975994576970216981061125316413073878199843252441973239303847307721766945031153752535680161 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G032082F01AtanH6_exact : hsum (-q11EdgeS005G032082F01AtanDown ^ 2) 6 0 = q11EdgeS005G032082F01AtanH6 := by
  have hBridge1 : q11EdgeS005G032082F01AtanDown = N3.frac (19016100519) (549755813888) := by simp only [q11EdgeS005G032082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19016100519 : Int) * (19016100519 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (361612078948712069361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G032082F01AtanDown * q11EdgeS005G032082F01AtanDown) = N3.frac (361612078948712069361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082F01AtanDown ^ 2) = (q11EdgeS005G032082F01AtanDown * q11EdgeS005G032082F01AtanDown) := pow_two q11EdgeS005G032082F01AtanDown
  have hBridge8 : (q11EdgeS005G032082F01AtanDown ^ 2) = N3.frac (361612078948712069361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082F01AtanDown ^ 2)) = N3.frac (-361612078948712069361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (361612078948712069361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082F01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G032082F01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G032082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G032082F01AtanH5_exact : hsum (-q11EdgeS005G032082F01AtanDown ^ 2) 5 1 = q11EdgeS005G032082F01AtanH5 := by
  have hBridge1 : q11EdgeS005G032082F01AtanDown = N3.frac (19016100519) (549755813888) := by simp only [q11EdgeS005G032082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19016100519 : Int) * (19016100519 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (361612078948712069361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G032082F01AtanDown * q11EdgeS005G032082F01AtanDown) = N3.frac (361612078948712069361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082F01AtanDown ^ 2) = (q11EdgeS005G032082F01AtanDown * q11EdgeS005G032082F01AtanDown) := pow_two q11EdgeS005G032082F01AtanDown
  have hBridge8 : (q11EdgeS005G032082F01AtanDown ^ 2) = N3.frac (361612078948712069361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082F01AtanDown ^ 2)) = N3.frac (-361612078948712069361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (361612078948712069361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082F01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G032082F01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G032082F01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G032082F01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-361612078948712069361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G032082F01AtanDown ^ 2)) * q11EdgeS005G032082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G032082F01AtanDown ^ 2)) * q11EdgeS005G032082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G032082F01AtanDown ^ 2)) * q11EdgeS005G032082F01AtanH6)) = q11EdgeS005G032082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G032082F01AtanDown ^ 2) 5 0 q11EdgeS005G032082F01AtanH6 q11EdgeS005G032082F01AtanH5 q11EdgeS005G032082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0957ed1c47b39697 : q11EdgeS005G032082F01AtanH4 = N3.frac (3321291495229691821817735) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G032082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082F01AtanH4_exact : hsum (-q11EdgeS005G032082F01AtanDown ^ 2) 4 2 = q11EdgeS005G032082F01AtanH4 := by
  have hBridge1 : q11EdgeS005G032082F01AtanDown = N3.frac (19016100519) (549755813888) := by simp only [q11EdgeS005G032082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19016100519 : Int) * (19016100519 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (361612078948712069361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G032082F01AtanDown * q11EdgeS005G032082F01AtanDown) = N3.frac (361612078948712069361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082F01AtanDown ^ 2) = (q11EdgeS005G032082F01AtanDown * q11EdgeS005G032082F01AtanDown) := pow_two q11EdgeS005G032082F01AtanDown
  have hBridge8 : (q11EdgeS005G032082F01AtanDown ^ 2) = N3.frac (361612078948712069361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082F01AtanDown ^ 2)) = N3.frac (-361612078948712069361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (361612078948712069361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082F01AtanH4 = N3.frac (3321291495229691821817735) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0957ed1c47b39697
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G032082F01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G032082F01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-361612078948712069361 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-361612078948712069361 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G032082F01AtanDown ^ 2)) * q11EdgeS005G032082F01AtanH5) = N3.frac (-361612078948712069361) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-361612078948712069361 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3321291495229691821817735 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G032082F01AtanDown ^ 2)) * q11EdgeS005G032082F01AtanH5)) = N3.frac (3321291495229691821817735) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3321291495229691821817735 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3321291495229691821817735 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G032082F01AtanDown ^ 2)) * q11EdgeS005G032082F01AtanH5)) = q11EdgeS005G032082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G032082F01AtanDown ^ 2) 4 1 q11EdgeS005G032082F01AtanH5 q11EdgeS005G032082F01AtanH4 q11EdgeS005G032082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0b87696e7c778ca3 : q11EdgeS005G032082F01AtanH3 = N3.frac (1003848249680918778829406325408863207099793687591) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G032082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082F01AtanH3_exact : hsum (-q11EdgeS005G032082F01AtanDown ^ 2) 3 3 = q11EdgeS005G032082F01AtanH3 := by
  have hBridge1 : q11EdgeS005G032082F01AtanDown = N3.frac (19016100519) (549755813888) := by simp only [q11EdgeS005G032082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19016100519 : Int) * (19016100519 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (361612078948712069361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G032082F01AtanDown * q11EdgeS005G032082F01AtanDown) = N3.frac (361612078948712069361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082F01AtanDown ^ 2) = (q11EdgeS005G032082F01AtanDown * q11EdgeS005G032082F01AtanDown) := pow_two q11EdgeS005G032082F01AtanDown
  have hBridge8 : (q11EdgeS005G032082F01AtanDown ^ 2) = N3.frac (361612078948712069361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082F01AtanDown ^ 2)) = N3.frac (-361612078948712069361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (361612078948712069361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082F01AtanH3 = N3.frac (1003848249680918778829406325408863207099793687591) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0b87696e7c778ca3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G032082F01AtanH4 = N3.frac (3321291495229691821817735) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0957ed1c47b39697
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-361612078948712069361 : Int) * (3321291495229691821817735 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-133446569153853919375285297654481273379990815 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G032082F01AtanDown ^ 2)) * q11EdgeS005G032082F01AtanH4) = N3.frac (-133446569153853919375285297654481273379990815) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-133446569153853919375285297654481273379990815 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1003848249680918778829406325408863207099793687591 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G032082F01AtanDown ^ 2)) * q11EdgeS005G032082F01AtanH4)) = N3.frac (1003848249680918778829406325408863207099793687591) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1003848249680918778829406325408863207099793687591 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1003848249680918778829406325408863207099793687591 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G032082F01AtanDown ^ 2)) * q11EdgeS005G032082F01AtanH4)) = q11EdgeS005G032082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G032082F01AtanDown ^ 2) 3 2 q11EdgeS005G032082F01AtanH4 q11EdgeS005G032082F01AtanH3 q11EdgeS005G032082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_33211c43556a5301 : q11EdgeS005G032082F01AtanH2 = N3.frac (2123922856548912932395700174124041567474367331846682635486614347145186413) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G032082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082F01AtanH2_exact : hsum (-q11EdgeS005G032082F01AtanDown ^ 2) 2 4 = q11EdgeS005G032082F01AtanH2 := by
  have hBridge1 : q11EdgeS005G032082F01AtanDown = N3.frac (19016100519) (549755813888) := by simp only [q11EdgeS005G032082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19016100519 : Int) * (19016100519 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (361612078948712069361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G032082F01AtanDown * q11EdgeS005G032082F01AtanDown) = N3.frac (361612078948712069361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082F01AtanDown ^ 2) = (q11EdgeS005G032082F01AtanDown * q11EdgeS005G032082F01AtanDown) := pow_two q11EdgeS005G032082F01AtanDown
  have hBridge8 : (q11EdgeS005G032082F01AtanDown ^ 2) = N3.frac (361612078948712069361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082F01AtanDown ^ 2)) = N3.frac (-361612078948712069361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (361612078948712069361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082F01AtanH2 = N3.frac (2123922856548912932395700174124041567474367331846682635486614347145186413) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_33211c43556a5301
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G032082F01AtanH3 = N3.frac (1003848249680918778829406325408863207099793687591) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0b87696e7c778ca3
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-361612078948712069361 : Int) * (1003848249680918778829406325408863207099793687591 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-363003652516142826840926291456454376114846316359284700688622756999351 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G032082F01AtanDown ^ 2)) * q11EdgeS005G032082F01AtanH3) = N3.frac (-363003652516142826840926291456454376114846316359284700688622756999351) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-363003652516142826840926291456454376114846316359284700688622756999351 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2123922856548912932395700174124041567474367331846682635486614347145186413 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G032082F01AtanDown ^ 2)) * q11EdgeS005G032082F01AtanH3)) = N3.frac (2123922856548912932395700174124041567474367331846682635486614347145186413) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2123922856548912932395700174124041567474367331846682635486614347145186413 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2123922856548912932395700174124041567474367331846682635486614347145186413 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G032082F01AtanDown ^ 2)) * q11EdgeS005G032082F01AtanH3)) = q11EdgeS005G032082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G032082F01AtanDown ^ 2) 2 3 q11EdgeS005G032082F01AtanH3 q11EdgeS005G032082F01AtanH2 q11EdgeS005G032082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_909f8f29f18e207c : q11EdgeS005G032082F01AtanH1 = N3.frac (3210020144761381159914315128202338697126330066024683478922331982106031188343796978067208333680681) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G032082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082F01AtanH1_exact : hsum (-q11EdgeS005G032082F01AtanDown ^ 2) 1 5 = q11EdgeS005G032082F01AtanH1 := by
  have hBridge1 : q11EdgeS005G032082F01AtanDown = N3.frac (19016100519) (549755813888) := by simp only [q11EdgeS005G032082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19016100519 : Int) * (19016100519 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (361612078948712069361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G032082F01AtanDown * q11EdgeS005G032082F01AtanDown) = N3.frac (361612078948712069361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082F01AtanDown ^ 2) = (q11EdgeS005G032082F01AtanDown * q11EdgeS005G032082F01AtanDown) := pow_two q11EdgeS005G032082F01AtanDown
  have hBridge8 : (q11EdgeS005G032082F01AtanDown ^ 2) = N3.frac (361612078948712069361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082F01AtanDown ^ 2)) = N3.frac (-361612078948712069361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (361612078948712069361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082F01AtanH1 = N3.frac (3210020144761381159914315128202338697126330066024683478922331982106031188343796978067208333680681) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_909f8f29f18e207c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G032082F01AtanH2 = N3.frac (2123922856548912932395700174124041567474367331846682635486614347145186413) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_33211c43556a5301
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-361612078948712069361 : Int) * (2123922856548912932395700174124041567474367331846682635486614347145186413 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-768036159683339562524328197238095908464510683583783626945353635951315376998158038587330792093 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G032082F01AtanDown ^ 2)) * q11EdgeS005G032082F01AtanH2) = N3.frac (-768036159683339562524328197238095908464510683583783626945353635951315376998158038587330792093) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-768036159683339562524328197238095908464510683583783626945353635951315376998158038587330792093 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3210020144761381159914315128202338697126330066024683478922331982106031188343796978067208333680681 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G032082F01AtanDown ^ 2)) * q11EdgeS005G032082F01AtanH2)) = N3.frac (3210020144761381159914315128202338697126330066024683478922331982106031188343796978067208333680681) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3210020144761381159914315128202338697126330066024683478922331982106031188343796978067208333680681 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3210020144761381159914315128202338697126330066024683478922331982106031188343796978067208333680681 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G032082F01AtanDown ^ 2)) * q11EdgeS005G032082F01AtanH2)) = q11EdgeS005G032082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G032082F01AtanDown ^ 2) 1 4 q11EdgeS005G032082F01AtanH2 q11EdgeS005G032082F01AtanH1 q11EdgeS005G032082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c12f7ce6ae4f8fd0 : q11EdgeS005G032082F01AtanH0 = N3.frac (970478505326488498220684303901127020001347584423948741827218228516998366131261450973493702786173858725059439859394041293) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G032082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082F01AtanH0_exact : hsum (-q11EdgeS005G032082F01AtanDown ^ 2) 0 6 = q11EdgeS005G032082F01AtanH0 := by
  have hBridge1 : q11EdgeS005G032082F01AtanDown = N3.frac (19016100519) (549755813888) := by simp only [q11EdgeS005G032082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19016100519 : Int) * (19016100519 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (361612078948712069361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G032082F01AtanDown * q11EdgeS005G032082F01AtanDown) = N3.frac (361612078948712069361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082F01AtanDown ^ 2) = (q11EdgeS005G032082F01AtanDown * q11EdgeS005G032082F01AtanDown) := pow_two q11EdgeS005G032082F01AtanDown
  have hBridge8 : (q11EdgeS005G032082F01AtanDown ^ 2) = N3.frac (361612078948712069361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082F01AtanDown ^ 2)) = N3.frac (-361612078948712069361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (361612078948712069361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082F01AtanH0 = N3.frac (970478505326488498220684303901127020001347584423948741827218228516998366131261450973493702786173858725059439859394041293) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c12f7ce6ae4f8fd0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G032082F01AtanH1 = N3.frac (3210020144761381159914315128202338697126330066024683478922331982106031188343796978067208333680681) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_909f8f29f18e207c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-361612078948712069361 : Int) * (3210020144761381159914315128202338697126330066024683478922331982106031188343796978067208333680681 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-386927352671469569871244166411624155817191200319864071027720963616218318429818491753817734190462664415873821765904947 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G032082F01AtanDown ^ 2)) * q11EdgeS005G032082F01AtanH1) = N3.frac (-386927352671469569871244166411624155817191200319864071027720963616218318429818491753817734190462664415873821765904947) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-386927352671469569871244166411624155817191200319864071027720963616218318429818491753817734190462664415873821765904947 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970478505326488498220684303901127020001347584423948741827218228516998366131261450973493702786173858725059439859394041293 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G032082F01AtanDown ^ 2)) * q11EdgeS005G032082F01AtanH1)) = N3.frac (970478505326488498220684303901127020001347584423948741827218228516998366131261450973493702786173858725059439859394041293) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970478505326488498220684303901127020001347584423948741827218228516998366131261450973493702786173858725059439859394041293 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970478505326488498220684303901127020001347584423948741827218228516998366131261450973493702786173858725059439859394041293 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G032082F01AtanDown ^ 2)) * q11EdgeS005G032082F01AtanH1)) = q11EdgeS005G032082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G032082F01AtanDown ^ 2) 0 5 q11EdgeS005G032082F01AtanH1 q11EdgeS005G032082F01AtanH0 q11EdgeS005G032082F01AtanH1_exact hBridge33
theorem q11EdgeS005G032082F01AtanP0_exact : (q11EdgeS005G032082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G032082F01AtanP0 := by
  have hBridge1 : q11EdgeS005G032082F01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G032082F01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G032082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9331964f551b20e0 : q11EdgeS005G032082F01AtanP1 = N3.frac (361612078948712069361) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G032082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082F01AtanP1_exact : (q11EdgeS005G032082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G032082F01AtanP1 := by
  have hBridge1 : q11EdgeS005G032082F01AtanP1 = N3.frac (361612078948712069361) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9331964f551b20e0
  have hBridge2 : q11EdgeS005G032082F01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G032082F01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082F01AtanDown = N3.frac (19016100519) (549755813888) := by simp only [q11EdgeS005G032082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19016100519 : Int) * (19016100519 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (361612078948712069361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G032082F01AtanDown * q11EdgeS005G032082F01AtanDown) = N3.frac (361612078948712069361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082F01AtanDown ^ 2) = (q11EdgeS005G032082F01AtanDown * q11EdgeS005G032082F01AtanDown) := pow_two q11EdgeS005G032082F01AtanDown
  have hBridge10 : (q11EdgeS005G032082F01AtanDown ^ 2) = N3.frac (361612078948712069361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (361612078948712069361 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (361612078948712069361 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G032082F01AtanP0 * (q11EdgeS005G032082F01AtanDown ^ 2)) = N3.frac (361612078948712069361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (361612078948712069361 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (361612078948712069361 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082F01AtanP0 * (q11EdgeS005G032082F01AtanDown ^ 2)) = q11EdgeS005G032082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082F01AtanDown ^ 2) 0 q11EdgeS005G032082F01AtanP0 q11EdgeS005G032082F01AtanP1 q11EdgeS005G032082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e14eb69c4f6e9b5f : q11EdgeS005G032082F01AtanP2 = N3.frac (130763295641609570550677274867230874948321) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G032082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082F01AtanP2_exact : (q11EdgeS005G032082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G032082F01AtanP2 := by
  have hBridge1 : q11EdgeS005G032082F01AtanP2 = N3.frac (130763295641609570550677274867230874948321) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e14eb69c4f6e9b5f
  have hBridge2 : q11EdgeS005G032082F01AtanP1 = N3.frac (361612078948712069361) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9331964f551b20e0
  have hBridge3 : q11EdgeS005G032082F01AtanDown = N3.frac (19016100519) (549755813888) := by simp only [q11EdgeS005G032082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19016100519 : Int) * (19016100519 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (361612078948712069361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G032082F01AtanDown * q11EdgeS005G032082F01AtanDown) = N3.frac (361612078948712069361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082F01AtanDown ^ 2) = (q11EdgeS005G032082F01AtanDown * q11EdgeS005G032082F01AtanDown) := pow_two q11EdgeS005G032082F01AtanDown
  have hBridge10 : (q11EdgeS005G032082F01AtanDown ^ 2) = N3.frac (361612078948712069361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (361612078948712069361 : Int) * (361612078948712069361 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (130763295641609570550677274867230874948321 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G032082F01AtanP1 * (q11EdgeS005G032082F01AtanDown ^ 2)) = N3.frac (130763295641609570550677274867230874948321) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (130763295641609570550677274867230874948321 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (130763295641609570550677274867230874948321 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082F01AtanP1 * (q11EdgeS005G032082F01AtanDown ^ 2)) = q11EdgeS005G032082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082F01AtanDown ^ 2) 1 q11EdgeS005G032082F01AtanP1 q11EdgeS005G032082F01AtanP2 q11EdgeS005G032082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_26a5760c06a0d9d6 : q11EdgeS005G032082F01AtanP3 = N3.frac (47285587187147496876133661566072092555187299321010229842492881) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G032082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082F01AtanP3_exact : (q11EdgeS005G032082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G032082F01AtanP3 := by
  have hBridge1 : q11EdgeS005G032082F01AtanP3 = N3.frac (47285587187147496876133661566072092555187299321010229842492881) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_26a5760c06a0d9d6
  have hBridge2 : q11EdgeS005G032082F01AtanP2 = N3.frac (130763295641609570550677274867230874948321) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e14eb69c4f6e9b5f
  have hBridge3 : q11EdgeS005G032082F01AtanDown = N3.frac (19016100519) (549755813888) := by simp only [q11EdgeS005G032082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19016100519 : Int) * (19016100519 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (361612078948712069361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G032082F01AtanDown * q11EdgeS005G032082F01AtanDown) = N3.frac (361612078948712069361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082F01AtanDown ^ 2) = (q11EdgeS005G032082F01AtanDown * q11EdgeS005G032082F01AtanDown) := pow_two q11EdgeS005G032082F01AtanDown
  have hBridge10 : (q11EdgeS005G032082F01AtanDown ^ 2) = N3.frac (361612078948712069361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (130763295641609570550677274867230874948321 : Int) * (361612078948712069361 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (47285587187147496876133661566072092555187299321010229842492881 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G032082F01AtanP2 * (q11EdgeS005G032082F01AtanDown ^ 2)) = N3.frac (47285587187147496876133661566072092555187299321010229842492881) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (47285587187147496876133661566072092555187299321010229842492881 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (47285587187147496876133661566072092555187299321010229842492881 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082F01AtanP2 * (q11EdgeS005G032082F01AtanDown ^ 2)) = q11EdgeS005G032082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082F01AtanDown ^ 2) 2 q11EdgeS005G032082F01AtanP2 q11EdgeS005G032082F01AtanP3 q11EdgeS005G032082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4f4b5fa00f6edbd4 : q11EdgeS005G032082F01AtanP4 = N3.frac (17099039487054988509145890908744112843867895943221763106381988777538376224420719041) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G032082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082F01AtanP4_exact : (q11EdgeS005G032082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G032082F01AtanP4 := by
  have hBridge1 : q11EdgeS005G032082F01AtanP4 = N3.frac (17099039487054988509145890908744112843867895943221763106381988777538376224420719041) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4f4b5fa00f6edbd4
  have hBridge2 : q11EdgeS005G032082F01AtanP3 = N3.frac (47285587187147496876133661566072092555187299321010229842492881) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_26a5760c06a0d9d6
  have hBridge3 : q11EdgeS005G032082F01AtanDown = N3.frac (19016100519) (549755813888) := by simp only [q11EdgeS005G032082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19016100519 : Int) * (19016100519 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (361612078948712069361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G032082F01AtanDown * q11EdgeS005G032082F01AtanDown) = N3.frac (361612078948712069361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082F01AtanDown ^ 2) = (q11EdgeS005G032082F01AtanDown * q11EdgeS005G032082F01AtanDown) := pow_two q11EdgeS005G032082F01AtanDown
  have hBridge10 : (q11EdgeS005G032082F01AtanDown ^ 2) = N3.frac (361612078948712069361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (47285587187147496876133661566072092555187299321010229842492881 : Int) * (361612078948712069361 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (17099039487054988509145890908744112843867895943221763106381988777538376224420719041 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G032082F01AtanP3 * (q11EdgeS005G032082F01AtanDown ^ 2)) = N3.frac (17099039487054988509145890908744112843867895943221763106381988777538376224420719041) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17099039487054988509145890908744112843867895943221763106381988777538376224420719041 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (17099039487054988509145890908744112843867895943221763106381988777538376224420719041 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082F01AtanP3 * (q11EdgeS005G032082F01AtanDown ^ 2)) = q11EdgeS005G032082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082F01AtanDown ^ 2) 3 q11EdgeS005G032082F01AtanP3 q11EdgeS005G032082F01AtanP4 q11EdgeS005G032082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f1da0184e7af9ece : q11EdgeS005G032082F01AtanP5 = N3.frac (6183219216940073630907757736782141454422143515248202031329461861604912110135682142132119702870685402801) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G032082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082F01AtanP5_exact : (q11EdgeS005G032082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G032082F01AtanP5 := by
  have hBridge1 : q11EdgeS005G032082F01AtanP5 = N3.frac (6183219216940073630907757736782141454422143515248202031329461861604912110135682142132119702870685402801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f1da0184e7af9ece
  have hBridge2 : q11EdgeS005G032082F01AtanP4 = N3.frac (17099039487054988509145890908744112843867895943221763106381988777538376224420719041) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4f4b5fa00f6edbd4
  have hBridge3 : q11EdgeS005G032082F01AtanDown = N3.frac (19016100519) (549755813888) := by simp only [q11EdgeS005G032082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19016100519 : Int) * (19016100519 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (361612078948712069361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G032082F01AtanDown * q11EdgeS005G032082F01AtanDown) = N3.frac (361612078948712069361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082F01AtanDown ^ 2) = (q11EdgeS005G032082F01AtanDown * q11EdgeS005G032082F01AtanDown) := pow_two q11EdgeS005G032082F01AtanDown
  have hBridge10 : (q11EdgeS005G032082F01AtanDown ^ 2) = N3.frac (361612078948712069361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17099039487054988509145890908744112843867895943221763106381988777538376224420719041 : Int) * (361612078948712069361 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (6183219216940073630907757736782141454422143515248202031329461861604912110135682142132119702870685402801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G032082F01AtanP4 * (q11EdgeS005G032082F01AtanDown ^ 2)) = N3.frac (6183219216940073630907757736782141454422143515248202031329461861604912110135682142132119702870685402801) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6183219216940073630907757736782141454422143515248202031329461861604912110135682142132119702870685402801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (6183219216940073630907757736782141454422143515248202031329461861604912110135682142132119702870685402801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082F01AtanP4 * (q11EdgeS005G032082F01AtanDown ^ 2)) = q11EdgeS005G032082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082F01AtanDown ^ 2) 4 q11EdgeS005G032082F01AtanP4 q11EdgeS005G032082F01AtanP5 q11EdgeS005G032082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8874734bc2ac062e : q11EdgeS005G032082F01AtanP6 = N3.frac (2235926755633327525761478542224574975994576970216981061125316413073878199843252441973239303847307721766945031153752535680161) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G032082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082F01AtanP6_exact : (q11EdgeS005G032082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G032082F01AtanP6 := by
  have hBridge1 : q11EdgeS005G032082F01AtanP6 = N3.frac (2235926755633327525761478542224574975994576970216981061125316413073878199843252441973239303847307721766945031153752535680161) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8874734bc2ac062e
  have hBridge2 : q11EdgeS005G032082F01AtanP5 = N3.frac (6183219216940073630907757736782141454422143515248202031329461861604912110135682142132119702870685402801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f1da0184e7af9ece
  have hBridge3 : q11EdgeS005G032082F01AtanDown = N3.frac (19016100519) (549755813888) := by simp only [q11EdgeS005G032082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19016100519 : Int) * (19016100519 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (361612078948712069361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G032082F01AtanDown * q11EdgeS005G032082F01AtanDown) = N3.frac (361612078948712069361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082F01AtanDown ^ 2) = (q11EdgeS005G032082F01AtanDown * q11EdgeS005G032082F01AtanDown) := pow_two q11EdgeS005G032082F01AtanDown
  have hBridge10 : (q11EdgeS005G032082F01AtanDown ^ 2) = N3.frac (361612078948712069361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6183219216940073630907757736782141454422143515248202031329461861604912110135682142132119702870685402801 : Int) * (361612078948712069361 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (2235926755633327525761478542224574975994576970216981061125316413073878199843252441973239303847307721766945031153752535680161 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G032082F01AtanP5 * (q11EdgeS005G032082F01AtanDown ^ 2)) = N3.frac (2235926755633327525761478542224574975994576970216981061125316413073878199843252441973239303847307721766945031153752535680161) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2235926755633327525761478542224574975994576970216981061125316413073878199843252441973239303847307721766945031153752535680161 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (2235926755633327525761478542224574975994576970216981061125316413073878199843252441973239303847307721766945031153752535680161 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082F01AtanP5 * (q11EdgeS005G032082F01AtanDown ^ 2)) = q11EdgeS005G032082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082F01AtanDown ^ 2) 5 q11EdgeS005G032082F01AtanP5 q11EdgeS005G032082F01AtanP6 q11EdgeS005G032082F01AtanP5_exact hBridge19
def q11EdgeS005G032082F01AtanSeries : QI := ⟨((5577595910963856887171894943736827554250981883559187348892280375559449772506409718071974235696007655744928407666702954921140237909400781964653931417540893 : Rat) / (385 * 2 ^ 507)), ((5577595911110569925807450429532008972660740020438856995211794738689239112790880970290538153114509156375826722925659797207363731212971743364586019048941283 : Rat) / (385 * 2 ^ 507))⟩
def q11EdgeS005G032082F01AtanShifted : QI := ⟨((4300667080504891178772266221488356891999182069671065864785230700696627391966670217507946509263148155150317677532925437451777978425134063251107732018893654451063911910541 : Rat) / (36716461181640625 * 2 ^ 507)), ((4300667080518882824485898887514417488571891926982219068631397941143461365463674197139191060386971914683264589874863261321007760996085838038877101185893743556606672728947 : Rat) / (36716461181640625 * 2 ^ 507))⟩
def q11EdgeS005G032082F01AtanPositive : QI := ⟨((19864427256316404604121715616384944883858823064850470065115704012265969926879806259725757385981266591391743783937667093924707482831258846171592746381270953441386908388493 : Rat) / (36716461181640625 * 2 ^ 507)), ((19864427256330396249912268166690791529012775477903726886735516710948068789533979866842171096749609375804455038659089359963315400985042080147505953669008705896876659143539 : Rat) / (36716461181640625 * 2 ^ 507))⟩
def q11EdgeS005G032082F01AtanValue : QI := ⟨((1419734893775 : Rat) / 1099511627776), ((1419734893777 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_289dd6ea0e449a0c : q11EdgeS005G032082F01AtanSeries.lo = N3.frac (5577595910963856887171894943736827554250981883559187348892280375559449772506409718071974235696007655744928407666702954921140237909400781964653931417540893) (((385 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G032082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d88369e126ac8d20 : q11EdgeS005G032082F01AtanSeries.hi = N3.frac (5577595911110569925807450429532008972660740020438856995211794738689239112790880970290538153114509156375826722925659797207363731212971743364586019048941283) (((385 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G032082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082F01AtanSeries_exact : atser q11EdgeS005G032082F01AtanRatio = q11EdgeS005G032082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G032082F01AtanRatio q11EdgeS005G032082F01AtanDown q11EdgeS005G032082F01AtanUp q11EdgeS005G032082F01AtanH0 q11EdgeS005G032082F01AtanP6 q11EdgeS005G032082F01AtanSeries
    q11EdgeS005G032082F01AtanDown_exact q11EdgeS005G032082F01AtanUp_exact q11EdgeS005G032082F01AtanH0_exact q11EdgeS005G032082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082F01AtanDown = N3.frac (19016100519) (549755813888) := by simp only [q11EdgeS005G032082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G032082F01AtanUp = N3.frac (38032201039) (1099511627776) := by simp only [q11EdgeS005G032082F01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G032082F01AtanH0 = N3.frac (970478505326488498220684303901127020001347584423948741827218228516998366131261450973493702786173858725059439859394041293) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c12f7ce6ae4f8fd0
  have hBridge7 : q11EdgeS005G032082F01AtanP6 = N3.frac (2235926755633327525761478542224574975994576970216981061125316413073878199843252441973239303847307721766945031153752535680161) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8874734bc2ac062e
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 549755813888 ≤ (19016100519 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G032082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (19016100519 : Int) * (970478505326488498220684303901127020001347584423948741827218228516998366131261450973493702786173858725059439859394041293 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (18454716808817382195461885367949375249732549180863647985489961563628353230510832899981746656795392460925835492616072315657324731067 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G032082F01AtanDown * q11EdgeS005G032082F01AtanH0) = N3.frac (18454716808817382195461885367949375249732549180863647985489961563628353230510832899981746656795392460925835492616072315657324731067) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (19016100519 : Int) * (2235926755633327525761478542224574975994576970216981061125316413073878199843252441973239303847307721766945031153752535680161 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (42518607938244905736329837977004103615564887664528581099078300166693393621382058480455333310001987064645111003967344762545075610103559 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G032082F01AtanDown * q11EdgeS005G032082F01AtanP6) = N3.frac (42518607938244905736329837977004103615564887664528581099078300166693393621382058480455333310001987064645111003967344762545075610103559) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (42518607938244905736329837977004103615564887664528581099078300166693393621382058480455333310001987064645111003967344762545075610103559 : Int) * 1 * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (3270662149095761979717679844384931047351145204963737007621407705130261047798619883111948716153999004972700846459026520195775046931043 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G032082F01AtanDown * q11EdgeS005G032082F01AtanP6) / (13 : Rat)) = N3.frac (3270662149095761979717679844384931047351145204963737007621407705130261047798619883111948716153999004972700846459026520195775046931043) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : ((18454716808817382195461885367949375249732549180863647985489961563628353230510832899981746656795392460925835492616072315657324731067 : Int) * ((1 * 2 ^ 507 : Nat) : Int) - (3270662149095761979717679844384931047351145204963737007621407705130261047798619883111948716153999004972700846459026520195775046931043 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((385 * 2 ^ 507 : Nat) : Int) : Int) = (5577595910963856887171894943736827554250981883559187348892280375559449772506409718071974235696007655744928407666702954921140237909400781964653931417540893 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G032082F01AtanDown * q11EdgeS005G032082F01AtanH0) - ((q11EdgeS005G032082F01AtanDown * q11EdgeS005G032082F01AtanP6) / (13 : Rat))) = N3.frac (5577595910963856887171894943736827554250981883559187348892280375559449772506409718071974235696007655744928407666702954921140237909400781964653931417540893) (((385 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt37 : ((18454716808817382195461885367949375249732549180863647985489961563628353230510832899981746656795392460925835492616072315657324731067 : Int) * ((1 * 2 ^ 507 : Nat) : Int) + (3270662149095761979717679844384931047351145204963737007621407705130261047798619883111948716153999004972700846459026520195775046931043 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((385 * 2 ^ 507 : Nat) : Int) : Int) = (5577595910963856889690304798540564278633595363735584255352662183381527268374893651022275242500944965741128919105282188750119889682851202515400717554444003 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G032082F01AtanDown * q11EdgeS005G032082F01AtanH0) + ((q11EdgeS005G032082F01AtanDown * q11EdgeS005G032082F01AtanP6) / (13 : Rat))) = N3.frac (5577595910963856889690304798540564278633595363735584255352662183381527268374893651022275242500944965741128919105282188750119889682851202515400717554444003) (((385 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((38032201039 : Int) * 549755813888 - (19016100519 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge43 : (q11EdgeS005G032082F01AtanUp - q11EdgeS005G032082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt47 : ((5577595910963856889690304798540564278633595363735584255352662183381527268374893651022275242500944965741128919105282188750119889682851202515400717554444003 : Int) * 1099511627776 + (1 : Int) * ((385 * 2 ^ 507 : Nat) : Int)) * (((385 * 2 ^ 507 : Nat) : Int) : Int) = (5577595911110569925807450429532008972660740020438856995211794738689239112790880970290538153114509156375826722925659797207363731212971743364586019048941283 : Int) * ((385 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G032082F01AtanDown * q11EdgeS005G032082F01AtanH0) + ((q11EdgeS005G032082F01AtanDown * q11EdgeS005G032082F01AtanP6) / (13 : Rat))) + (q11EdgeS005G032082F01AtanUp - q11EdgeS005G032082F01AtanDown)) = N3.frac (5577595911110569925807450429532008972660740020438856995211794738689239112790880970290538153114509156375826722925659797207363731212971743364586019048941283) (((385 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G032082F01AtanSeries.lo = N3.frac (5577595910963856887171894943736827554250981883559187348892280375559449772506409718071974235696007655744928407666702954921140237909400781964653931417540893) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_289dd6ea0e449a0c
  have hBridge52 : q11EdgeS005G032082F01AtanSeries.hi = N3.frac (5577595911110569925807450429532008972660740020438856995211794738689239112790880970290538153114509156375826722925659797207363731212971743364586019048941283) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d88369e126ac8d20
  have hInt53 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt54 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt55 : (5577595910963856887171894943736827554250981883559187348892280375559449772506409718071974235696007655744928407666702954921140237909400781964653931417540893 : Int) * ((385 * 2 ^ 507 : Nat) : Int) = (5577595910963856887171894943736827554250981883559187348892280375559449772506409718071974235696007655744928407666702954921140237909400781964653931417540893 : Int) * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G032082F01AtanDown * q11EdgeS005G032082F01AtanH0) - ((q11EdgeS005G032082F01AtanDown * q11EdgeS005G032082F01AtanP6) / (13 : Rat))) = q11EdgeS005G032082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt58 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt59 : (5577595911110569925807450429532008972660740020438856995211794738689239112790880970290538153114509156375826722925659797207363731212971743364586019048941283 : Int) * ((385 * 2 ^ 507 : Nat) : Int) = (5577595911110569925807450429532008972660740020438856995211794738689239112790880970290538153114509156375826722925659797207363731212971743364586019048941283 : Int) * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G032082F01AtanDown * q11EdgeS005G032082F01AtanH0) + ((q11EdgeS005G032082F01AtanDown * q11EdgeS005G032082F01AtanP6) / (13 : Rat))) + (q11EdgeS005G032082F01AtanUp - q11EdgeS005G032082F01AtanDown)) = q11EdgeS005G032082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ad00574e60ed5c68 : q11EdgeS005G032082F01AtanShifted.lo = N3.frac (4300667080504891178772266221488356891999182069671065864785230700696627391966670217507946509263148155150317677532925437451777978425134063251107732018893654451063911910541) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G032082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6c7b6453db9e368f : q11EdgeS005G032082F01AtanShifted.hi = N3.frac (4300667080518882824485898887514417488571891926982219068631397941143461365463674197139191060386971914683264589874863261321007760996085838038877101185893743556606672728947) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G032082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082F01AtanShifted_exact : atanS q11EdgeS005G032082F01AtanReduced = q11EdgeS005G032082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G032082F01AtanReduced q11EdgeS005G032082F01AtanRatio q11EdgeS005G032082F01AtanIndex q11EdgeS005G032082F01AtanSeries q11EdgeS005G032082F01AtanShifted
    q11EdgeS005G032082F01AtanIndex_exact q11EdgeS005G032082F01AtanRatio_exact q11EdgeS005G032082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G032082F01AtanSeries.lo = N3.frac (5577595910963856887171894943736827554250981883559187348892280375559449772506409718071974235696007655744928407666702954921140237909400781964653931417540893) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_289dd6ea0e449a0c
  have hBridge9 : q11EdgeS005G032082F01AtanSeries.hi = N3.frac (5577595911110569925807450429532008972660740020438856995211794738689239112790880970290538153114509156375826722925659797207363731212971743364586019048941283) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d88369e126ac8d20
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt12 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt13 : ((244978663126864154172 : Int) * ((385 * 2 ^ 507 : Nat) : Int) + (5577595910963856887171894943736827554250981883559187348892280375559449772506409718071974235696007655744928407666702954921140237909400781964653931417540893 : Int) * 1000000000000000000000) * (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) = (4300667080504891178772266221488356891999182069671065864785230700696627391966670217507946509263148155150317677532925437451777978425134063251107732018893654451063911910541 : Int) * 1000000000000000000000 * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G032082F01AtanSeries.lo) = N3.frac (4300667080504891178772266221488356891999182069671065864785230700696627391966670217507946509263148155150317677532925437451777978425134063251107732018893654451063911910541) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt17 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt18 : ((244978663126864154174 : Int) * ((385 * 2 ^ 507 : Nat) : Int) + (5577595911110569925807450429532008972660740020438856995211794738689239112790880970290538153114509156375826722925659797207363731212971743364586019048941283 : Int) * 1000000000000000000000) * (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) = (4300667080518882824485898887514417488571891926982219068631397941143461365463674197139191060386971914683264589874863261321007760996085838038877101185893743556606672728947 : Int) * 1000000000000000000000 * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G032082F01AtanSeries.hi) = N3.frac (4300667080518882824485898887514417488571891926982219068631397941143461365463674197139191060386971914683264589874863261321007760996085838038877101185893743556606672728947) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G032082F01AtanShifted.lo = N3.frac (4300667080504891178772266221488356891999182069671065864785230700696627391966670217507946509263148155150317677532925437451777978425134063251107732018893654451063911910541) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ad00574e60ed5c68
  have hBridge21 : q11EdgeS005G032082F01AtanShifted.hi = N3.frac (4300667080518882824485898887514417488571891926982219068631397941143461365463674197139191060386971914683264589874863261321007760996085838038877101185893743556606672728947) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6c7b6453db9e368f
  have hInt22 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt23 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt24 : (4300667080504891178772266221488356891999182069671065864785230700696627391966670217507946509263148155150317677532925437451777978425134063251107732018893654451063911910541 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) = (4300667080504891178772266221488356891999182069671065864785230700696627391966670217507946509263148155150317677532925437451777978425134063251107732018893654451063911910541 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G032082F01AtanSeries.lo) = q11EdgeS005G032082F01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt27 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt28 : (4300667080518882824485898887514417488571891926982219068631397941143461365463674197139191060386971914683264589874863261321007760996085838038877101185893743556606672728947 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) = (4300667080518882824485898887514417488571891926982219068631397941143461365463674197139191060386971914683264589874863261321007760996085838038877101185893743556606672728947 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G032082F01AtanSeries.hi) = q11EdgeS005G032082F01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G032082F01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_c35a9d207fca517c : q11EdgeS005G032082F01AtanPositive.lo = N3.frac (19864427256316404604121715616384944883858823064850470065115704012265969926879806259725757385981266591391743783937667093924707482831258846171592746381270953441386908388493) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G032082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4e63f481a8348b8d : q11EdgeS005G032082F01AtanPositive.hi = N3.frac (19864427256330396249912268166690791529012775477903726886735516710948068789533979866842171096749609375804455038659089359963315400985042080147505953669008705896876659143539) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G032082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082F01AtanPositive_exact : atanP q11EdgeS005G032082F01AtanMagnitude = q11EdgeS005G032082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G032082F01AtanMagnitude q11EdgeS005G032082F01AtanReduced q11EdgeS005G032082F01AtanShifted q11EdgeS005G032082F01AtanPositive
    q11EdgeS005G032082F01AtanReduced_exact q11EdgeS005G032082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082F01AtanMagnitude = N3.frac (8568961426742487631181) (2459913619230000000000) := by simp only [q11EdgeS005G032082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (2459913619230000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 2459913619230000000000 < (8568961426742487631181 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G032082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G032082F01AtanShifted.lo = N3.frac (4300667080504891178772266221488356891999182069671065864785230700696627391966670217507946509263148155150317677532925437451777978425134063251107732018893654451063911910541) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ad00574e60ed5c68
  have hBridge24 : q11EdgeS005G032082F01AtanShifted.hi = N3.frac (4300667080518882824485898887514417488571891926982219068631397941143461365463674197139191060386971914683264589874863261321007760996085838038877101185893743556606672728947) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6c7b6453db9e368f
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt32 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt33 : ((157079632679489661923 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) - (4300667080518882824485898887514417488571891926982219068631397941143461365463674197139191060386971914683264589874863261321007760996085838038877101185893743556606672728947 : Int) * 100000000000000000000) * (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) = (19864427256316404604121715616384944883858823064850470065115704012265969926879806259725757385981266591391743783937667093924707482831258846171592746381270953441386908388493 : Int) * 100000000000000000000 * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G032082F01AtanShifted.hi) = N3.frac (19864427256316404604121715616384944883858823064850470065115704012265969926879806259725757385981266591391743783937667093924707482831258846171592746381270953441386908388493) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt42 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt43 : ((314159265358979323847 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) - (4300667080504891178772266221488356891999182069671065864785230700696627391966670217507946509263148155150317677532925437451777978425134063251107732018893654451063911910541 : Int) * 200000000000000000000) * (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) = (19864427256330396249912268166690791529012775477903726886735516710948068789533979866842171096749609375804455038659089359963315400985042080147505953669008705896876659143539 : Int) * 200000000000000000000 * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G032082F01AtanShifted.lo) = N3.frac (19864427256330396249912268166690791529012775477903726886735516710948068789533979866842171096749609375804455038659089359963315400985042080147505953669008705896876659143539) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G032082F01AtanPositive.lo = N3.frac (19864427256316404604121715616384944883858823064850470065115704012265969926879806259725757385981266591391743783937667093924707482831258846171592746381270953441386908388493) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c35a9d207fca517c
  have hBridge46 : q11EdgeS005G032082F01AtanPositive.hi = N3.frac (19864427256330396249912268166690791529012775477903726886735516710948068789533979866842171096749609375804455038659089359963315400985042080147505953669008705896876659143539) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4e63f481a8348b8d
  have hInt47 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt48 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt49 : (19864427256316404604121715616384944883858823064850470065115704012265969926879806259725757385981266591391743783937667093924707482831258846171592746381270953441386908388493 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) = (19864427256316404604121715616384944883858823064850470065115704012265969926879806259725757385981266591391743783937667093924707482831258846171592746381270953441386908388493 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G032082F01AtanShifted.hi) = q11EdgeS005G032082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt52 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt53 : (19864427256330396249912268166690791529012775477903726886735516710948068789533979866842171096749609375804455038659089359963315400985042080147505953669008705896876659143539 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) = (19864427256330396249912268166690791529012775477903726886735516710948068789533979866842171096749609375804455038659089359963315400985042080147505953669008705896876659143539 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G032082F01AtanShifted.lo) = q11EdgeS005G032082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G032082F01AtanValue_exact : atanI q11EdgeS005G032082F01AtanArgument = q11EdgeS005G032082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G032082F01AtanArgument q11EdgeS005G032082F01AtanMagnitude q11EdgeS005G032082F01AtanPositive q11EdgeS005G032082F01AtanValue
    q11EdgeS005G032082F01AtanMagnitude_exact q11EdgeS005G032082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082F01AtanArgument = N3.frac (8568961426742487631181) (2459913619230000000000) := by simp only [q11EdgeS005G032082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (2459913619230000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 2459913619230000000000 ≤ (8568961426742487631181 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G032082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G032082F01AtanPositive.lo = N3.frac (19864427256316404604121715616384944883858823064850470065115704012265969926879806259725757385981266591391743783937667093924707482831258846171592746381270953441386908388493) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c35a9d207fca517c
  have hBridge10 : q11EdgeS005G032082F01AtanPositive.hi = N3.frac (19864427256330396249912268166690791529012775477903726886735516710948068789533979866842171096749609375804455038659089359963315400985042080147505953669008705896876659143539) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4e63f481a8348b8d
  have hInt11 : 0 < ((36716461181640625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt12 : (1419734893775 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) ≤ (19864427256316404604121715616384944883858823064850470065115704012265969926879806259725757385981266591391743783937667093924707482831258846171592746381270953441386908388493 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 923991526210549396170710889710487782314278025854360844179413391632567606819579780702104421903701264680104519618654079188566933587444468908683454846828649248127417581568 rfl
  have hInt13 : (19864427256316404604121715616384944883858823064850470065115704012265969926879806259725757385981266591391743783937667093924707482831258846171592746381270953441386908388493 : Int) * 1099511627776 < ((1419734893775 : Int)+1) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 14459985329746660320077800258710235772414813621198616987254512105401264322084225195250764053993187169195522596947637758440200690560088201080714532481171350751872582418431 rfl
  have hBridge14 : (rdn q11EdgeS005G032082F01AtanPositive.lo) = N3.frac (1419734893775) 1099511627776 := root129_rdn_cert (1419734893775 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((36716461181640625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt16 : ((1419734893777 : Int)-1) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) < (19864427256330396249912268166690791529012775477903726886735516710948068789533979866842171096749609375804455038659089359963315400985042080147505953669008705896876659143539 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 923991908688992629171771204340644023814704496177712352935418323647414198581311459094270485571204695030838553012677591868583590953710719956727674462105489213279923339263 rfl
  have hInt17 : (19864427256330396249912268166690791529012775477903726886735516710948068789533979866842171096749609375804455038659089359963315400985042080147505953669008705896876659143539 : Int) * 1099511627776 ≤ (1419734893777 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 14459984947268217087076739944080079530914387150875265478498507173386417730322493516858597990325683738844788563553614245760184033193821950032670312865894510786720076660736 rfl
  have hBridge18 : (rup q11EdgeS005G032082F01AtanPositive.hi) = N3.frac (1419734893777) 1099511627776 := root129_rup_cert (1419734893777 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G032082F01AtanValue.lo = N3.frac (1419734893775) (1099511627776) := by simp only [q11EdgeS005G032082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G032082F01AtanValue.hi = N3.frac (1419734893777) (1099511627776) := by simp only [q11EdgeS005G032082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1419734893775 : Int) * 1099511627776 = (1419734893775 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G032082F01AtanPositive.lo) = q11EdgeS005G032082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1419734893777 : Int) * 1099511627776 = (1419734893777 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G032082F01AtanPositive.hi) = q11EdgeS005G032082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G032082F01 : EV := ⟨⟨((-360235319347 : Rat) / 1099511627776), ((-22514707459 : Rat) / 68719476736)⟩, ⟨((440989268447 : Rat) / 1099511627776), ((13780914639 : Rat) / 34359738368)⟩, ⟨((1419734893775 : Rat) / 1099511627776), ((1419734893777 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G032082F01AtU_exact : edge q11EdgeS005G032082F01U q11EdgeS005G032082Y = q11EdgeS005G032082F01 := by
  refine q11Edge082_exact q11EdgeS005G032082F01U q11EdgeS005G032082Y q11EdgeS005G032082F01LogArgument q11EdgeS005G032082F01AtanArgument q11EdgeS005G032082F01LogValue q11EdgeS005G032082F01AtanValue q11EdgeS005G032082F01
    q11EdgeS005G032082F01LogArgument_exact q11EdgeS005G032082F01AtanArgument_exact q11EdgeS005G032082F01LogValue_exact q11EdgeS005G032082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082F01U = N3.frac (8568961426742487631181) (5969507650572297845000) := by simp only [q11EdgeS005G032082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G032082Y = N3.frac (2148396174000000) (5213543799626461) := by simp only [q11EdgeS005G032082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (5969507650572297845000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 5969507650572297845000 ≤ (8568961426742487631181 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G032082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (5213543799626461 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 5213543799626461 ≤ (2148396174000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G032082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G032082F01LogValue.lo = N3.frac (440989268447) (549755813888) := by simp only [q11EdgeS005G032082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G032082F01LogValue.hi = N3.frac (13780914639) (17179869184) := by simp only [q11EdgeS005G032082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (440989268447 : Int) * (1099511627776 : Int) = (440989268447 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082F01LogValue.lo) = N3.frac (440989268447) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (13780914639 : Int) * (34359738368 : Int) = (13780914639 : Int) * 2 * 17179869184 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082F01LogValue.hi) = N3.frac (13780914639) (34359738368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G032082F01AtanValue.lo = N3.frac (1419734893775) (1099511627776) := by simp only [q11EdgeS005G032082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G032082F01AtanValue.hi = N3.frac (1419734893777) (1099511627776) := by simp only [q11EdgeS005G032082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((440989268447 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-658522359329 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082F01LogValue.lo) - (1 : Rat)) = N3.frac (-658522359329) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (6563543073902032621528646942720000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (8568961426742487631181 : Int) * (-658522359329 : Int) * (6563543073902032621528646942720000 : Int) = (-5642852695737656949811912506637549 : Int) * 5969507650572297845000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G032082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082F01LogValue.lo) - (1 : Rat))) = N3.frac (-5642852695737656949811912506637549) (6563543073902032621528646942720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (5213543799626461 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (44784000231318454022438912 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (2148396174000000 : Int) * (1419734893775 : Int) * (44784000231318454022438912 : Int) = (23829320420941456381640625 : Int) * 5213543799626461 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G032082Y * q11EdgeS005G032082F01AtanValue.lo) = N3.frac (23829320420941456381640625) (44784000231318454022438912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (6563543073902032621528646942720000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (44784000231318454022438912 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (6563543073902032621528646942720000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-5642852695737656949811912506637549 : Int) * 44784000231318454022438912 + (23829320420941456381640625 : Int) * 6563543073902032621528646942720000) * (6563543073902032621528646942720000 : Int) = (-2150427494844477102518662506637549 : Int) * 6563543073902032621528646942720000 * 44784000231318454022438912 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G032082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G032082Y * q11EdgeS005G032082F01AtanValue.lo)) = N3.frac (-2150427494844477102518662506637549) (6563543073902032621528646942720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((13780914639 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (-20578823729 : Int) * 34359738368 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082F01LogValue.hi) - (1 : Rat)) = N3.frac (-20578823729) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (205110721059438519422770216960000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (8568961426742487631181 : Int) * (-20578823729 : Int) * (205110721059438519422770216960000 : Int) = (-176339146741533999637036563093949 : Int) * 5969507650572297845000 * 34359738368 := by decide +kernel
  have hBridge67 : (q11EdgeS005G032082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082F01LogValue.hi) - (1 : Rat))) = N3.frac (-176339146741533999637036563093949) (205110721059438519422770216960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (5213543799626461 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (44784000231318454022438912 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (2148396174000000 : Int) * (1419734893777 : Int) * (44784000231318454022438912 : Int) = (23829320420975025071859375 : Int) * 5213543799626461 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G032082Y * q11EdgeS005G032082F01AtanValue.hi) = N3.frac (23829320420975025071859375) (44784000231318454022438912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (205110721059438519422770216960000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (44784000231318454022438912 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (205110721059438519422770216960000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-176339146741533999637036563093949 : Int) * 44784000231318454022438912 + (23829320420975025071859375 : Int) * 205110721059438519422770216960000) * (205110721059438519422770216960000 : Int) = (-67200859213468384807920625593949 : Int) * 205110721059438519422770216960000 * 44784000231318454022438912 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G032082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G032082Y * q11EdgeS005G032082F01AtanValue.hi)) = N3.frac (-67200859213468384807920625593949) (205110721059438519422770216960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (6563543073902032621528646942720000 : Nat) := by decide +kernel
  have hInt79 : (-360235319347 : Int) * 6563543073902032621528646942720000 ≤ (-2150427494844477102518662506637549 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-2150427494844477102518662506637549 : Int) * 1099511627776 < ((-360235319347 : Int)+1) * 6563543073902032621528646942720000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G032082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G032082Y * q11EdgeS005G032082F01AtanValue.lo))) = N3.frac (-360235319347) 1099511627776 := root129_rdn_cert (-360235319347 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (205110721059438519422770216960000 : Nat) := by decide +kernel
  have hInt83 : ((-360235319344 : Int)-1) * 205110721059438519422770216960000 < (-67200859213468384807920625593949 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-67200859213468384807920625593949 : Int) * 1099511627776 ≤ (-360235319344 : Int) * 205110721059438519422770216960000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G032082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G032082Y * q11EdgeS005G032082F01AtanValue.hi))) = N3.frac (-360235319344) 1099511627776 := root129_rup_cert (-360235319344 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G032082F01.g.lo = N3.frac (-360235319347) (1099511627776) := by simp only [q11EdgeS005G032082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-360235319347 : Int) * 1099511627776 = (-360235319347 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G032082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G032082Y * q11EdgeS005G032082F01AtanValue.lo))) = q11EdgeS005G032082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G032082F01.g.hi = N3.frac (-22514707459) (68719476736) := by simp only [q11EdgeS005G032082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-360235319344 : Int) * 68719476736 = (-22514707459 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G032082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G032082Y * q11EdgeS005G032082F01AtanValue.hi))) = q11EdgeS005G032082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G032082F01.l.lo = N3.frac (440989268447) (1099511627776) := by simp only [q11EdgeS005G032082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (440989268447 : Int) * 1099511627776 = (440989268447 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082F01LogValue.lo) = q11EdgeS005G032082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G032082F01.l.hi = N3.frac (13780914639) (34359738368) := by simp only [q11EdgeS005G032082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (13780914639 : Int) * 34359738368 = (13780914639 : Int) * 34359738368 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082F01LogValue.hi) = q11EdgeS005G032082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G032082F01.a.lo = N3.frac (1419734893775) (1099511627776) := by simp only [q11EdgeS005G032082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1419734893775 : Int) * 1099511627776 = (1419734893775 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G032082F01AtanValue.lo = q11EdgeS005G032082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G032082F01.a.hi = N3.frac (1419734893777) (1099511627776) := by simp only [q11EdgeS005G032082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (1419734893777 : Int) * 1099511627776 = (1419734893777 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G032082F01AtanValue.hi = q11EdgeS005G032082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G032082F01_exact : edge (q11EdgeS005G032082X + frequencyEdge 1) q11EdgeS005G032082Y = q11EdgeS005G032082F01 := by
  rw [q11EdgeS005G032082F01U_exact]
  exact q11EdgeS005G032082F01AtU_exact

end Li2Lean.P0.Q11Data
end
