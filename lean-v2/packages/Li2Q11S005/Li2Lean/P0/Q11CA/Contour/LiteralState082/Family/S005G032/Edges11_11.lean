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

def q11EdgeS005G032082F02U : Rat := ((14538469077314785476181 : Rat) / 5969507650572297845000)
def q11EdgeS005G032082F02LogArgument : Rat := ((217418258126111467177584367005888498918344761 : Rat) / 35635021590241195227939553323391644025000000)
def q11EdgeS005G032082F02AtanArgument : Rat := ((14538469077314785476181 : Rat) / 2459913619230000000000)
theorem q11EdgeS005G032082F02U_exact : q11EdgeS005G032082X + frequencyEdge 2 = q11EdgeS005G032082F02U := by
  have hBridge1 : q11EdgeS005G032082X = N3.frac (-385300049115959136319) (5969507650572297845000) := by simp only [q11EdgeS005G032082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-385300049115959136319 : Int) * 2 + (5 : Int) * 5969507650572297845000) * (5969507650572297845000 : Int) = (14538469077314785476181 : Int) * 5969507650572297845000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G032082X + frequencyEdge 2) = N3.frac (14538469077314785476181) (5969507650572297845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G032082F02U = N3.frac (14538469077314785476181) (5969507650572297845000) := by simp only [q11EdgeS005G032082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (14538469077314785476181 : Int) * 5969507650572297845000 = (14538469077314785476181 : Int) * 5969507650572297845000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G032082X + frequencyEdge 2) = q11EdgeS005G032082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G032082F02LogArgument_exact : q11EdgeS005G032082F02U ^ 2 + q11EdgeS005G032082Y ^ 2 = q11EdgeS005G032082F02LogArgument := by
  have hBridge1 : q11EdgeS005G032082F02U = N3.frac (14538469077314785476181) (5969507650572297845000) := by simp only [q11EdgeS005G032082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (35635021590241195227939553323391644025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (14538469077314785476181 : Int) * (14538469077314785476181 : Int) * (35635021590241195227939553323391644025000000 : Int) = (211367083112038229751791467005888498918344761 : Int) * 5969507650572297845000 * 5969507650572297845000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082F02U * q11EdgeS005G032082F02U) = N3.frac (211367083112038229751791467005888498918344761) (35635021590241195227939553323391644025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082F02U ^ 2) = (q11EdgeS005G032082F02U * q11EdgeS005G032082F02U) := pow_two q11EdgeS005G032082F02U
  have hBridge8 : (q11EdgeS005G032082F02U ^ 2) = N3.frac (211367083112038229751791467005888498918344761) (35635021590241195227939553323391644025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((211367083112038229751791467005888498918344761 : Int) * 27181038950623516125123131384521 + (4615606120457838276000000000000 : Int) * 35635021590241195227939553323391644025000000) * (35635021590241195227939553323391644025000000 : Int) = (217418258126111467177584367005888498918344761 : Int) * 35635021590241195227939553323391644025000000 * 27181038950623516125123131384521 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G032082F02U ^ 2) + (q11EdgeS005G032082Y ^ 2)) = N3.frac (217418258126111467177584367005888498918344761) (35635021590241195227939553323391644025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G032082F02LogArgument = N3.frac (217418258126111467177584367005888498918344761) (35635021590241195227939553323391644025000000) := by simp only [q11EdgeS005G032082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (35635021590241195227939553323391644025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (35635021590241195227939553323391644025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (217418258126111467177584367005888498918344761 : Int) * 35635021590241195227939553323391644025000000 = (217418258126111467177584367005888498918344761 : Int) * 35635021590241195227939553323391644025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G032082F02U ^ 2) + (q11EdgeS005G032082Y ^ 2)) = q11EdgeS005G032082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G032082F02AtanArgument_exact : q11EdgeS005G032082F02U / q11EdgeS005G032082Y = q11EdgeS005G032082F02AtanArgument := by
  have hBridge1 : q11EdgeS005G032082F02U = N3.frac (14538469077314785476181) (5969507650572297845000) := by simp only [q11EdgeS005G032082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082Y = N3.frac (2148396174000000) (5213543799626461) := by simp only [q11EdgeS005G032082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5213543799626461 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2459913619230000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2148396174000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (14538469077314785476181 : Int) * 5213543799626461 * (2459913619230000000000 : Int) = (14538469077314785476181 : Int) * 5969507650572297845000 * (2148396174000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082F02U / q11EdgeS005G032082Y) = N3.frac (14538469077314785476181) (2459913619230000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G032082F02AtanArgument = N3.frac (14538469077314785476181) (2459913619230000000000) := by simp only [q11EdgeS005G032082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (2459913619230000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2459913619230000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (14538469077314785476181 : Int) * 2459913619230000000000 = (14538469077314785476181 : Int) * 2459913619230000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G032082F02U / q11EdgeS005G032082Y) = q11EdgeS005G032082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G032082F02LogK : Int := 3
def q11EdgeS005G032082F02LogDown : Rat := ((419274866817 : Rat) / 549755813888)
def q11EdgeS005G032082F02LogUp : Rat := ((838549733635 : Rat) / 1099511627776)
def q11EdgeS005G032082F02LogY : Rat := ((-130480947071 : Rat) / 969030680705)
theorem q11EdgeS005G032082F02LogK_exact : logRed q11EdgeS005G032082F02LogArgument = q11EdgeS005G032082F02LogK := by
  have hBridge1 : q11EdgeS005G032082F02LogArgument = N3.frac (217418258126111467177584367005888498918344761) (35635021590241195227939553323391644025000000) := by simp only [q11EdgeS005G032082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (35635021590241195227939553323391644025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (13094893541253399433231077789102248100096841 : Int) * 217418258126111467177584367005888498918344761 + (-79895249589686333214789444074252659080138861 : Int) * 35635021590241195227939553323391644025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G032082F02LogArgument.num = (217418258126111467177584367005888498918344761 : Int) ∧ q11EdgeS005G032082F02LogArgument.den = (35635021590241195227939553323391644025000000 : Nat) := N3.canonical hInt2 (13094893541253399433231077789102248100096841) (-79895249589686333214789444074252659080138861) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 217418258126111467177584367005888498918344761 := by decide +kernel
  have hInt6 : (217418258126111467177584367005888498918344761 : Nat) < 2 ^ (147 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 217418258126111467177584367005888498918344761 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 35635021590241195227939553323391644025000000 := by decide +kernel
  have hInt9 : (35635021590241195227939553323391644025000000 : Nat) < 2 ^ (144 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 35635021590241195227939553323391644025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (35635021590241195227939553323391644025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (285080172721929561823516426587133152200000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (217418258126111467177584367005888498918344761 : Int) * 1 * (285080172721929561823516426587133152200000000 : Int) = (217418258126111467177584367005888498918344761 : Int) * 35635021590241195227939553323391644025000000 * (8 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G032082F02LogArgument / pow2z (3 : Int)) = N3.frac (217418258126111467177584367005888498918344761) (285080172721929561823516426587133152200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (285080172721929561823516426587133152200000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (217418258126111467177584367005888498918344761 : Int) * 3 ≤ (4 : Int) * 285080172721929561823516426587133152200000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G032082F02LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (285080172721929561823516426587133152200000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 285080172721929561823516426587133152200000000 ≤ (217418258126111467177584367005888498918344761 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G032082F02LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 144 = 3 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G032082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G032082F02LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 217418258126111467177584367005888498918344761 : Int) - (Nat.log2 35635021590241195227939553323391644025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G032082F02LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS005G032082F02LogDown_exact : rdn (q11EdgeS005G032082F02LogArgument / pow2z q11EdgeS005G032082F02LogK) = q11EdgeS005G032082F02LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G032082F02LogK = pow2z (3 : Int) := by simp only [q11EdgeS005G032082F02LogK]
  have hBridge8 : pow2z q11EdgeS005G032082F02LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082F02LogArgument = N3.frac (217418258126111467177584367005888498918344761) (35635021590241195227939553323391644025000000) := by simp only [q11EdgeS005G032082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (35635021590241195227939553323391644025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (285080172721929561823516426587133152200000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (217418258126111467177584367005888498918344761 : Int) * 1 * (285080172721929561823516426587133152200000000 : Int) = (217418258126111467177584367005888498918344761 : Int) * 35635021590241195227939553323391644025000000 * (8 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082F02LogArgument / pow2z q11EdgeS005G032082F02LogK) = N3.frac (217418258126111467177584367005888498918344761) (285080172721929561823516426587133152200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (285080172721929561823516426587133152200000000 : Nat) := by decide +kernel
  have hInt17 : (838549733634 : Int) * 285080172721929561823516426587133152200000000 ≤ (217418258126111467177584367005888498918344761 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (217418258126111467177584367005888498918344761 : Int) * 1099511627776 < ((838549733634 : Int)+1) * 285080172721929561823516426587133152200000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G032082F02LogArgument / pow2z q11EdgeS005G032082F02LogK)) = N3.frac (838549733634) 1099511627776 := root129_rdn_cert (838549733634 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G032082F02LogDown = N3.frac (419274866817) (549755813888) := by simp only [q11EdgeS005G032082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (838549733634 : Int) * 549755813888 = (419274866817 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G032082F02LogArgument / pow2z q11EdgeS005G032082F02LogK)) = q11EdgeS005G032082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G032082F02LogUp_exact : rup (q11EdgeS005G032082F02LogArgument / pow2z q11EdgeS005G032082F02LogK) = q11EdgeS005G032082F02LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G032082F02LogK = pow2z (3 : Int) := by simp only [q11EdgeS005G032082F02LogK]
  have hBridge8 : pow2z q11EdgeS005G032082F02LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082F02LogArgument = N3.frac (217418258126111467177584367005888498918344761) (35635021590241195227939553323391644025000000) := by simp only [q11EdgeS005G032082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (35635021590241195227939553323391644025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (285080172721929561823516426587133152200000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (217418258126111467177584367005888498918344761 : Int) * 1 * (285080172721929561823516426587133152200000000 : Int) = (217418258126111467177584367005888498918344761 : Int) * 35635021590241195227939553323391644025000000 * (8 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082F02LogArgument / pow2z q11EdgeS005G032082F02LogK) = N3.frac (217418258126111467177584367005888498918344761) (285080172721929561823516426587133152200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (285080172721929561823516426587133152200000000 : Nat) := by decide +kernel
  have hInt17 : ((838549733635 : Int)-1) * 285080172721929561823516426587133152200000000 < (217418258126111467177584367005888498918344761 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (217418258126111467177584367005888498918344761 : Int) * 1099511627776 ≤ (838549733635 : Int) * 285080172721929561823516426587133152200000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G032082F02LogArgument / pow2z q11EdgeS005G032082F02LogK)) = N3.frac (838549733635) 1099511627776 := root129_rup_cert (838549733635 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G032082F02LogUp = N3.frac (838549733635) (1099511627776) := by simp only [q11EdgeS005G032082F02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (838549733635 : Int) * 1099511627776 = (838549733635 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G032082F02LogArgument / pow2z q11EdgeS005G032082F02LogK)) = q11EdgeS005G032082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G032082F02LogY_exact : logCoordinate q11EdgeS005G032082F02LogDown = q11EdgeS005G032082F02LogY := by
  have hBridge1 : q11EdgeS005G032082F02LogDown = N3.frac (419274866817) (549755813888) := by simp only [q11EdgeS005G032082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((419274866817 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-130480947071 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G032082F02LogDown - (1 : Rat)) = N3.frac (-130480947071) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((419274866817 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (969030680705 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G032082F02LogDown + (1 : Rat)) = N3.frac (969030680705) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (969030680705 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (969030680705 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-130480947071 : Int) * 549755813888 * (969030680705 : Int) = (-130480947071 : Int) * 549755813888 * (969030680705 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G032082F02LogDown - (1 : Rat)) / (q11EdgeS005G032082F02LogDown + (1 : Rat))) = N3.frac (-130480947071) (969030680705) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G032082F02LogDown = ((q11EdgeS005G032082F02LogDown - (1 : Rat)) / (q11EdgeS005G032082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G032082F02LogDown = N3.frac (-130480947071) (969030680705) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G032082F02LogY = N3.frac (-130480947071) (969030680705) := by simp only [q11EdgeS005G032082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (969030680705 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (969030680705 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-130480947071 : Int) * 969030680705 = (-130480947071 : Int) * 969030680705 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G032082F02LogDown = q11EdgeS005G032082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G032082F02LogH0 : Rat := ((509042542483192335807110291180696791837702878983966303704056540617132305507800761588759775126218601580637796470157507614588 : Rat) / 505951060184257121340521591174351470550521476071138795896715012307671694073393415739090518630776113454915115915204033203125)
def q11EdgeS005G032082F02LogH1 : Rat := ((181581903150788713324200496557401767437438751223919698106939735700202293278434402732692254892524743 : Rat) / 538807280199977224761821556581675616185789208823302924930695293684183027914363137786060840333203125)
def q11EdgeS005G032082F02LogH2 : Rat := ((116266910293754832808330952259138282865897288038177856373363453826056980448 : Rat) / 573797167439021779707434373721557215568554272215337635445725338900825203125)
def q11EdgeS005G032082F02LogH3 : Rat := ((88543449682516243251545621364775932161500415614703 : Rat) / 611059281231030985442611272994082173245801478483125)
def q11EdgeS005G032082F02LogH4 : Rat := ((10482452559560458183578644 : Rat) / 92963025554611970270405475)
def q11EdgeS005G032082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G032082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G032082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G032082F02LogP1 : Rat := ((17025277548545103479041 : Rat) / 939020460147595659297025)
def q11EdgeS005G032082F02LogP2 : Rat := ((289860075604993968350403989545798601926279681 : Rat) / 881759424575802287795975862906323482317173850625)
def q11EdgeS005G032082F02LogP3 : Rat := ((4934948237417290061678925144965337513564540015412631086319087665921 : Rat) / 827990140604649032766860568140775202840626655433387641335822999856890625)
def q11EdgeS005G032082F02LogP4 : Rat := ((84018863429732819447209155120458421577962529317349061281007498168776527907046609433461761 : Rat) / 777499682828249963581272087419445333601427429759455880130873439659715768996195004020289812890625)
def q11EdgeS005G032082F02LogP5 : Rat := ((1430444469204507421333925805254161613252952307008889579653636009456194830594643592537633052531365163921338451201 : Rat) / 730088109933992960087332743397332569336971826942480224959184721944692199240105939017446635830845762561205073470712890625)
def q11EdgeS005G032082F02LogP6 : Rat := ((24353714105988017877574196803979324729125559089861108232603199606742278615356696821739684203436658493753583033968191778954911704778241 : Rat) / 685567672938506474948595391176620024815732387463614430651400499620386269445516378039519623781719585398717346105038168360412410739230293212890625)
theorem q11EdgeS005G032082F02LogH6_exact : hsum (q11EdgeS005G032082F02LogY ^ 2) 6 0 = q11EdgeS005G032082F02LogH6 := by
  have hBridge1 : q11EdgeS005G032082F02LogY = N3.frac (-130480947071) (969030680705) := by simp only [q11EdgeS005G032082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (969030680705 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (969030680705 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (939020460147595659297025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-130480947071 : Int) * (-130480947071 : Int) * (939020460147595659297025 : Int) = (17025277548545103479041 : Int) * 969030680705 * 969030680705 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082F02LogY * q11EdgeS005G032082F02LogY) = N3.frac (17025277548545103479041) (939020460147595659297025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082F02LogY ^ 2) = (q11EdgeS005G032082F02LogY * q11EdgeS005G032082F02LogY) := pow_two q11EdgeS005G032082F02LogY
  have hBridge8 : (q11EdgeS005G032082F02LogY ^ 2) = N3.frac (17025277548545103479041) (939020460147595659297025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082F02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G032082F02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G032082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G032082F02LogH5_exact : hsum (q11EdgeS005G032082F02LogY ^ 2) 5 1 = q11EdgeS005G032082F02LogH5 := by
  have hBridge1 : q11EdgeS005G032082F02LogY = N3.frac (-130480947071) (969030680705) := by simp only [q11EdgeS005G032082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (969030680705 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (969030680705 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (939020460147595659297025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-130480947071 : Int) * (-130480947071 : Int) * (939020460147595659297025 : Int) = (17025277548545103479041 : Int) * 969030680705 * 969030680705 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082F02LogY * q11EdgeS005G032082F02LogY) = N3.frac (17025277548545103479041) (939020460147595659297025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082F02LogY ^ 2) = (q11EdgeS005G032082F02LogY * q11EdgeS005G032082F02LogY) := pow_two q11EdgeS005G032082F02LogY
  have hBridge8 : (q11EdgeS005G032082F02LogY ^ 2) = N3.frac (17025277548545103479041) (939020460147595659297025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082F02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G032082F02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G032082F02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G032082F02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (939020460147595659297025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (17025277548545103479041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 939020460147595659297025 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G032082F02LogY ^ 2) * q11EdgeS005G032082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G032082F02LogY ^ 2) * q11EdgeS005G032082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G032082F02LogY ^ 2) * q11EdgeS005G032082F02LogH6)) = q11EdgeS005G032082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G032082F02LogY ^ 2) 5 0 q11EdgeS005G032082F02LogH6 q11EdgeS005G032082F02LogH5 q11EdgeS005G032082F02LogH6_exact hBridge32
theorem q11EdgeS005G032082F02LogH4_exact : hsum (q11EdgeS005G032082F02LogY ^ 2) 4 2 = q11EdgeS005G032082F02LogH4 := by
  have hBridge1 : q11EdgeS005G032082F02LogY = N3.frac (-130480947071) (969030680705) := by simp only [q11EdgeS005G032082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (969030680705 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (969030680705 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (939020460147595659297025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-130480947071 : Int) * (-130480947071 : Int) * (939020460147595659297025 : Int) = (17025277548545103479041 : Int) * 969030680705 * 969030680705 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082F02LogY * q11EdgeS005G032082F02LogY) = N3.frac (17025277548545103479041) (939020460147595659297025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082F02LogY ^ 2) = (q11EdgeS005G032082F02LogY * q11EdgeS005G032082F02LogY) := pow_two q11EdgeS005G032082F02LogY
  have hBridge8 : (q11EdgeS005G032082F02LogY ^ 2) = N3.frac (17025277548545103479041) (939020460147595659297025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082F02LogH4 = N3.frac (10482452559560458183578644) (92963025554611970270405475) := by simp only [q11EdgeS005G032082F02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G032082F02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G032082F02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (939020460147595659297025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (10329225061623552252267275 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (17025277548545103479041 : Int) * (1 : Int) * (10329225061623552252267275 : Int) = (17025277548545103479041 : Int) * 939020460147595659297025 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G032082F02LogY ^ 2) * q11EdgeS005G032082F02LogH5) = N3.frac (17025277548545103479041) (10329225061623552252267275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (10329225061623552252267275 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (92963025554611970270405475 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 10329225061623552252267275 + (17025277548545103479041 : Int) * 9) * (92963025554611970270405475 : Int) = (10482452559560458183578644 : Int) * 9 * 10329225061623552252267275 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G032082F02LogY ^ 2) * q11EdgeS005G032082F02LogH5)) = N3.frac (10482452559560458183578644) (92963025554611970270405475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (92963025554611970270405475 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (92963025554611970270405475 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (10482452559560458183578644 : Int) * 92963025554611970270405475 = (10482452559560458183578644 : Int) * 92963025554611970270405475 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G032082F02LogY ^ 2) * q11EdgeS005G032082F02LogH5)) = q11EdgeS005G032082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G032082F02LogY ^ 2) 4 1 q11EdgeS005G032082F02LogH5 q11EdgeS005G032082F02LogH4 q11EdgeS005G032082F02LogH5_exact hBridge32
theorem q11EdgeS005G032082F02LogH3_exact : hsum (q11EdgeS005G032082F02LogY ^ 2) 3 3 = q11EdgeS005G032082F02LogH3 := by
  have hBridge1 : q11EdgeS005G032082F02LogY = N3.frac (-130480947071) (969030680705) := by simp only [q11EdgeS005G032082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (969030680705 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (969030680705 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (939020460147595659297025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-130480947071 : Int) * (-130480947071 : Int) * (939020460147595659297025 : Int) = (17025277548545103479041 : Int) * 969030680705 * 969030680705 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082F02LogY * q11EdgeS005G032082F02LogY) = N3.frac (17025277548545103479041) (939020460147595659297025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082F02LogY ^ 2) = (q11EdgeS005G032082F02LogY * q11EdgeS005G032082F02LogY) := pow_two q11EdgeS005G032082F02LogY
  have hBridge8 : (q11EdgeS005G032082F02LogY ^ 2) = N3.frac (17025277548545103479041) (939020460147595659297025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082F02LogH3 = N3.frac (88543449682516243251545621364775932161500415614703) (611059281231030985442611272994082173245801478483125) := by simp only [q11EdgeS005G032082F02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G032082F02LogH4 = N3.frac (10482452559560458183578644) (92963025554611970270405475) := by simp only [q11EdgeS005G032082F02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (939020460147595659297025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (92963025554611970270405475 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (87294183033004426491801610427726024749400211211875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (17025277548545103479041 : Int) * (10482452559560458183578644 : Int) * (87294183033004426491801610427726024749400211211875 : Int) = (178466664215973822820572991007129630300029200404 : Int) * 939020460147595659297025 * 92963025554611970270405475 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G032082F02LogY ^ 2) * q11EdgeS005G032082F02LogH4) = N3.frac (178466664215973822820572991007129630300029200404) (87294183033004426491801610427726024749400211211875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (87294183033004426491801610427726024749400211211875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (611059281231030985442611272994082173245801478483125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 87294183033004426491801610427726024749400211211875 + (178466664215973822820572991007129630300029200404 : Int) * 7) * (611059281231030985442611272994082173245801478483125 : Int) = (88543449682516243251545621364775932161500415614703 : Int) * 7 * 87294183033004426491801610427726024749400211211875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G032082F02LogY ^ 2) * q11EdgeS005G032082F02LogH4)) = N3.frac (88543449682516243251545621364775932161500415614703) (611059281231030985442611272994082173245801478483125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (611059281231030985442611272994082173245801478483125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (611059281231030985442611272994082173245801478483125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (88543449682516243251545621364775932161500415614703 : Int) * 611059281231030985442611272994082173245801478483125 = (88543449682516243251545621364775932161500415614703 : Int) * 611059281231030985442611272994082173245801478483125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G032082F02LogY ^ 2) * q11EdgeS005G032082F02LogH4)) = q11EdgeS005G032082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G032082F02LogY ^ 2) 3 2 q11EdgeS005G032082F02LogH4 q11EdgeS005G032082F02LogH3 q11EdgeS005G032082F02LogH4_exact hBridge32
theorem q11EdgeS005G032082F02LogH2_exact : hsum (q11EdgeS005G032082F02LogY ^ 2) 2 4 = q11EdgeS005G032082F02LogH2 := by
  have hBridge1 : q11EdgeS005G032082F02LogY = N3.frac (-130480947071) (969030680705) := by simp only [q11EdgeS005G032082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (969030680705 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (969030680705 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (939020460147595659297025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-130480947071 : Int) * (-130480947071 : Int) * (939020460147595659297025 : Int) = (17025277548545103479041 : Int) * 969030680705 * 969030680705 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082F02LogY * q11EdgeS005G032082F02LogY) = N3.frac (17025277548545103479041) (939020460147595659297025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082F02LogY ^ 2) = (q11EdgeS005G032082F02LogY * q11EdgeS005G032082F02LogY) := pow_two q11EdgeS005G032082F02LogY
  have hBridge8 : (q11EdgeS005G032082F02LogY ^ 2) = N3.frac (17025277548545103479041) (939020460147595659297025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082F02LogH2 = N3.frac (116266910293754832808330952259138282865897288038177856373363453826056980448) (573797167439021779707434373721557215568554272215337635445725338900825203125) := by simp only [q11EdgeS005G032082F02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G032082F02LogH3 = N3.frac (88543449682516243251545621364775932161500415614703) (611059281231030985442611272994082173245801478483125) := by simp only [q11EdgeS005G032082F02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (939020460147595659297025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (611059281231030985442611272994082173245801478483125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (573797167439021779707434373721557215568554272215337635445725338900825203125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (17025277548545103479041 : Int) * (88543449682516243251545621364775932161500415614703 : Int) * (573797167439021779707434373721557215568554272215337635445725338900825203125 : Int) = (1507476805950476866844077514826839752186433595110329284218386045891939823 : Int) * 939020460147595659297025 * 611059281231030985442611272994082173245801478483125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G032082F02LogY ^ 2) * q11EdgeS005G032082F02LogH3) = N3.frac (1507476805950476866844077514826839752186433595110329284218386045891939823) (573797167439021779707434373721557215568554272215337635445725338900825203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (573797167439021779707434373721557215568554272215337635445725338900825203125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (573797167439021779707434373721557215568554272215337635445725338900825203125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 573797167439021779707434373721557215568554272215337635445725338900825203125 + (1507476805950476866844077514826839752186433595110329284218386045891939823 : Int) * 5) * (573797167439021779707434373721557215568554272215337635445725338900825203125 : Int) = (116266910293754832808330952259138282865897288038177856373363453826056980448 : Int) * 5 * 573797167439021779707434373721557215568554272215337635445725338900825203125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G032082F02LogY ^ 2) * q11EdgeS005G032082F02LogH3)) = N3.frac (116266910293754832808330952259138282865897288038177856373363453826056980448) (573797167439021779707434373721557215568554272215337635445725338900825203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (573797167439021779707434373721557215568554272215337635445725338900825203125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (573797167439021779707434373721557215568554272215337635445725338900825203125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (116266910293754832808330952259138282865897288038177856373363453826056980448 : Int) * 573797167439021779707434373721557215568554272215337635445725338900825203125 = (116266910293754832808330952259138282865897288038177856373363453826056980448 : Int) * 573797167439021779707434373721557215568554272215337635445725338900825203125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G032082F02LogY ^ 2) * q11EdgeS005G032082F02LogH3)) = q11EdgeS005G032082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G032082F02LogY ^ 2) 2 3 q11EdgeS005G032082F02LogH3 q11EdgeS005G032082F02LogH2 q11EdgeS005G032082F02LogH3_exact hBridge32
theorem q11EdgeS005G032082F02LogH1_exact : hsum (q11EdgeS005G032082F02LogY ^ 2) 1 5 = q11EdgeS005G032082F02LogH1 := by
  have hBridge1 : q11EdgeS005G032082F02LogY = N3.frac (-130480947071) (969030680705) := by simp only [q11EdgeS005G032082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (969030680705 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (969030680705 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (939020460147595659297025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-130480947071 : Int) * (-130480947071 : Int) * (939020460147595659297025 : Int) = (17025277548545103479041 : Int) * 969030680705 * 969030680705 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082F02LogY * q11EdgeS005G032082F02LogY) = N3.frac (17025277548545103479041) (939020460147595659297025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082F02LogY ^ 2) = (q11EdgeS005G032082F02LogY * q11EdgeS005G032082F02LogY) := pow_two q11EdgeS005G032082F02LogY
  have hBridge8 : (q11EdgeS005G032082F02LogY ^ 2) = N3.frac (17025277548545103479041) (939020460147595659297025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082F02LogH1 = N3.frac (181581903150788713324200496557401767437438751223919698106939735700202293278434402732692254892524743) (538807280199977224761821556581675616185789208823302924930695293684183027914363137786060840333203125) := by simp only [q11EdgeS005G032082F02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G032082F02LogH2 = N3.frac (116266910293754832808330952259138282865897288038177856373363453826056980448) (573797167439021779707434373721557215568554272215337635445725338900825203125) := by simp only [q11EdgeS005G032082F02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (939020460147595659297025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (573797167439021779707434373721557215568554272215337635445725338900825203125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (538807280199977224761821556581675616185789208823302924930695293684183027914363137786060840333203125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (17025277548545103479041 : Int) * (116266910293754832808330952259138282865897288038177856373363453826056980448 : Int) * (538807280199977224761821556581675616185789208823302924930695293684183027914363137786060840333203125 : Int) = (1979476417462971736926644363509895375509014949485389796707971138807950640313356804005308114790368 : Int) * 939020460147595659297025 * 573797167439021779707434373721557215568554272215337635445725338900825203125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G032082F02LogY ^ 2) * q11EdgeS005G032082F02LogH2) = N3.frac (1979476417462971736926644363509895375509014949485389796707971138807950640313356804005308114790368) (538807280199977224761821556581675616185789208823302924930695293684183027914363137786060840333203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (538807280199977224761821556581675616185789208823302924930695293684183027914363137786060840333203125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (538807280199977224761821556581675616185789208823302924930695293684183027914363137786060840333203125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 538807280199977224761821556581675616185789208823302924930695293684183027914363137786060840333203125 + (1979476417462971736926644363509895375509014949485389796707971138807950640313356804005308114790368 : Int) * 3) * (538807280199977224761821556581675616185789208823302924930695293684183027914363137786060840333203125 : Int) = (181581903150788713324200496557401767437438751223919698106939735700202293278434402732692254892524743 : Int) * 3 * 538807280199977224761821556581675616185789208823302924930695293684183027914363137786060840333203125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G032082F02LogY ^ 2) * q11EdgeS005G032082F02LogH2)) = N3.frac (181581903150788713324200496557401767437438751223919698106939735700202293278434402732692254892524743) (538807280199977224761821556581675616185789208823302924930695293684183027914363137786060840333203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (538807280199977224761821556581675616185789208823302924930695293684183027914363137786060840333203125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (538807280199977224761821556581675616185789208823302924930695293684183027914363137786060840333203125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (181581903150788713324200496557401767437438751223919698106939735700202293278434402732692254892524743 : Int) * 538807280199977224761821556581675616185789208823302924930695293684183027914363137786060840333203125 = (181581903150788713324200496557401767437438751223919698106939735700202293278434402732692254892524743 : Int) * 538807280199977224761821556581675616185789208823302924930695293684183027914363137786060840333203125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G032082F02LogY ^ 2) * q11EdgeS005G032082F02LogH2)) = q11EdgeS005G032082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G032082F02LogY ^ 2) 1 4 q11EdgeS005G032082F02LogH2 q11EdgeS005G032082F02LogH1 q11EdgeS005G032082F02LogH2_exact hBridge32
theorem q11EdgeS005G032082F02LogH0_exact : hsum (q11EdgeS005G032082F02LogY ^ 2) 0 6 = q11EdgeS005G032082F02LogH0 := by
  have hBridge1 : q11EdgeS005G032082F02LogY = N3.frac (-130480947071) (969030680705) := by simp only [q11EdgeS005G032082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (969030680705 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (969030680705 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (939020460147595659297025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-130480947071 : Int) * (-130480947071 : Int) * (939020460147595659297025 : Int) = (17025277548545103479041 : Int) * 969030680705 * 969030680705 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082F02LogY * q11EdgeS005G032082F02LogY) = N3.frac (17025277548545103479041) (939020460147595659297025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082F02LogY ^ 2) = (q11EdgeS005G032082F02LogY * q11EdgeS005G032082F02LogY) := pow_two q11EdgeS005G032082F02LogY
  have hBridge8 : (q11EdgeS005G032082F02LogY ^ 2) = N3.frac (17025277548545103479041) (939020460147595659297025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082F02LogH0 = N3.frac (509042542483192335807110291180696791837702878983966303704056540617132305507800761588759775126218601580637796470157507614588) (505951060184257121340521591174351470550521476071138795896715012307671694073393415739090518630776113454915115915204033203125) := by simp only [q11EdgeS005G032082F02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G032082F02LogH1 = N3.frac (181581903150788713324200496557401767437438751223919698106939735700202293278434402732692254892524743) (538807280199977224761821556581675616185789208823302924930695293684183027914363137786060840333203125) := by simp only [q11EdgeS005G032082F02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (939020460147595659297025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (538807280199977224761821556581675616185789208823302924930695293684183027914363137786060840333203125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (505951060184257121340521591174351470550521476071138795896715012307671694073393415739090518630776113454915115915204033203125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (17025277548545103479041 : Int) * (181581903150788713324200496557401767437438751223919698106939735700202293278434402732692254892524743 : Int) * (505951060184257121340521591174351470550521476071138795896715012307671694073393415739090518630776113454915115915204033203125 : Int) = (3091482298935214466588700006345321287181402912827507807341528309460611434407345849669256495442488125722680554953474411463 : Int) * 939020460147595659297025 * 538807280199977224761821556581675616185789208823302924930695293684183027914363137786060840333203125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G032082F02LogY ^ 2) * q11EdgeS005G032082F02LogH1) = N3.frac (3091482298935214466588700006345321287181402912827507807341528309460611434407345849669256495442488125722680554953474411463) (505951060184257121340521591174351470550521476071138795896715012307671694073393415739090518630776113454915115915204033203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (505951060184257121340521591174351470550521476071138795896715012307671694073393415739090518630776113454915115915204033203125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (505951060184257121340521591174351470550521476071138795896715012307671694073393415739090518630776113454915115915204033203125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 505951060184257121340521591174351470550521476071138795896715012307671694073393415739090518630776113454915115915204033203125 + (3091482298935214466588700006345321287181402912827507807341528309460611434407345849669256495442488125722680554953474411463 : Int) * 1) * (505951060184257121340521591174351470550521476071138795896715012307671694073393415739090518630776113454915115915204033203125 : Int) = (509042542483192335807110291180696791837702878983966303704056540617132305507800761588759775126218601580637796470157507614588 : Int) * 1 * 505951060184257121340521591174351470550521476071138795896715012307671694073393415739090518630776113454915115915204033203125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G032082F02LogY ^ 2) * q11EdgeS005G032082F02LogH1)) = N3.frac (509042542483192335807110291180696791837702878983966303704056540617132305507800761588759775126218601580637796470157507614588) (505951060184257121340521591174351470550521476071138795896715012307671694073393415739090518630776113454915115915204033203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (505951060184257121340521591174351470550521476071138795896715012307671694073393415739090518630776113454915115915204033203125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (505951060184257121340521591174351470550521476071138795896715012307671694073393415739090518630776113454915115915204033203125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (509042542483192335807110291180696791837702878983966303704056540617132305507800761588759775126218601580637796470157507614588 : Int) * 505951060184257121340521591174351470550521476071138795896715012307671694073393415739090518630776113454915115915204033203125 = (509042542483192335807110291180696791837702878983966303704056540617132305507800761588759775126218601580637796470157507614588 : Int) * 505951060184257121340521591174351470550521476071138795896715012307671694073393415739090518630776113454915115915204033203125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G032082F02LogY ^ 2) * q11EdgeS005G032082F02LogH1)) = q11EdgeS005G032082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G032082F02LogY ^ 2) 0 5 q11EdgeS005G032082F02LogH1 q11EdgeS005G032082F02LogH0 q11EdgeS005G032082F02LogH1_exact hBridge32
theorem q11EdgeS005G032082F02LogP0_exact : (q11EdgeS005G032082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G032082F02LogP0 := by
  have hBridge1 : q11EdgeS005G032082F02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G032082F02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G032082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G032082F02LogP1_exact : (q11EdgeS005G032082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G032082F02LogP1 := by
  have hBridge1 : q11EdgeS005G032082F02LogP1 = N3.frac (17025277548545103479041) (939020460147595659297025) := by simp only [q11EdgeS005G032082F02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082F02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G032082F02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082F02LogY = N3.frac (-130480947071) (969030680705) := by simp only [q11EdgeS005G032082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (969030680705 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (969030680705 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (939020460147595659297025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-130480947071 : Int) * (-130480947071 : Int) * (939020460147595659297025 : Int) = (17025277548545103479041 : Int) * 969030680705 * 969030680705 := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082F02LogY * q11EdgeS005G032082F02LogY) = N3.frac (17025277548545103479041) (939020460147595659297025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082F02LogY ^ 2) = (q11EdgeS005G032082F02LogY * q11EdgeS005G032082F02LogY) := pow_two q11EdgeS005G032082F02LogY
  have hBridge10 : (q11EdgeS005G032082F02LogY ^ 2) = N3.frac (17025277548545103479041) (939020460147595659297025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (939020460147595659297025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (939020460147595659297025 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (17025277548545103479041 : Int) * (939020460147595659297025 : Int) = (17025277548545103479041 : Int) * 1 * 939020460147595659297025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082F02LogP0 * (q11EdgeS005G032082F02LogY ^ 2)) = N3.frac (17025277548545103479041) (939020460147595659297025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (939020460147595659297025 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (939020460147595659297025 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (17025277548545103479041 : Int) * 939020460147595659297025 = (17025277548545103479041 : Int) * 939020460147595659297025 := by decide +kernel
  have hBridge19 : (q11EdgeS005G032082F02LogP0 * (q11EdgeS005G032082F02LogY ^ 2)) = q11EdgeS005G032082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082F02LogY ^ 2) 0 q11EdgeS005G032082F02LogP0 q11EdgeS005G032082F02LogP1 q11EdgeS005G032082F02LogP0_exact hBridge19
theorem q11EdgeS005G032082F02LogP2_exact : (q11EdgeS005G032082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G032082F02LogP2 := by
  have hBridge1 : q11EdgeS005G032082F02LogP2 = N3.frac (289860075604993968350403989545798601926279681) (881759424575802287795975862906323482317173850625) := by simp only [q11EdgeS005G032082F02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082F02LogP1 = N3.frac (17025277548545103479041) (939020460147595659297025) := by simp only [q11EdgeS005G032082F02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082F02LogY = N3.frac (-130480947071) (969030680705) := by simp only [q11EdgeS005G032082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (969030680705 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (969030680705 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (939020460147595659297025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-130480947071 : Int) * (-130480947071 : Int) * (939020460147595659297025 : Int) = (17025277548545103479041 : Int) * 969030680705 * 969030680705 := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082F02LogY * q11EdgeS005G032082F02LogY) = N3.frac (17025277548545103479041) (939020460147595659297025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082F02LogY ^ 2) = (q11EdgeS005G032082F02LogY * q11EdgeS005G032082F02LogY) := pow_two q11EdgeS005G032082F02LogY
  have hBridge10 : (q11EdgeS005G032082F02LogY ^ 2) = N3.frac (17025277548545103479041) (939020460147595659297025) := hBridge9.trans hBridge8
  have hInt11 : (939020460147595659297025 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (939020460147595659297025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (881759424575802287795975862906323482317173850625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (17025277548545103479041 : Int) * (17025277548545103479041 : Int) * (881759424575802287795975862906323482317173850625 : Int) = (289860075604993968350403989545798601926279681 : Int) * 939020460147595659297025 * 939020460147595659297025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082F02LogP1 * (q11EdgeS005G032082F02LogY ^ 2)) = N3.frac (289860075604993968350403989545798601926279681) (881759424575802287795975862906323482317173850625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (881759424575802287795975862906323482317173850625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (881759424575802287795975862906323482317173850625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (289860075604993968350403989545798601926279681 : Int) * 881759424575802287795975862906323482317173850625 = (289860075604993968350403989545798601926279681 : Int) * 881759424575802287795975862906323482317173850625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G032082F02LogP1 * (q11EdgeS005G032082F02LogY ^ 2)) = q11EdgeS005G032082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082F02LogY ^ 2) 1 q11EdgeS005G032082F02LogP1 q11EdgeS005G032082F02LogP2 q11EdgeS005G032082F02LogP1_exact hBridge19
theorem q11EdgeS005G032082F02LogP3_exact : (q11EdgeS005G032082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G032082F02LogP3 := by
  have hBridge1 : q11EdgeS005G032082F02LogP3 = N3.frac (4934948237417290061678925144965337513564540015412631086319087665921) (827990140604649032766860568140775202840626655433387641335822999856890625) := by simp only [q11EdgeS005G032082F02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082F02LogP2 = N3.frac (289860075604993968350403989545798601926279681) (881759424575802287795975862906323482317173850625) := by simp only [q11EdgeS005G032082F02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082F02LogY = N3.frac (-130480947071) (969030680705) := by simp only [q11EdgeS005G032082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (969030680705 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (969030680705 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (939020460147595659297025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-130480947071 : Int) * (-130480947071 : Int) * (939020460147595659297025 : Int) = (17025277548545103479041 : Int) * 969030680705 * 969030680705 := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082F02LogY * q11EdgeS005G032082F02LogY) = N3.frac (17025277548545103479041) (939020460147595659297025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082F02LogY ^ 2) = (q11EdgeS005G032082F02LogY * q11EdgeS005G032082F02LogY) := pow_two q11EdgeS005G032082F02LogY
  have hBridge10 : (q11EdgeS005G032082F02LogY ^ 2) = N3.frac (17025277548545103479041) (939020460147595659297025) := hBridge9.trans hBridge8
  have hInt11 : (881759424575802287795975862906323482317173850625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (939020460147595659297025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (827990140604649032766860568140775202840626655433387641335822999856890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (289860075604993968350403989545798601926279681 : Int) * (17025277548545103479041 : Int) * (827990140604649032766860568140775202840626655433387641335822999856890625 : Int) = (4934948237417290061678925144965337513564540015412631086319087665921 : Int) * 881759424575802287795975862906323482317173850625 * 939020460147595659297025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082F02LogP2 * (q11EdgeS005G032082F02LogY ^ 2)) = N3.frac (4934948237417290061678925144965337513564540015412631086319087665921) (827990140604649032766860568140775202840626655433387641335822999856890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (827990140604649032766860568140775202840626655433387641335822999856890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (827990140604649032766860568140775202840626655433387641335822999856890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4934948237417290061678925144965337513564540015412631086319087665921 : Int) * 827990140604649032766860568140775202840626655433387641335822999856890625 = (4934948237417290061678925144965337513564540015412631086319087665921 : Int) * 827990140604649032766860568140775202840626655433387641335822999856890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G032082F02LogP2 * (q11EdgeS005G032082F02LogY ^ 2)) = q11EdgeS005G032082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082F02LogY ^ 2) 2 q11EdgeS005G032082F02LogP2 q11EdgeS005G032082F02LogP3 q11EdgeS005G032082F02LogP2_exact hBridge19
theorem q11EdgeS005G032082F02LogP4_exact : (q11EdgeS005G032082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G032082F02LogP4 := by
  have hBridge1 : q11EdgeS005G032082F02LogP4 = N3.frac (84018863429732819447209155120458421577962529317349061281007498168776527907046609433461761) (777499682828249963581272087419445333601427429759455880130873439659715768996195004020289812890625) := by simp only [q11EdgeS005G032082F02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082F02LogP3 = N3.frac (4934948237417290061678925144965337513564540015412631086319087665921) (827990140604649032766860568140775202840626655433387641335822999856890625) := by simp only [q11EdgeS005G032082F02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082F02LogY = N3.frac (-130480947071) (969030680705) := by simp only [q11EdgeS005G032082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (969030680705 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (969030680705 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (939020460147595659297025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-130480947071 : Int) * (-130480947071 : Int) * (939020460147595659297025 : Int) = (17025277548545103479041 : Int) * 969030680705 * 969030680705 := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082F02LogY * q11EdgeS005G032082F02LogY) = N3.frac (17025277548545103479041) (939020460147595659297025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082F02LogY ^ 2) = (q11EdgeS005G032082F02LogY * q11EdgeS005G032082F02LogY) := pow_two q11EdgeS005G032082F02LogY
  have hBridge10 : (q11EdgeS005G032082F02LogY ^ 2) = N3.frac (17025277548545103479041) (939020460147595659297025) := hBridge9.trans hBridge8
  have hInt11 : (827990140604649032766860568140775202840626655433387641335822999856890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (939020460147595659297025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (777499682828249963581272087419445333601427429759455880130873439659715768996195004020289812890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4934948237417290061678925144965337513564540015412631086319087665921 : Int) * (17025277548545103479041 : Int) * (777499682828249963581272087419445333601427429759455880130873439659715768996195004020289812890625 : Int) = (84018863429732819447209155120458421577962529317349061281007498168776527907046609433461761 : Int) * 827990140604649032766860568140775202840626655433387641335822999856890625 * 939020460147595659297025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082F02LogP3 * (q11EdgeS005G032082F02LogY ^ 2)) = N3.frac (84018863429732819447209155120458421577962529317349061281007498168776527907046609433461761) (777499682828249963581272087419445333601427429759455880130873439659715768996195004020289812890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (777499682828249963581272087419445333601427429759455880130873439659715768996195004020289812890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (777499682828249963581272087419445333601427429759455880130873439659715768996195004020289812890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (84018863429732819447209155120458421577962529317349061281007498168776527907046609433461761 : Int) * 777499682828249963581272087419445333601427429759455880130873439659715768996195004020289812890625 = (84018863429732819447209155120458421577962529317349061281007498168776527907046609433461761 : Int) * 777499682828249963581272087419445333601427429759455880130873439659715768996195004020289812890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G032082F02LogP3 * (q11EdgeS005G032082F02LogY ^ 2)) = q11EdgeS005G032082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082F02LogY ^ 2) 3 q11EdgeS005G032082F02LogP3 q11EdgeS005G032082F02LogP4 q11EdgeS005G032082F02LogP3_exact hBridge19
theorem q11EdgeS005G032082F02LogP5_exact : (q11EdgeS005G032082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G032082F02LogP5 := by
  have hBridge1 : q11EdgeS005G032082F02LogP5 = N3.frac (1430444469204507421333925805254161613252952307008889579653636009456194830594643592537633052531365163921338451201) (730088109933992960087332743397332569336971826942480224959184721944692199240105939017446635830845762561205073470712890625) := by simp only [q11EdgeS005G032082F02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082F02LogP4 = N3.frac (84018863429732819447209155120458421577962529317349061281007498168776527907046609433461761) (777499682828249963581272087419445333601427429759455880130873439659715768996195004020289812890625) := by simp only [q11EdgeS005G032082F02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082F02LogY = N3.frac (-130480947071) (969030680705) := by simp only [q11EdgeS005G032082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (969030680705 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (969030680705 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (939020460147595659297025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-130480947071 : Int) * (-130480947071 : Int) * (939020460147595659297025 : Int) = (17025277548545103479041 : Int) * 969030680705 * 969030680705 := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082F02LogY * q11EdgeS005G032082F02LogY) = N3.frac (17025277548545103479041) (939020460147595659297025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082F02LogY ^ 2) = (q11EdgeS005G032082F02LogY * q11EdgeS005G032082F02LogY) := pow_two q11EdgeS005G032082F02LogY
  have hBridge10 : (q11EdgeS005G032082F02LogY ^ 2) = N3.frac (17025277548545103479041) (939020460147595659297025) := hBridge9.trans hBridge8
  have hInt11 : (777499682828249963581272087419445333601427429759455880130873439659715768996195004020289812890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (939020460147595659297025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (730088109933992960087332743397332569336971826942480224959184721944692199240105939017446635830845762561205073470712890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (84018863429732819447209155120458421577962529317349061281007498168776527907046609433461761 : Int) * (17025277548545103479041 : Int) * (730088109933992960087332743397332569336971826942480224959184721944692199240105939017446635830845762561205073470712890625 : Int) = (1430444469204507421333925805254161613252952307008889579653636009456194830594643592537633052531365163921338451201 : Int) * 777499682828249963581272087419445333601427429759455880130873439659715768996195004020289812890625 * 939020460147595659297025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082F02LogP4 * (q11EdgeS005G032082F02LogY ^ 2)) = N3.frac (1430444469204507421333925805254161613252952307008889579653636009456194830594643592537633052531365163921338451201) (730088109933992960087332743397332569336971826942480224959184721944692199240105939017446635830845762561205073470712890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (730088109933992960087332743397332569336971826942480224959184721944692199240105939017446635830845762561205073470712890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (730088109933992960087332743397332569336971826942480224959184721944692199240105939017446635830845762561205073470712890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1430444469204507421333925805254161613252952307008889579653636009456194830594643592537633052531365163921338451201 : Int) * 730088109933992960087332743397332569336971826942480224959184721944692199240105939017446635830845762561205073470712890625 = (1430444469204507421333925805254161613252952307008889579653636009456194830594643592537633052531365163921338451201 : Int) * 730088109933992960087332743397332569336971826942480224959184721944692199240105939017446635830845762561205073470712890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G032082F02LogP4 * (q11EdgeS005G032082F02LogY ^ 2)) = q11EdgeS005G032082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082F02LogY ^ 2) 4 q11EdgeS005G032082F02LogP4 q11EdgeS005G032082F02LogP5 q11EdgeS005G032082F02LogP4_exact hBridge19
theorem q11EdgeS005G032082F02LogP6_exact : (q11EdgeS005G032082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G032082F02LogP6 := by
  have hBridge1 : q11EdgeS005G032082F02LogP6 = N3.frac (24353714105988017877574196803979324729125559089861108232603199606742278615356696821739684203436658493753583033968191778954911704778241) (685567672938506474948595391176620024815732387463614430651400499620386269445516378039519623781719585398717346105038168360412410739230293212890625) := by simp only [q11EdgeS005G032082F02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082F02LogP5 = N3.frac (1430444469204507421333925805254161613252952307008889579653636009456194830594643592537633052531365163921338451201) (730088109933992960087332743397332569336971826942480224959184721944692199240105939017446635830845762561205073470712890625) := by simp only [q11EdgeS005G032082F02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082F02LogY = N3.frac (-130480947071) (969030680705) := by simp only [q11EdgeS005G032082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (969030680705 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (969030680705 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (939020460147595659297025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-130480947071 : Int) * (-130480947071 : Int) * (939020460147595659297025 : Int) = (17025277548545103479041 : Int) * 969030680705 * 969030680705 := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082F02LogY * q11EdgeS005G032082F02LogY) = N3.frac (17025277548545103479041) (939020460147595659297025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082F02LogY ^ 2) = (q11EdgeS005G032082F02LogY * q11EdgeS005G032082F02LogY) := pow_two q11EdgeS005G032082F02LogY
  have hBridge10 : (q11EdgeS005G032082F02LogY ^ 2) = N3.frac (17025277548545103479041) (939020460147595659297025) := hBridge9.trans hBridge8
  have hInt11 : (730088109933992960087332743397332569336971826942480224959184721944692199240105939017446635830845762561205073470712890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (939020460147595659297025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (685567672938506474948595391176620024815732387463614430651400499620386269445516378039519623781719585398717346105038168360412410739230293212890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1430444469204507421333925805254161613252952307008889579653636009456194830594643592537633052531365163921338451201 : Int) * (17025277548545103479041 : Int) * (685567672938506474948595391176620024815732387463614430651400499620386269445516378039519623781719585398717346105038168360412410739230293212890625 : Int) = (24353714105988017877574196803979324729125559089861108232603199606742278615356696821739684203436658493753583033968191778954911704778241 : Int) * 730088109933992960087332743397332569336971826942480224959184721944692199240105939017446635830845762561205073470712890625 * 939020460147595659297025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082F02LogP5 * (q11EdgeS005G032082F02LogY ^ 2)) = N3.frac (24353714105988017877574196803979324729125559089861108232603199606742278615356696821739684203436658493753583033968191778954911704778241) (685567672938506474948595391176620024815732387463614430651400499620386269445516378039519623781719585398717346105038168360412410739230293212890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (685567672938506474948595391176620024815732387463614430651400499620386269445516378039519623781719585398717346105038168360412410739230293212890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (685567672938506474948595391176620024815732387463614430651400499620386269445516378039519623781719585398717346105038168360412410739230293212890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (24353714105988017877574196803979324729125559089861108232603199606742278615356696821739684203436658493753583033968191778954911704778241 : Int) * 685567672938506474948595391176620024815732387463614430651400499620386269445516378039519623781719585398717346105038168360412410739230293212890625 = (24353714105988017877574196803979324729125559089861108232603199606742278615356696821739684203436658493753583033968191778954911704778241 : Int) * 685567672938506474948595391176620024815732387463614430651400499620386269445516378039519623781719585398717346105038168360412410739230293212890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G032082F02LogP5 * (q11EdgeS005G032082F02LogY ^ 2)) = q11EdgeS005G032082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082F02LogY ^ 2) 5 q11EdgeS005G032082F02LogP5 q11EdgeS005G032082F02LogP6 q11EdgeS005G032082F02LogP5_exact hBridge19
def q11EdgeS005G032082F02LogPositive : QI := ⟨((248557529365 : Rat) / 137438953472), ((31069691171 : Rat) / 17179869184)⟩
theorem q11EdgeS005G032082F02LogPositive_exact : logPos q11EdgeS005G032082F02LogArgument q11EdgeS005G032082F02LogK = q11EdgeS005G032082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G032082F02LogArgument q11EdgeS005G032082F02LogK q11EdgeS005G032082F02LogDown q11EdgeS005G032082F02LogUp q11EdgeS005G032082F02LogY q11EdgeS005G032082F02LogH0 q11EdgeS005G032082F02LogP6 q11EdgeS005G032082F02LogPositive
    q11EdgeS005G032082F02LogDown_exact q11EdgeS005G032082F02LogUp_exact q11EdgeS005G032082F02LogY_exact q11EdgeS005G032082F02LogH0_exact q11EdgeS005G032082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082F02LogDown = N3.frac (419274866817) (549755813888) := by simp only [q11EdgeS005G032082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G032082F02LogUp = N3.frac (838549733635) (1099511627776) := by simp only [q11EdgeS005G032082F02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G032082F02LogY = N3.frac (-130480947071) (969030680705) := by simp only [q11EdgeS005G032082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G032082F02LogH0 = N3.frac (509042542483192335807110291180696791837702878983966303704056540617132305507800761588759775126218601580637796470157507614588) (505951060184257121340521591174351470550521476071138795896715012307671694073393415739090518630776113454915115915204033203125) := by simp only [q11EdgeS005G032082F02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G032082F02LogP6 = N3.frac (24353714105988017877574196803979324729125559089861108232603199606742278615356696821739684203436658493753583033968191778954911704778241) (685567672938506474948595391176620024815732387463614430651400499620386269445516378039519623781719585398717346105038168360412410739230293212890625) := by simp only [q11EdgeS005G032082F02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (419274866817 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G032082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (969030680705 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-130480947071 : Int) * 1 < (0 : Int) * 969030680705 := by decide +kernel
  have hBridge16 : q11EdgeS005G032082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G032082F02LogY) = N3.frac (130480947071) (969030680705) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-130480947071) (969030680705))
  have hInt18 : (969030680705 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (505951060184257121340521591174351470550521476071138795896715012307671694073393415739090518630776113454915115915204033203125 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (490282100253767101017349419595431525844489587049936996392327809249895554601600935882915945946392461783670704103304143353785640283203125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-130480947071 : Int) * (509042542483192335807110291180696791837702878983966303704056540617132305507800761588759775126218601580637796470157507614588 : Int) * (490282100253767101017349419595431525844489587049936996392327809249895554601600935882915945946392461783670704103304143353785640283203125 : Int) = (-66420353042636688075560415969007896192674814174931225531256512724255402030767552950476454086777991697218837259644692382092336295471748 : Int) * 969030680705 * 505951060184257121340521591174351470550521476071138795896715012307671694073393415739090518630776113454915115915204033203125 := by decide +kernel
  have hBridge22 : (q11EdgeS005G032082F02LogY * q11EdgeS005G032082F02LogH0) = N3.frac (-66420353042636688075560415969007896192674814174931225531256512724255402030767552950476454086777991697218837259644692382092336295471748) (490282100253767101017349419595431525844489587049936996392327809249895554601600935882915945946392461783670704103304143353785640283203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (490282100253767101017349419595431525844489587049936996392327809249895554601600935882915945946392461783670704103304143353785640283203125 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (490282100253767101017349419595431525844489587049936996392327809249895554601600935882915945946392461783670704103304143353785640283203125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-66420353042636688075560415969007896192674814174931225531256512724255402030767552950476454086777991697218837259644692382092336295471748 : Int) * (490282100253767101017349419595431525844489587049936996392327809249895554601600935882915945946392461783670704103304143353785640283203125 : Int) = (-132840706085273376151120831938015792385349628349862451062513025448510804061535105900952908173555983394437674519289384764184672590943496 : Int) * 1 * 490282100253767101017349419595431525844489587049936996392327809249895554601600935882915945946392461783670704103304143353785640283203125 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G032082F02LogY * q11EdgeS005G032082F02LogH0)) = N3.frac (-132840706085273376151120831938015792385349628349862451062513025448510804061535105900952908173555983394437674519289384764184672590943496) (490282100253767101017349419595431525844489587049936996392327809249895554601600935882915945946392461783670704103304143353785640283203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (969030680705 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (685567672938506474948595391176620024815732387463614430651400499620386269445516378039519623781719585398717346105038168360412410739230293212890625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (664336108776943737025487421795505853528323147616981100153787642708720000775824278721861814424405236174349448730056216716296832153166383279844143824462890625 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (130480947071 : Int) * (24353714105988017877574196803979324729125559089861108232603199606742278615356696821739684203436658493753583033968191778954911704778241 : Int) * (664336108776943737025487421795505853528323147616981100153787642708720000775824278721861814424405236174349448730056216716296832153166383279844143824462890625 : Int) = (3177695681245688644843960531055363632159353487717450196039700444432587270748292325782809656688873433224563851971807226607393165846648041713482111 : Int) * 969030680705 * 685567672938506474948595391176620024815732387463614430651400499620386269445516378039519623781719585398717346105038168360412410739230293212890625 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G032082F02LogY) * q11EdgeS005G032082F02LogP6) = N3.frac (3177695681245688644843960531055363632159353487717450196039700444432587270748292325782809656688873433224563851971807226607393165846648041713482111) (664336108776943737025487421795505853528323147616981100153787642708720000775824278721861814424405236174349448730056216716296832153166383279844143824462890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (969030680705 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (969030680705 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (939020460147595659297025 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-130480947071 : Int) * (-130480947071 : Int) * (939020460147595659297025 : Int) = (17025277548545103479041 : Int) * 969030680705 * 969030680705 := by decide +kernel
  have hBridge37 : (q11EdgeS005G032082F02LogY * q11EdgeS005G032082F02LogY) = N3.frac (17025277548545103479041) (939020460147595659297025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G032082F02LogY ^ 2) = (q11EdgeS005G032082F02LogY * q11EdgeS005G032082F02LogY) := pow_two q11EdgeS005G032082F02LogY
  have hBridge39 : (q11EdgeS005G032082F02LogY ^ 2) = N3.frac (17025277548545103479041) (939020460147595659297025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (939020460147595659297025 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (939020460147595659297025 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 939020460147595659297025 - (17025277548545103479041 : Int) * 1) * (939020460147595659297025 : Int) = (921995182599050555817984 : Int) * 1 * 939020460147595659297025 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G032082F02LogY ^ 2)) = N3.frac (921995182599050555817984) (939020460147595659297025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (664336108776943737025487421795505853528323147616981100153787642708720000775824278721861814424405236174349448730056216716296832153166383279844143824462890625 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (939020460147595659297025 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (652291103244614731822122942967743028622907011788166372478560119293407462158672335885032941036020826003536850023278740465810827470447882160360652800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (921995182599050555817984 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (3177695681245688644843960531055363632159353487717450196039700444432587270748292325782809656688873433224563851971807226607393165846648041713482111 : Int) * 939020460147595659297025 * (652291103244614731822122942967743028622907011788166372478560119293407462158672335885032941036020826003536850023278740465810827470447882160360652800000000000 : Int) = (3177695681245688644843960531055363632159353487717450196039700444432587270748292325782809656688873433224563851971807226607393165846648041713482111 : Int) * 664336108776943737025487421795505853528323147616981100153787642708720000775824278721861814424405236174349448730056216716296832153166383279844143824462890625 * (921995182599050555817984 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G032082F02LogY) * q11EdgeS005G032082F02LogP6) / ((1 : Rat) - (q11EdgeS005G032082F02LogY ^ 2))) = N3.frac (3177695681245688644843960531055363632159353487717450196039700444432587270748292325782809656688873433224563851971807226607393165846648041713482111) (652291103244614731822122942967743028622907011788166372478560119293407462158672335885032941036020826003536850023278740465810827470447882160360652800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (652291103244614731822122942967743028622907011788166372478560119293407462158672335885032941036020826003536850023278740465810827470447882160360652800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (326145551622307365911061471483871514311453505894083186239280059646703731079336167942516470518010413001768425011639370232905413735223941080180326400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (3177695681245688644843960531055363632159353487717450196039700444432587270748292325782809656688873433224563851971807226607393165846648041713482111 : Int) * (326145551622307365911061471483871514311453505894083186239280059646703731079336167942516470518010413001768425011639370232905413735223941080180326400000000000 : Int) = (3177695681245688644843960531055363632159353487717450196039700444432587270748292325782809656688873433224563851971807226607393165846648041713482111 : Int) * 1 * 652291103244614731822122942967743028622907011788166372478560119293407462158672335885032941036020826003536850023278740465810827470447882160360652800000000000 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G032082F02LogY) * q11EdgeS005G032082F02LogP6) / ((1 : Rat) - (q11EdgeS005G032082F02LogY ^ 2)))) = N3.frac (3177695681245688644843960531055363632159353487717450196039700444432587270748292325782809656688873433224563851971807226607393165846648041713482111) (326145551622307365911061471483871514311453505894083186239280059646703731079336167942516470518010413001768425011639370232905413735223941080180326400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS005G032082F02LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS005G032082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G032082F02LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G032082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((838549733635 : Int) * 549755813888 - (419274866817 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeS005G032082F02LogUp - q11EdgeS005G032082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (838549733634 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (419274866817 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (838549733634 : Int) = (1 : Int) * 1099511627776 * (419274866817 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G032082F02LogUp - q11EdgeS005G032082F02LogDown) / q11EdgeS005G032082F02LogDown) = N3.frac (1) (838549733634) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (490282100253767101017349419595431525844489587049936996392327809249895554601600935882915945946392461783670704103304143353785640283203125 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (326145551622307365911061471483871514311453505894083186239280059646703731079336167942516470518010413001768425011639370232905413735223941080180326400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (5022641494983533435030346660851621320396383990768881068084912918559237458621776986314753645977360360227233745179246301586743371522448692634777026560000000000 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-132840706085273376151120831938015792385349628349862451062513025448510804061535105900952908173555983394437674519289384764184672590943496 : Int) * 326145551622307365911061471483871514311453505894083186239280059646703731079336167942516470518010413001768425011639370232905413735223941080180326400000000000 - (3177695681245688644843960531055363632159353487717450196039700444432587270748292325782809656688873433224563851971807226607393165846648041713482111 : Int) * 490282100253767101017349419595431525844489587049936996392327809249895554601600935882915945946392461783670704103304143353785640283203125) * (5022641494983533435030346660851621320396383990768881068084912918559237458621776986314753645977360360227233745179246301586743371522448692634777026560000000000 : Int) = (-1360872122978696877711667787166055200859732081527011475854342690291933666613812675853655606665137304629245909999610162997341888952833193546050562920949898199 : Int) * 490282100253767101017349419595431525844489587049936996392327809249895554601600935882915945946392461783670704103304143353785640283203125 * 326145551622307365911061471483871514311453505894083186239280059646703731079336167942516470518010413001768425011639370232905413735223941080180326400000000000 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G032082F02LogY * q11EdgeS005G032082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G032082F02LogY) * q11EdgeS005G032082F02LogP6) / ((1 : Rat) - (q11EdgeS005G032082F02LogY ^ 2))))) = N3.frac (-1360872122978696877711667787166055200859732081527011475854342690291933666613812675853655606665137304629245909999610162997341888952833193546050562920949898199) (5022641494983533435030346660851621320396383990768881068084912918559237458621776986314753645977360360227233745179246301586743371522448692634777026560000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G032082F02LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (5022641494983533435030346660851621320396383990768881068084912918559237458621776986314753645977360360227233745179246301586743371522448692634777026560000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (245246166747242843507341145549395572284979687049261770902583638601525266534266454409900080369988298839220397713830385819665203687619565070057472000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-1360872122978696877711667787166055200859732081527011475854342690291933666613812675853655606665137304629245909999610162997341888952833193546050562920949898199 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 5022641494983533435030346660851621320396383990768881068084912918559237458621776986314753645977360360227233745179246301586743371522448692634777026560000000000) * (245246166747242843507341145549395572284979687049261770902583638601525266534266454409900080369988298839220397713830385819665203687619565070057472000000000000000000000 : Int) = (443526232942137587942723655654452877563874982304452067228421514846378011670156238278315311844521154420087575774850404396319853443219013971432167647571262575040394597 : Int) * 5022641494983533435030346660851621320396383990768881068084912918559237458621776986314753645977360360227233745179246301586743371522448692634777026560000000000 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G032082F02LogY * q11EdgeS005G032082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G032082F02LogY) * q11EdgeS005G032082F02LogP6) / ((1 : Rat) - (q11EdgeS005G032082F02LogY ^ 2))))) + ((q11EdgeS005G032082F02LogK : Rat) * L2.lo)) = N3.frac (443526232942137587942723655654452877563874982304452067228421514846378011670156238278315311844521154420087575774850404396319853443219013971432167647571262575040394597) (245246166747242843507341145549395572284979687049261770902583638601525266534266454409900080369988298839220397713830385819665203687619565070057472000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (490282100253767101017349419595431525844489587049936996392327809249895554601600935882915945946392461783670704103304143353785640283203125 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (326145551622307365911061471483871514311453505894083186239280059646703731079336167942516470518010413001768425011639370232905413735223941080180326400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (25113207474917667175151733304258106601981919953844405340424564592796187293108884931573768229886801801136168725896231507933716857612243463173885132800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-132840706085273376151120831938015792385349628349862451062513025448510804061535105900952908173555983394437674519289384764184672590943496 : Int) * 326145551622307365911061471483871514311453505894083186239280059646703731079336167942516470518010413001768425011639370232905413735223941080180326400000000000 + (3177695681245688644843960531055363632159353487717450196039700444432587270748292325782809656688873433224563851971807226607393165846648041713482111 : Int) * 490282100253767101017349419595431525844489587049936996392327809249895554601600935882915945946392461783670704103304143353785640283203125) * (25113207474917667175151733304258106601981919953844405340424564592796187293108884931573768229886801801136168725896231507933716857612243463173885132800000000000 : Int) = (-6804360614404119253646502884524306082516134408282516942163226121269554464626444939573041015155133836016143041281467981783051131866627420189869016180873245901 : Int) * 490282100253767101017349419595431525844489587049936996392327809249895554601600935882915945946392461783670704103304143353785640283203125 * 326145551622307365911061471483871514311453505894083186239280059646703731079336167942516470518010413001768425011639370232905413735223941080180326400000000000 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G032082F02LogY * q11EdgeS005G032082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G032082F02LogY) * q11EdgeS005G032082F02LogP6) / ((1 : Rat) - (q11EdgeS005G032082F02LogY ^ 2))))) = N3.frac (-6804360614404119253646502884524306082516134408282516942163226121269554464626444939573041015155133836016143041281467981783051131866627420189869016180873245901) (25113207474917667175151733304258106601981919953844405340424564592796187293108884931573768229886801801136168725896231507933716857612243463173885132800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (25113207474917667175151733304258106601981919953844405340424564592796187293108884931573768229886801801136168725896231507933716857612243463173885132800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (838549733634 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (8371069158305889058383911101419368867327306651281468446808188197598729097702961643857922743295600600378722908632077169311238952537414487724628377600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-6804360614404119253646502884524306082516134408282516942163226121269554464626444939573041015155133836016143041281467981783051131866627420189869016180873245901 : Int) * 838549733634 + (1 : Int) * 25113207474917667175151733304258106601981919953844405340424564592796187293108884931573768229886801801136168725896231507933716857612243463173885132800000000000) * (8371069158305889058383911101419368867327306651281468446808188197598729097702961643857922743295600600378722908632077169311238952537414487724628377600000000000 : Int) = (-2268120204791390290657733267287443092580260696309831162963720590854637181003886374472532328529707761644697591455106000441665414675562360411445985660291081967 : Int) * 25113207474917667175151733304258106601981919953844405340424564592796187293108884931573768229886801801136168725896231507933716857612243463173885132800000000000 * 838549733634 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G032082F02LogY * q11EdgeS005G032082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G032082F02LogY) * q11EdgeS005G032082F02LogP6) / ((1 : Rat) - (q11EdgeS005G032082F02LogY ^ 2))))) + ((q11EdgeS005G032082F02LogUp - q11EdgeS005G032082F02LogDown) / q11EdgeS005G032082F02LogDown)) = N3.frac (-2268120204791390290657733267287443092580260696309831162963720590854637181003886374472532328529707761644697591455106000441665414675562360411445985660291081967) (8371069158305889058383911101419368867327306651281468446808188197598729097702961643857922743295600600378722908632077169311238952537414487724628377600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G032082F02LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (8371069158305889058383911101419368867327306651281468446808188197598729097702961643857922743295600600378722908632077169311238952537414487724628377600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (81748722249080947835780381849798524094993229016420590300861212867175088844755484803300026789996099613073465904610128606555067895873188356685824000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-2268120204791390290657733267287443092580260696309831162963720590854637181003886374472532328529707761644697591455106000441665414675562360411445985660291081967 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 8371069158305889058383911101419368867327306651281468446808188197598729097702961643857922743295600600378722908632077169311238952537414487724628377600000000000) * (81748722249080947835780381849798524094993229016420590300861212867175088844755484803300026789996099613073465904610128606555067895873188356685824000000000000000000000 : Int) = (147842077649069669667953714503283445281979595399069758770758009632247390628589442543387231583642109718827558071832925225417560870770815793275943930039095908748886921 : Int) * 8371069158305889058383911101419368867327306651281468446808188197598729097702961643857922743295600600378722908632077169311238952537414487724628377600000000000 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G032082F02LogY * q11EdgeS005G032082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G032082F02LogY) * q11EdgeS005G032082F02LogP6) / ((1 : Rat) - (q11EdgeS005G032082F02LogY ^ 2))))) + ((q11EdgeS005G032082F02LogUp - q11EdgeS005G032082F02LogDown) / q11EdgeS005G032082F02LogDown)) + ((q11EdgeS005G032082F02LogK : Rat) * L2.hi)) = N3.frac (147842077649069669667953714503283445281979595399069758770758009632247390628589442543387231583642109718827558071832925225417560870770815793275943930039095908748886921) (81748722249080947835780381849798524094993229016420590300861212867175088844755484803300026789996099613073465904610128606555067895873188356685824000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (245246166747242843507341145549395572284979687049261770902583638601525266534266454409900080369988298839220397713830385819665203687619565070057472000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (1988460234920 : Int) * 245246166747242843507341145549395572284979687049261770902583638601525266534266454409900080369988298839220397713830385819665203687619565070057472000000000000000000000 ≤ (443526232942137587942723655654452877563874982304452067228421514846378011670156238278315311844521154420087575774850404396319853443219013971432167647571262575040394597 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (443526232942137587942723655654452877563874982304452067228421514846378011670156238278315311844521154420087575774850404396319853443219013971432167647571262575040394597 : Int) * 1099511627776 < ((1988460234920 : Int)+1) * 245246166747242843507341145549395572284979687049261770902583638601525266534266454409900080369988298839220397713830385819665203687619565070057472000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G032082F02LogY * q11EdgeS005G032082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G032082F02LogY) * q11EdgeS005G032082F02LogP6) / ((1 : Rat) - (q11EdgeS005G032082F02LogY ^ 2))))) + ((q11EdgeS005G032082F02LogK : Rat) * L2.lo))) = N3.frac (1988460234920) 1099511627776 := root129_rdn_cert (1988460234920 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (81748722249080947835780381849798524094993229016420590300861212867175088844755484803300026789996099613073465904610128606555067895873188356685824000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((1988460234944 : Int)-1) * 81748722249080947835780381849798524094993229016420590300861212867175088844755484803300026789996099613073465904610128606555067895873188356685824000000000000000000000 < (147842077649069669667953714503283445281979595399069758770758009632247390628589442543387231583642109718827558071832925225417560870770815793275943930039095908748886921 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (147842077649069669667953714503283445281979595399069758770758009632247390628589442543387231583642109718827558071832925225417560870770815793275943930039095908748886921 : Int) * 1099511627776 ≤ (1988460234944 : Int) * 81748722249080947835780381849798524094993229016420590300861212867175088844755484803300026789996099613073465904610128606555067895873188356685824000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G032082F02LogY * q11EdgeS005G032082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G032082F02LogY) * q11EdgeS005G032082F02LogP6) / ((1 : Rat) - (q11EdgeS005G032082F02LogY ^ 2))))) + ((q11EdgeS005G032082F02LogUp - q11EdgeS005G032082F02LogDown) / q11EdgeS005G032082F02LogDown)) + ((q11EdgeS005G032082F02LogK : Rat) * L2.hi))) = N3.frac (1988460234944) 1099511627776 := root129_rup_cert (1988460234944 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G032082F02LogPositive.lo = N3.frac (248557529365) (137438953472) := by simp only [q11EdgeS005G032082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G032082F02LogPositive.hi = N3.frac (31069691171) (17179869184) := by simp only [q11EdgeS005G032082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (1988460234920 : Int) * 137438953472 = (248557529365 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G032082F02LogY * q11EdgeS005G032082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G032082F02LogY) * q11EdgeS005G032082F02LogP6) / ((1 : Rat) - (q11EdgeS005G032082F02LogY ^ 2))))) + ((q11EdgeS005G032082F02LogK : Rat) * L2.lo))) = q11EdgeS005G032082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (1988460234944 : Int) * 17179869184 = (31069691171 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G032082F02LogY * q11EdgeS005G032082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G032082F02LogY) * q11EdgeS005G032082F02LogP6) / ((1 : Rat) - (q11EdgeS005G032082F02LogY ^ 2))))) + ((q11EdgeS005G032082F02LogUp - q11EdgeS005G032082F02LogDown) / q11EdgeS005G032082F02LogDown)) + ((q11EdgeS005G032082F02LogK : Rat) * L2.hi))) = q11EdgeS005G032082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G032082F02LogValue : QI := ⟨((248557529365 : Rat) / 137438953472), ((31069691171 : Rat) / 17179869184)⟩
theorem q11EdgeS005G032082F02LogValue_exact : logI q11EdgeS005G032082F02LogArgument = q11EdgeS005G032082F02LogValue := by
  refine q11LogI082_exact q11EdgeS005G032082F02LogArgument q11EdgeS005G032082F02LogK q11EdgeS005G032082F02LogPositive q11EdgeS005G032082F02LogValue q11EdgeS005G032082F02LogK_exact q11EdgeS005G032082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082F02LogArgument = N3.frac (217418258126111467177584367005888498918344761) (35635021590241195227939553323391644025000000) := by simp only [q11EdgeS005G032082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (35635021590241195227939553323391644025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 35635021590241195227939553323391644025000000 < (217418258126111467177584367005888498918344761 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G032082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G032082F02LogPositive.lo = N3.frac (248557529365) (137438953472) := by simp only [q11EdgeS005G032082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G032082F02LogPositive.hi = N3.frac (31069691171) (17179869184) := by simp only [q11EdgeS005G032082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G032082F02LogValue.lo = N3.frac (248557529365) (137438953472) := by simp only [q11EdgeS005G032082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G032082F02LogValue.hi = N3.frac (31069691171) (17179869184) := by simp only [q11EdgeS005G032082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (248557529365 : Int) * 137438953472 = (248557529365 : Int) * 137438953472 := by decide +kernel
  have hBridge16 : q11EdgeS005G032082F02LogPositive.lo = q11EdgeS005G032082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (31069691171 : Int) * 17179869184 = (31069691171 : Int) * 17179869184 := by decide +kernel
  have hBridge20 : q11EdgeS005G032082F02LogPositive.hi = q11EdgeS005G032082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G032082F02AtanMagnitude : Rat := ((14538469077314785476181 : Rat) / 2459913619230000000000)
def q11EdgeS005G032082F02AtanReduced : Rat := ((2459913619230000000000 : Rat) / 14538469077314785476181)
def q11EdgeS005G032082F02AtanRatio : Rat := ((-4698814600394785476181 : Rat) / 60613789928489141904724)
def q11EdgeS005G032082F02AtanDown : Rat := ((-42617375485 : Rat) / 549755813888)
def q11EdgeS005G032082F02AtanUp : Rat := ((-85234750969 : Rat) / 1099511627776)
def q11EdgeS005G032082F02AtanIndex : Nat := 1
theorem q11EdgeS005G032082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G032082F02AtanArgument = q11EdgeS005G032082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS005G032082F02AtanArgument = N3.frac (14538469077314785476181) (2459913619230000000000) := by simp only [q11EdgeS005G032082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (2459913619230000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 2459913619230000000000 ≤ (14538469077314785476181 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G032082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G032082F02AtanMagnitude = N3.frac (14538469077314785476181) (2459913619230000000000) := by simp only [q11EdgeS005G032082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (2459913619230000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (2459913619230000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (14538469077314785476181 : Int) * 2459913619230000000000 = (14538469077314785476181 : Int) * 2459913619230000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G032082F02AtanArgument = q11EdgeS005G032082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G032082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS005G032082F02AtanMagnitude = q11EdgeS005G032082F02AtanReduced := by
  have hBridge1 : q11EdgeS005G032082F02AtanMagnitude = N3.frac (14538469077314785476181) (2459913619230000000000) := by simp only [q11EdgeS005G032082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (2459913619230000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 2459913619230000000000 < (14538469077314785476181 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G032082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2459913619230000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (14538469077314785476181 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (14538469077314785476181 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 2459913619230000000000 * (14538469077314785476181 : Int) = (2459913619230000000000 : Int) * 1 * (14538469077314785476181 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G032082F02AtanMagnitude) = N3.frac (2459913619230000000000) (14538469077314785476181) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G032082F02AtanReduced = N3.frac (2459913619230000000000) (14538469077314785476181) := by simp only [q11EdgeS005G032082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (14538469077314785476181 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (14538469077314785476181 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2459913619230000000000 : Int) * 14538469077314785476181 = (2459913619230000000000 : Int) * 14538469077314785476181 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G032082F02AtanMagnitude) = q11EdgeS005G032082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G032082F02AtanIndex_exact : atIdx q11EdgeS005G032082F02AtanReduced = q11EdgeS005G032082F02AtanIndex := by
  have hBridge1 : q11EdgeS005G032082F02AtanReduced = N3.frac (2459913619230000000000) (14538469077314785476181) := by simp only [q11EdgeS005G032082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (14538469077314785476181 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 14538469077314785476181 ≤ (2459913619230000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G032082F02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (14538469077314785476181 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (2459913619230000000000 : Int) * 8 < (3 : Int) * 14538469077314785476181 := by decide +kernel
  have hBridge25 : q11EdgeS005G032082F02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G032082F02AtanIndex]
theorem q11EdgeS005G032082F02AtanRatio_exact : (q11EdgeS005G032082F02AtanReduced - (q11EdgeS005G032082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS005G032082F02AtanReduced * ((q11EdgeS005G032082F02AtanIndex : Rat) / 4)) = q11EdgeS005G032082F02AtanRatio := by
  have hBridge1 : q11EdgeS005G032082F02AtanReduced = N3.frac (2459913619230000000000) (14538469077314785476181) := by simp only [q11EdgeS005G032082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G032082F02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G032082F02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G032082F02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G032082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (14538469077314785476181 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (58153876309259141904724 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((2459913619230000000000 : Int) * 4 - (1 : Int) * 14538469077314785476181) * (58153876309259141904724 : Int) = (-4698814600394785476181 : Int) * 14538469077314785476181 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G032082F02AtanReduced - ((q11EdgeS005G032082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-4698814600394785476181) (58153876309259141904724) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (14538469077314785476181 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (14538469077314785476181 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2459913619230000000000 : Int) * (1 : Int) * (14538469077314785476181 : Int) = (614978404807500000000 : Int) * 14538469077314785476181 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G032082F02AtanReduced * ((q11EdgeS005G032082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (614978404807500000000) (14538469077314785476181) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (14538469077314785476181 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (14538469077314785476181 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 14538469077314785476181 + (614978404807500000000 : Int) * 1) * (14538469077314785476181 : Int) = (15153447482122285476181 : Int) * 1 * 14538469077314785476181 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G032082F02AtanReduced * ((q11EdgeS005G032082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (15153447482122285476181) (14538469077314785476181) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (58153876309259141904724 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (14538469077314785476181 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (60613789928489141904724 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (15153447482122285476181 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-4698814600394785476181 : Int) * 14538469077314785476181 * (60613789928489141904724 : Int) = (-4698814600394785476181 : Int) * 58153876309259141904724 * (15153447482122285476181 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G032082F02AtanReduced - ((q11EdgeS005G032082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G032082F02AtanReduced * ((q11EdgeS005G032082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-4698814600394785476181) (60613789928489141904724) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G032082F02AtanRatio = N3.frac (-4698814600394785476181) (60613789928489141904724) := by simp only [q11EdgeS005G032082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (60613789928489141904724 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (60613789928489141904724 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-4698814600394785476181 : Int) * 60613789928489141904724 = (-4698814600394785476181 : Int) * 60613789928489141904724 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G032082F02AtanReduced - ((q11EdgeS005G032082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G032082F02AtanReduced * ((q11EdgeS005G032082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G032082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G032082F02AtanDown_exact : rdn q11EdgeS005G032082F02AtanRatio = q11EdgeS005G032082F02AtanDown := by
  have hBridge1 : q11EdgeS005G032082F02AtanRatio = N3.frac (-4698814600394785476181) (60613789928489141904724) := by simp only [q11EdgeS005G032082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (60613789928489141904724 : Nat) := by decide +kernel
  have hInt3 : (-85234750970 : Int) * 60613789928489141904724 ≤ (-4698814600394785476181 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-4698814600394785476181 : Int) * 1099511627776 < ((-85234750970 : Int)+1) * 60613789928489141904724 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G032082F02AtanRatio) = N3.frac (-85234750970) 1099511627776 := root129_rdn_cert (-85234750970 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G032082F02AtanDown = N3.frac (-42617375485) (549755813888) := by simp only [q11EdgeS005G032082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-85234750970 : Int) * 549755813888 = (-42617375485 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G032082F02AtanRatio) = q11EdgeS005G032082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G032082F02AtanUp_exact : rup q11EdgeS005G032082F02AtanRatio = q11EdgeS005G032082F02AtanUp := by
  have hBridge1 : q11EdgeS005G032082F02AtanRatio = N3.frac (-4698814600394785476181) (60613789928489141904724) := by simp only [q11EdgeS005G032082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (60613789928489141904724 : Nat) := by decide +kernel
  have hInt3 : ((-85234750969 : Int)-1) * 60613789928489141904724 < (-4698814600394785476181 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-4698814600394785476181 : Int) * 1099511627776 ≤ (-85234750969 : Int) * 60613789928489141904724 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G032082F02AtanRatio) = N3.frac (-85234750969) 1099511627776 := root129_rup_cert (-85234750969 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G032082F02AtanUp = N3.frac (-85234750969) (1099511627776) := by simp only [q11EdgeS005G032082F02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-85234750969 : Int) * 1099511627776 = (-85234750969 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G032082F02AtanRatio) = q11EdgeS005G032082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G032082F02AtanH0 : Rat := ((1744069734502379726178028944137317293682059363627931283084426521748635336827716887572654268980985959449437698767338353257 : Rat) / (693 * 2 ^ 390))
def q11EdgeS005G032082F02AtanH1 : Rat := ((1920474710819348026347707798478385514423441997401594647511194316117690210917943601827944531236511 : Rat) / (693 * 2 ^ 312))
def q11EdgeS005G032082F02AtanH2 : Rat := ((19049901124631311235800158583705304831686226647663051307273775426572304637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS005G032082F02AtanH3 : Rat := ((9000981970818985710890506901676944062813595744239 : Rat) / (693 * 2 ^ 156))
def q11EdgeS005G032082F02AtanH4 : Rat := ((3308199837701164919574959 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G032082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G032082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G032082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G032082F02AtanP1 : Rat := ((1816240693229478985225 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G032082F02AtanP2 : Rat := ((3298730255742698391360642126509895768300625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G032082F02AtanP3 : Rat := ((5991288126467175027633677024330006823771971534163274147733265625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G032082F02AtanP4 : Rat := ((10881621300152288333393962498421146990880982054621495647685425308788384654600375390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G032082F02AtanP5 : Rat := ((19763643413649256581740957754857288410851930003554239198494637051536160255305242222333551975669687978515625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G032082F02AtanP6 : Rat := ((35895533414346552267868994573619292868830822929260297639910021609782979074845854143204374425245760572039461748430272226806640625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G032082F02AtanH6_exact : hsum (-q11EdgeS005G032082F02AtanDown ^ 2) 6 0 = q11EdgeS005G032082F02AtanH6 := by
  have hBridge1 : q11EdgeS005G032082F02AtanDown = N3.frac (-42617375485) (549755813888) := by simp only [q11EdgeS005G032082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42617375485 : Int) * (-42617375485 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1816240693229478985225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G032082F02AtanDown * q11EdgeS005G032082F02AtanDown) = N3.frac (1816240693229478985225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082F02AtanDown ^ 2) = (q11EdgeS005G032082F02AtanDown * q11EdgeS005G032082F02AtanDown) := pow_two q11EdgeS005G032082F02AtanDown
  have hBridge8 : (q11EdgeS005G032082F02AtanDown ^ 2) = N3.frac (1816240693229478985225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082F02AtanDown ^ 2)) = N3.frac (-1816240693229478985225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1816240693229478985225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082F02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G032082F02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G032082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G032082F02AtanH5_exact : hsum (-q11EdgeS005G032082F02AtanDown ^ 2) 5 1 = q11EdgeS005G032082F02AtanH5 := by
  have hBridge1 : q11EdgeS005G032082F02AtanDown = N3.frac (-42617375485) (549755813888) := by simp only [q11EdgeS005G032082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42617375485 : Int) * (-42617375485 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1816240693229478985225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G032082F02AtanDown * q11EdgeS005G032082F02AtanDown) = N3.frac (1816240693229478985225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082F02AtanDown ^ 2) = (q11EdgeS005G032082F02AtanDown * q11EdgeS005G032082F02AtanDown) := pow_two q11EdgeS005G032082F02AtanDown
  have hBridge8 : (q11EdgeS005G032082F02AtanDown ^ 2) = N3.frac (1816240693229478985225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082F02AtanDown ^ 2)) = N3.frac (-1816240693229478985225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1816240693229478985225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082F02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G032082F02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G032082F02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G032082F02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-1816240693229478985225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G032082F02AtanDown ^ 2)) * q11EdgeS005G032082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G032082F02AtanDown ^ 2)) * q11EdgeS005G032082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G032082F02AtanDown ^ 2)) * q11EdgeS005G032082F02AtanH6)) = q11EdgeS005G032082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G032082F02AtanDown ^ 2) 5 0 q11EdgeS005G032082F02AtanH6 q11EdgeS005G032082F02AtanH5 q11EdgeS005G032082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_14e91d2f1a644cb2 : q11EdgeS005G032082F02AtanH4 = N3.frac (3308199837701164919574959) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G032082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082F02AtanH4_exact : hsum (-q11EdgeS005G032082F02AtanDown ^ 2) 4 2 = q11EdgeS005G032082F02AtanH4 := by
  have hBridge1 : q11EdgeS005G032082F02AtanDown = N3.frac (-42617375485) (549755813888) := by simp only [q11EdgeS005G032082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42617375485 : Int) * (-42617375485 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1816240693229478985225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G032082F02AtanDown * q11EdgeS005G032082F02AtanDown) = N3.frac (1816240693229478985225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082F02AtanDown ^ 2) = (q11EdgeS005G032082F02AtanDown * q11EdgeS005G032082F02AtanDown) := pow_two q11EdgeS005G032082F02AtanDown
  have hBridge8 : (q11EdgeS005G032082F02AtanDown ^ 2) = N3.frac (1816240693229478985225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082F02AtanDown ^ 2)) = N3.frac (-1816240693229478985225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1816240693229478985225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082F02AtanH4 = N3.frac (3308199837701164919574959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_14e91d2f1a644cb2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G032082F02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G032082F02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1816240693229478985225 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1816240693229478985225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G032082F02AtanDown ^ 2)) * q11EdgeS005G032082F02AtanH5) = N3.frac (-1816240693229478985225) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1816240693229478985225 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3308199837701164919574959 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G032082F02AtanDown ^ 2)) * q11EdgeS005G032082F02AtanH5)) = N3.frac (3308199837701164919574959) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3308199837701164919574959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3308199837701164919574959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G032082F02AtanDown ^ 2)) * q11EdgeS005G032082F02AtanH5)) = q11EdgeS005G032082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G032082F02AtanDown ^ 2) 4 1 q11EdgeS005G032082F02AtanH5 q11EdgeS005G032082F02AtanH4 q11EdgeS005G032082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_639e45c3df7111be : q11EdgeS005G032082F02AtanH3 = N3.frac (9000981970818985710890506901676944062813595744239) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G032082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082F02AtanH3_exact : hsum (-q11EdgeS005G032082F02AtanDown ^ 2) 3 3 = q11EdgeS005G032082F02AtanH3 := by
  have hBridge1 : q11EdgeS005G032082F02AtanDown = N3.frac (-42617375485) (549755813888) := by simp only [q11EdgeS005G032082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42617375485 : Int) * (-42617375485 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1816240693229478985225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G032082F02AtanDown * q11EdgeS005G032082F02AtanDown) = N3.frac (1816240693229478985225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082F02AtanDown ^ 2) = (q11EdgeS005G032082F02AtanDown * q11EdgeS005G032082F02AtanDown) := pow_two q11EdgeS005G032082F02AtanDown
  have hBridge8 : (q11EdgeS005G032082F02AtanDown ^ 2) = N3.frac (1816240693229478985225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082F02AtanDown ^ 2)) = N3.frac (-1816240693229478985225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1816240693229478985225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082F02AtanH3 = N3.frac (9000981970818985710890506901676944062813595744239) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_639e45c3df7111be
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G032082F02AtanH4 = N3.frac (3308199837701164919574959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_14e91d2f1a644cb2
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1816240693229478985225 : Int) * (3308199837701164919574959 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-6008487166568013642113285822151017329640980775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G032082F02AtanDown ^ 2)) * q11EdgeS005G032082F02AtanH4) = N3.frac (-6008487166568013642113285822151017329640980775) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-6008487166568013642113285822151017329640980775 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9000981970818985710890506901676944062813595744239 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G032082F02AtanDown ^ 2)) * q11EdgeS005G032082F02AtanH4)) = N3.frac (9000981970818985710890506901676944062813595744239) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9000981970818985710890506901676944062813595744239 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9000981970818985710890506901676944062813595744239 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G032082F02AtanDown ^ 2)) * q11EdgeS005G032082F02AtanH4)) = q11EdgeS005G032082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G032082F02AtanDown ^ 2) 3 2 q11EdgeS005G032082F02AtanH4 q11EdgeS005G032082F02AtanH3 q11EdgeS005G032082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_721cd5142a957925 : q11EdgeS005G032082F02AtanH2 = N3.frac (19049901124631311235800158583705304831686226647663051307273775426572304637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G032082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082F02AtanH2_exact : hsum (-q11EdgeS005G032082F02AtanDown ^ 2) 2 4 = q11EdgeS005G032082F02AtanH2 := by
  have hBridge1 : q11EdgeS005G032082F02AtanDown = N3.frac (-42617375485) (549755813888) := by simp only [q11EdgeS005G032082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42617375485 : Int) * (-42617375485 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1816240693229478985225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G032082F02AtanDown * q11EdgeS005G032082F02AtanDown) = N3.frac (1816240693229478985225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082F02AtanDown ^ 2) = (q11EdgeS005G032082F02AtanDown * q11EdgeS005G032082F02AtanDown) := pow_two q11EdgeS005G032082F02AtanDown
  have hBridge8 : (q11EdgeS005G032082F02AtanDown ^ 2) = N3.frac (1816240693229478985225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082F02AtanDown ^ 2)) = N3.frac (-1816240693229478985225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1816240693229478985225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082F02AtanH2 = N3.frac (19049901124631311235800158583705304831686226647663051307273775426572304637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_721cd5142a957925
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G032082F02AtanH3 = N3.frac (9000981970818985710890506901676944062813595744239) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_639e45c3df7111be
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1816240693229478985225 : Int) * (9000981970818985710890506901676944062813595744239 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-16347949734426316593796933305321944501649484638652044727348344359868775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G032082F02AtanDown ^ 2)) * q11EdgeS005G032082F02AtanH3) = N3.frac (-16347949734426316593796933305321944501649484638652044727348344359868775) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-16347949734426316593796933305321944501649484638652044727348344359868775 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19049901124631311235800158583705304831686226647663051307273775426572304637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G032082F02AtanDown ^ 2)) * q11EdgeS005G032082F02AtanH3)) = N3.frac (19049901124631311235800158583705304831686226647663051307273775426572304637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19049901124631311235800158583705304831686226647663051307273775426572304637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19049901124631311235800158583705304831686226647663051307273775426572304637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G032082F02AtanDown ^ 2)) * q11EdgeS005G032082F02AtanH3)) = q11EdgeS005G032082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G032082F02AtanDown ^ 2) 2 3 q11EdgeS005G032082F02AtanH3 q11EdgeS005G032082F02AtanH2 q11EdgeS005G032082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f7e1cb2872f921c8 : q11EdgeS005G032082F02AtanH1 = N3.frac (1920474710819348026347707798478385514423441997401594647511194316117690210917943601827944531236511) (((693 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G032082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082F02AtanH1_exact : hsum (-q11EdgeS005G032082F02AtanDown ^ 2) 1 5 = q11EdgeS005G032082F02AtanH1 := by
  have hBridge1 : q11EdgeS005G032082F02AtanDown = N3.frac (-42617375485) (549755813888) := by simp only [q11EdgeS005G032082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42617375485 : Int) * (-42617375485 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1816240693229478985225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G032082F02AtanDown * q11EdgeS005G032082F02AtanDown) = N3.frac (1816240693229478985225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082F02AtanDown ^ 2) = (q11EdgeS005G032082F02AtanDown * q11EdgeS005G032082F02AtanDown) := pow_two q11EdgeS005G032082F02AtanDown
  have hBridge8 : (q11EdgeS005G032082F02AtanDown ^ 2) = N3.frac (1816240693229478985225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082F02AtanDown ^ 2)) = N3.frac (-1816240693229478985225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1816240693229478985225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082F02AtanH1 = N3.frac (1920474710819348026347707798478385514423441997401594647511194316117690210917943601827944531236511) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f7e1cb2872f921c8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G032082F02AtanH2 = N3.frac (19049901124631311235800158583705304831686226647663051307273775426572304637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_721cd5142a957925
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1816240693229478985225 : Int) * (19049901124631311235800158583705304831686226647663051307273775426572304637 : Int) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (-6919841124910680813425069198046276487592161443666250370706509690640869766931269481837664397665 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G032082F02AtanDown ^ 2)) * q11EdgeS005G032082F02AtanH2) = N3.frac (-6919841124910680813425069198046276487592161443666250370706509690640869766931269481837664397665) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 312 : Nat) : Int) + (-6919841124910680813425069198046276487592161443666250370706509690640869766931269481837664397665 : Int) * 3) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (1920474710819348026347707798478385514423441997401594647511194316117690210917943601827944531236511 : Int) * 3 * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G032082F02AtanDown ^ 2)) * q11EdgeS005G032082F02AtanH2)) = N3.frac (1920474710819348026347707798478385514423441997401594647511194316117690210917943601827944531236511) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1920474710819348026347707798478385514423441997401594647511194316117690210917943601827944531236511 : Int) * ((693 * 2 ^ 312 : Nat) : Int) = (1920474710819348026347707798478385514423441997401594647511194316117690210917943601827944531236511 : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G032082F02AtanDown ^ 2)) * q11EdgeS005G032082F02AtanH2)) = q11EdgeS005G032082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G032082F02AtanDown ^ 2) 1 4 q11EdgeS005G032082F02AtanH2 q11EdgeS005G032082F02AtanH1 q11EdgeS005G032082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_66bf129f0442f1c9 : q11EdgeS005G032082F02AtanH0 = N3.frac (1744069734502379726178028944137317293682059363627931283084426521748635336827716887572654268980985959449437698767338353257) (((693 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G032082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082F02AtanH0_exact : hsum (-q11EdgeS005G032082F02AtanDown ^ 2) 0 6 = q11EdgeS005G032082F02AtanH0 := by
  have hBridge1 : q11EdgeS005G032082F02AtanDown = N3.frac (-42617375485) (549755813888) := by simp only [q11EdgeS005G032082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42617375485 : Int) * (-42617375485 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1816240693229478985225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G032082F02AtanDown * q11EdgeS005G032082F02AtanDown) = N3.frac (1816240693229478985225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082F02AtanDown ^ 2) = (q11EdgeS005G032082F02AtanDown * q11EdgeS005G032082F02AtanDown) := pow_two q11EdgeS005G032082F02AtanDown
  have hBridge8 : (q11EdgeS005G032082F02AtanDown ^ 2) = N3.frac (1816240693229478985225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082F02AtanDown ^ 2)) = N3.frac (-1816240693229478985225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1816240693229478985225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082F02AtanH0 = N3.frac (1744069734502379726178028944137317293682059363627931283084426521748635336827716887572654268980985959449437698767338353257) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_66bf129f0442f1c9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G032082F02AtanH1 = N3.frac (1920474710819348026347707798478385514423441997401594647511194316117690210917943601827944531236511) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f7e1cb2872f921c8
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1816240693229478985225 : Int) * (1920474710819348026347707798478385514423441997401594647511194316117690210917943601827944531236511 : Int) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (-3488044320108215844971042384252265800837232495752207532416187316470915181727397464791267955669819051617865858749549975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G032082F02AtanDown ^ 2)) * q11EdgeS005G032082F02AtanH1) = N3.frac (-3488044320108215844971042384252265800837232495752207532416187316470915181727397464791267955669819051617865858749549975) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 390 : Nat) : Int) + (-3488044320108215844971042384252265800837232495752207532416187316470915181727397464791267955669819051617865858749549975 : Int) * 1) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (1744069734502379726178028944137317293682059363627931283084426521748635336827716887572654268980985959449437698767338353257 : Int) * 1 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G032082F02AtanDown ^ 2)) * q11EdgeS005G032082F02AtanH1)) = N3.frac (1744069734502379726178028944137317293682059363627931283084426521748635336827716887572654268980985959449437698767338353257) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1744069734502379726178028944137317293682059363627931283084426521748635336827716887572654268980985959449437698767338353257 : Int) * ((693 * 2 ^ 390 : Nat) : Int) = (1744069734502379726178028944137317293682059363627931283084426521748635336827716887572654268980985959449437698767338353257 : Int) * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G032082F02AtanDown ^ 2)) * q11EdgeS005G032082F02AtanH1)) = q11EdgeS005G032082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G032082F02AtanDown ^ 2) 0 5 q11EdgeS005G032082F02AtanH1 q11EdgeS005G032082F02AtanH0 q11EdgeS005G032082F02AtanH1_exact hBridge33
theorem q11EdgeS005G032082F02AtanP0_exact : (q11EdgeS005G032082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G032082F02AtanP0 := by
  have hBridge1 : q11EdgeS005G032082F02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G032082F02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G032082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d78f8d0456cc4c93 : q11EdgeS005G032082F02AtanP1 = N3.frac (1816240693229478985225) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G032082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082F02AtanP1_exact : (q11EdgeS005G032082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G032082F02AtanP1 := by
  have hBridge1 : q11EdgeS005G032082F02AtanP1 = N3.frac (1816240693229478985225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d78f8d0456cc4c93
  have hBridge2 : q11EdgeS005G032082F02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G032082F02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082F02AtanDown = N3.frac (-42617375485) (549755813888) := by simp only [q11EdgeS005G032082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-42617375485 : Int) * (-42617375485 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1816240693229478985225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G032082F02AtanDown * q11EdgeS005G032082F02AtanDown) = N3.frac (1816240693229478985225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082F02AtanDown ^ 2) = (q11EdgeS005G032082F02AtanDown * q11EdgeS005G032082F02AtanDown) := pow_two q11EdgeS005G032082F02AtanDown
  have hBridge10 : (q11EdgeS005G032082F02AtanDown ^ 2) = N3.frac (1816240693229478985225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1816240693229478985225 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1816240693229478985225 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G032082F02AtanP0 * (q11EdgeS005G032082F02AtanDown ^ 2)) = N3.frac (1816240693229478985225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1816240693229478985225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1816240693229478985225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082F02AtanP0 * (q11EdgeS005G032082F02AtanDown ^ 2)) = q11EdgeS005G032082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082F02AtanDown ^ 2) 0 q11EdgeS005G032082F02AtanP0 q11EdgeS005G032082F02AtanP1 q11EdgeS005G032082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_952f96e76c1234b7 : q11EdgeS005G032082F02AtanP2 = N3.frac (3298730255742698391360642126509895768300625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G032082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082F02AtanP2_exact : (q11EdgeS005G032082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G032082F02AtanP2 := by
  have hBridge1 : q11EdgeS005G032082F02AtanP2 = N3.frac (3298730255742698391360642126509895768300625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_952f96e76c1234b7
  have hBridge2 : q11EdgeS005G032082F02AtanP1 = N3.frac (1816240693229478985225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d78f8d0456cc4c93
  have hBridge3 : q11EdgeS005G032082F02AtanDown = N3.frac (-42617375485) (549755813888) := by simp only [q11EdgeS005G032082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-42617375485 : Int) * (-42617375485 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1816240693229478985225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G032082F02AtanDown * q11EdgeS005G032082F02AtanDown) = N3.frac (1816240693229478985225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082F02AtanDown ^ 2) = (q11EdgeS005G032082F02AtanDown * q11EdgeS005G032082F02AtanDown) := pow_two q11EdgeS005G032082F02AtanDown
  have hBridge10 : (q11EdgeS005G032082F02AtanDown ^ 2) = N3.frac (1816240693229478985225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1816240693229478985225 : Int) * (1816240693229478985225 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (3298730255742698391360642126509895768300625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G032082F02AtanP1 * (q11EdgeS005G032082F02AtanDown ^ 2)) = N3.frac (3298730255742698391360642126509895768300625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3298730255742698391360642126509895768300625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (3298730255742698391360642126509895768300625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082F02AtanP1 * (q11EdgeS005G032082F02AtanDown ^ 2)) = q11EdgeS005G032082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082F02AtanDown ^ 2) 1 q11EdgeS005G032082F02AtanP1 q11EdgeS005G032082F02AtanP2 q11EdgeS005G032082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ea9d296558886664 : q11EdgeS005G032082F02AtanP3 = N3.frac (5991288126467175027633677024330006823771971534163274147733265625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G032082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082F02AtanP3_exact : (q11EdgeS005G032082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G032082F02AtanP3 := by
  have hBridge1 : q11EdgeS005G032082F02AtanP3 = N3.frac (5991288126467175027633677024330006823771971534163274147733265625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ea9d296558886664
  have hBridge2 : q11EdgeS005G032082F02AtanP2 = N3.frac (3298730255742698391360642126509895768300625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_952f96e76c1234b7
  have hBridge3 : q11EdgeS005G032082F02AtanDown = N3.frac (-42617375485) (549755813888) := by simp only [q11EdgeS005G032082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-42617375485 : Int) * (-42617375485 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1816240693229478985225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G032082F02AtanDown * q11EdgeS005G032082F02AtanDown) = N3.frac (1816240693229478985225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082F02AtanDown ^ 2) = (q11EdgeS005G032082F02AtanDown * q11EdgeS005G032082F02AtanDown) := pow_two q11EdgeS005G032082F02AtanDown
  have hBridge10 : (q11EdgeS005G032082F02AtanDown ^ 2) = N3.frac (1816240693229478985225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3298730255742698391360642126509895768300625 : Int) * (1816240693229478985225 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (5991288126467175027633677024330006823771971534163274147733265625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G032082F02AtanP2 * (q11EdgeS005G032082F02AtanDown ^ 2)) = N3.frac (5991288126467175027633677024330006823771971534163274147733265625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5991288126467175027633677024330006823771971534163274147733265625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (5991288126467175027633677024330006823771971534163274147733265625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082F02AtanP2 * (q11EdgeS005G032082F02AtanDown ^ 2)) = q11EdgeS005G032082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082F02AtanDown ^ 2) 2 q11EdgeS005G032082F02AtanP2 q11EdgeS005G032082F02AtanP3 q11EdgeS005G032082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b3a9e1222d60c2f0 : q11EdgeS005G032082F02AtanP4 = N3.frac (10881621300152288333393962498421146990880982054621495647685425308788384654600375390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G032082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082F02AtanP4_exact : (q11EdgeS005G032082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G032082F02AtanP4 := by
  have hBridge1 : q11EdgeS005G032082F02AtanP4 = N3.frac (10881621300152288333393962498421146990880982054621495647685425308788384654600375390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b3a9e1222d60c2f0
  have hBridge2 : q11EdgeS005G032082F02AtanP3 = N3.frac (5991288126467175027633677024330006823771971534163274147733265625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ea9d296558886664
  have hBridge3 : q11EdgeS005G032082F02AtanDown = N3.frac (-42617375485) (549755813888) := by simp only [q11EdgeS005G032082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-42617375485 : Int) * (-42617375485 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1816240693229478985225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G032082F02AtanDown * q11EdgeS005G032082F02AtanDown) = N3.frac (1816240693229478985225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082F02AtanDown ^ 2) = (q11EdgeS005G032082F02AtanDown * q11EdgeS005G032082F02AtanDown) := pow_two q11EdgeS005G032082F02AtanDown
  have hBridge10 : (q11EdgeS005G032082F02AtanDown ^ 2) = N3.frac (1816240693229478985225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5991288126467175027633677024330006823771971534163274147733265625 : Int) * (1816240693229478985225 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (10881621300152288333393962498421146990880982054621495647685425308788384654600375390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G032082F02AtanP3 * (q11EdgeS005G032082F02AtanDown ^ 2)) = N3.frac (10881621300152288333393962498421146990880982054621495647685425308788384654600375390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10881621300152288333393962498421146990880982054621495647685425308788384654600375390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (10881621300152288333393962498421146990880982054621495647685425308788384654600375390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082F02AtanP3 * (q11EdgeS005G032082F02AtanDown ^ 2)) = q11EdgeS005G032082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082F02AtanDown ^ 2) 3 q11EdgeS005G032082F02AtanP3 q11EdgeS005G032082F02AtanP4 q11EdgeS005G032082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ff6c55658430140c : q11EdgeS005G032082F02AtanP5 = N3.frac (19763643413649256581740957754857288410851930003554239198494637051536160255305242222333551975669687978515625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G032082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082F02AtanP5_exact : (q11EdgeS005G032082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G032082F02AtanP5 := by
  have hBridge1 : q11EdgeS005G032082F02AtanP5 = N3.frac (19763643413649256581740957754857288410851930003554239198494637051536160255305242222333551975669687978515625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ff6c55658430140c
  have hBridge2 : q11EdgeS005G032082F02AtanP4 = N3.frac (10881621300152288333393962498421146990880982054621495647685425308788384654600375390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b3a9e1222d60c2f0
  have hBridge3 : q11EdgeS005G032082F02AtanDown = N3.frac (-42617375485) (549755813888) := by simp only [q11EdgeS005G032082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-42617375485 : Int) * (-42617375485 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1816240693229478985225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G032082F02AtanDown * q11EdgeS005G032082F02AtanDown) = N3.frac (1816240693229478985225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082F02AtanDown ^ 2) = (q11EdgeS005G032082F02AtanDown * q11EdgeS005G032082F02AtanDown) := pow_two q11EdgeS005G032082F02AtanDown
  have hBridge10 : (q11EdgeS005G032082F02AtanDown ^ 2) = N3.frac (1816240693229478985225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10881621300152288333393962498421146990880982054621495647685425308788384654600375390625 : Int) * (1816240693229478985225 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (19763643413649256581740957754857288410851930003554239198494637051536160255305242222333551975669687978515625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G032082F02AtanP4 * (q11EdgeS005G032082F02AtanDown ^ 2)) = N3.frac (19763643413649256581740957754857288410851930003554239198494637051536160255305242222333551975669687978515625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19763643413649256581740957754857288410851930003554239198494637051536160255305242222333551975669687978515625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (19763643413649256581740957754857288410851930003554239198494637051536160255305242222333551975669687978515625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082F02AtanP4 * (q11EdgeS005G032082F02AtanDown ^ 2)) = q11EdgeS005G032082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082F02AtanDown ^ 2) 4 q11EdgeS005G032082F02AtanP4 q11EdgeS005G032082F02AtanP5 q11EdgeS005G032082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_afaa26709a8b7d1d : q11EdgeS005G032082F02AtanP6 = N3.frac (35895533414346552267868994573619292868830822929260297639910021609782979074845854143204374425245760572039461748430272226806640625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G032082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082F02AtanP6_exact : (q11EdgeS005G032082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G032082F02AtanP6 := by
  have hBridge1 : q11EdgeS005G032082F02AtanP6 = N3.frac (35895533414346552267868994573619292868830822929260297639910021609782979074845854143204374425245760572039461748430272226806640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_afaa26709a8b7d1d
  have hBridge2 : q11EdgeS005G032082F02AtanP5 = N3.frac (19763643413649256581740957754857288410851930003554239198494637051536160255305242222333551975669687978515625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ff6c55658430140c
  have hBridge3 : q11EdgeS005G032082F02AtanDown = N3.frac (-42617375485) (549755813888) := by simp only [q11EdgeS005G032082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-42617375485 : Int) * (-42617375485 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1816240693229478985225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G032082F02AtanDown * q11EdgeS005G032082F02AtanDown) = N3.frac (1816240693229478985225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082F02AtanDown ^ 2) = (q11EdgeS005G032082F02AtanDown * q11EdgeS005G032082F02AtanDown) := pow_two q11EdgeS005G032082F02AtanDown
  have hBridge10 : (q11EdgeS005G032082F02AtanDown ^ 2) = N3.frac (1816240693229478985225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19763643413649256581740957754857288410851930003554239198494637051536160255305242222333551975669687978515625 : Int) * (1816240693229478985225 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (35895533414346552267868994573619292868830822929260297639910021609782979074845854143204374425245760572039461748430272226806640625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G032082F02AtanP5 * (q11EdgeS005G032082F02AtanDown ^ 2)) = N3.frac (35895533414346552267868994573619292868830822929260297639910021609782979074845854143204374425245760572039461748430272226806640625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (35895533414346552267868994573619292868830822929260297639910021609782979074845854143204374425245760572039461748430272226806640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (35895533414346552267868994573619292868830822929260297639910021609782979074845854143204374425245760572039461748430272226806640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082F02AtanP5 * (q11EdgeS005G032082F02AtanDown ^ 2)) = q11EdgeS005G032082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082F02AtanDown ^ 2) 5 q11EdgeS005G032082F02AtanP5 q11EdgeS005G032082F02AtanP6 q11EdgeS005G032082F02AtanP5_exact hBridge19
def q11EdgeS005G032082F02AtanSeries : QI := ⟨((-292034096620318892143268258676716555605531131062422911034276364233402199874625096390769391606333772140935692251942742446067889949491970679993800386854650065 : Rat) / (9009 * 2 ^ 507)), ((-292034096616883686832158956461966723642873794857387160153169929521696560169359386920571167377269630233556401974262506030579255833223278832362058518895132463 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS005G032082F02AtanShifted : QI := ⟨((301690583067551184416880336188445808248076690639469849632346717217686032420107947666574354505684147481631979047422112039620087686359682507901280527584388861401003572439547 : Rat) / (4295825958251953125 * 2 ^ 507)), ((301690583069189217958873828347003287888100988189474823099343999784263440353109552836635375351215338569357044099784477035930489926835728187775979006092536705496454830380549 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G032082F02AtanPositive : QI := ⟨((2525625454340539411188217068609222109686292665854949805549066928764640020851077660616563592873868566641418935636281574527818193600963599864848993159265732843268794160359931 : Rat) / (4295825958251953125 * 2 ^ 507)), ((2525625454342177444739210187228514557010322342426780902295580729944743420815468112202389405397808483640076428747043619257945837704630926269736520697900187299308043240887813 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G032082F02AtanValue : QI := ⟨((771408281935 : Rat) / 549755813888), ((48213017621 : Rat) / 34359738368)⟩
private theorem root158SharedFracBridge_4f3373ab5f9d9411 : q11EdgeS005G032082F02AtanSeries.lo = N3.frac (-292034096620318892143268258676716555605531131062422911034276364233402199874625096390769391606333772140935692251942742446067889949491970679993800386854650065) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G032082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_285f526007d61c22 : q11EdgeS005G032082F02AtanSeries.hi = N3.frac (-292034096616883686832158956461966723642873794857387160153169929521696560169359386920571167377269630233556401974262506030579255833223278832362058518895132463) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G032082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082F02AtanSeries_exact : atser q11EdgeS005G032082F02AtanRatio = q11EdgeS005G032082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G032082F02AtanRatio q11EdgeS005G032082F02AtanDown q11EdgeS005G032082F02AtanUp q11EdgeS005G032082F02AtanH0 q11EdgeS005G032082F02AtanP6 q11EdgeS005G032082F02AtanSeries
    q11EdgeS005G032082F02AtanDown_exact q11EdgeS005G032082F02AtanUp_exact q11EdgeS005G032082F02AtanH0_exact q11EdgeS005G032082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082F02AtanDown = N3.frac (-42617375485) (549755813888) := by simp only [q11EdgeS005G032082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G032082F02AtanUp = N3.frac (-85234750969) (1099511627776) := by simp only [q11EdgeS005G032082F02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G032082F02AtanH0 = N3.frac (1744069734502379726178028944137317293682059363627931283084426521748635336827716887572654268980985959449437698767338353257) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_66bf129f0442f1c9
  have hBridge7 : q11EdgeS005G032082F02AtanP6 = N3.frac (35895533414346552267868994573619292868830822929260297639910021609782979074845854143204374425245760572039461748430272226806640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_afaa26709a8b7d1d
  have hInt8 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-42617375485 : Int) * 1 < (0 : Int) * 549755813888 := by decide +kernel
  have hBridge11 : q11EdgeS005G032082F02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-42617375485 : Int) * (1744069734502379726178028944137317293682059363627931283084426521748635336827716887572654268980985959449437698767338353257 : Int) * (((693 * 2 ^ 429 : Nat) : Int) : Int) = (-74327674747312176416580543469498140505432342107791699324986834033254110935926259352959337199250866959369670280481980254795141704645 : Int) * 549755813888 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G032082F02AtanDown * q11EdgeS005G032082F02AtanH0) = N3.frac (-74327674747312176416580543469498140505432342107791699324986834033254110935926259352959337199250866959369670280481980254795141704645) (((693 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G032082F02AtanDown) = N3.frac (42617375485) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-42617375485) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (42617375485 : Int) * (35895533414346552267868994573619292868830822929260297639910021609782979074845854143204374425245760572039461748430272226806640625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1529773425753571103914951242533360879631146033717833697822904712558585368594603684516483785975229641703014133570147520830585686007080078125 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G032082F02AtanDown) * q11EdgeS005G032082F02AtanP6) = N3.frac (1529773425753571103914951242533360879631146033717833697822904712558585368594603684516483785975229641703014133570147520830585686007080078125) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1529773425753571103914951242533360879631146033717833697822904712558585368594603684516483785975229641703014133570147520830585686007080078125 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (1529773425753571103914951242533360879631146033717833697822904712558585368594603684516483785975229641703014133570147520830585686007080078125 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G032082F02AtanDown) * q11EdgeS005G032082F02AtanP6) / (13 : Rat)) = N3.frac (1529773425753571103914951242533360879631146033717833697822904712558585368594603684516483785975229641703014133570147520830585686007080078125) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt33 : ((-74327674747312176416580543469498140505432342107791699324986834033254110935926259352959337199250866959369670280481980254795141704645 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (1529773425753571103914951242533360879631146033717833697822904712558585368594603684516483785975229641703014133570147520830585686007080078125 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (-292034096620318892143268258676716555605531131062422911034276364233402199874625096390769391606333772140935692251942742446067889949491970679993800386854650065 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G032082F02AtanDown * q11EdgeS005G032082F02AtanH0) - (((-q11EdgeS005G032082F02AtanDown) * q11EdgeS005G032082F02AtanP6) / (13 : Rat))) = N3.frac (-292034096620318892143268258676716555605531131062422911034276364233402199874625096390769391606333772140935692251942742446067889949491970679993800386854650065) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt38 : ((-74327674747312176416580543469498140505432342107791699324986834033254110935926259352959337199250866959369670280481980254795141704645 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (1529773425753571103914951242533360879631146033717833697822904712558585368594603684516483785975229641703014133570147520830585686007080078125 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (-292034096620316771877300164227166529483108979824243742265873631315897017328693490191448519485627032294408330583659342068478761725028099488232994573866368815 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G032082F02AtanDown * q11EdgeS005G032082F02AtanH0) + (((-q11EdgeS005G032082F02AtanDown) * q11EdgeS005G032082F02AtanP6) / (13 : Rat))) = N3.frac (-292034096620316771877300164227166529483108979824243742265873631315897017328693490191448519485627032294408330583659342068478761725028099488232994573866368815) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-85234750969 : Int) * 549755813888 - (-42617375485 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge44 : (q11EdgeS005G032082F02AtanUp - q11EdgeS005G032082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt48 : ((-292034096620316771877300164227166529483108979824243742265873631315897017328693490191448519485627032294408330583659342068478761725028099488232994573866368815 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 507 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (-292034096616883686832158956461966723642873794857387160153169929521696560169359386920571167377269630233556401974262506030579255833223278832362058518895132463 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G032082F02AtanDown * q11EdgeS005G032082F02AtanH0) + (((-q11EdgeS005G032082F02AtanDown) * q11EdgeS005G032082F02AtanP6) / (13 : Rat))) + (q11EdgeS005G032082F02AtanUp - q11EdgeS005G032082F02AtanDown)) = N3.frac (-292034096616883686832158956461966723642873794857387160153169929521696560169359386920571167377269630233556401974262506030579255833223278832362058518895132463) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G032082F02AtanSeries.lo = N3.frac (-292034096620318892143268258676716555605531131062422911034276364233402199874625096390769391606333772140935692251942742446067889949491970679993800386854650065) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4f3373ab5f9d9411
  have hBridge53 : q11EdgeS005G032082F02AtanSeries.hi = N3.frac (-292034096616883686832158956461966723642873794857387160153169929521696560169359386920571167377269630233556401974262506030579255833223278832362058518895132463) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_285f526007d61c22
  have hInt54 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt56 : (-292034096620318892143268258676716555605531131062422911034276364233402199874625096390769391606333772140935692251942742446067889949491970679993800386854650065 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (-292034096620318892143268258676716555605531131062422911034276364233402199874625096390769391606333772140935692251942742446067889949491970679993800386854650065 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G032082F02AtanDown * q11EdgeS005G032082F02AtanH0) - (((-q11EdgeS005G032082F02AtanDown) * q11EdgeS005G032082F02AtanP6) / (13 : Rat))) = q11EdgeS005G032082F02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt60 : (-292034096616883686832158956461966723642873794857387160153169929521696560169359386920571167377269630233556401974262506030579255833223278832362058518895132463 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (-292034096616883686832158956461966723642873794857387160153169929521696560169359386920571167377269630233556401974262506030579255833223278832362058518895132463 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G032082F02AtanDown * q11EdgeS005G032082F02AtanH0) + (((-q11EdgeS005G032082F02AtanDown) * q11EdgeS005G032082F02AtanP6) / (13 : Rat))) + (q11EdgeS005G032082F02AtanUp - q11EdgeS005G032082F02AtanDown)) = q11EdgeS005G032082F02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_1d5a927c9d84bdfd : q11EdgeS005G032082F02AtanShifted.lo = N3.frac (301690583067551184416880336188445808248076690639469849632346717217686032420107947666574354505684147481631979047422112039620087686359682507901280527584388861401003572439547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G032082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2785a4aeee19c690 : q11EdgeS005G032082F02AtanShifted.hi = N3.frac (301690583069189217958873828347003287888100988189474823099343999784263440353109552836635375351215338569357044099784477035930489926835728187775979006092536705496454830380549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G032082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082F02AtanShifted_exact : atanS q11EdgeS005G032082F02AtanReduced = q11EdgeS005G032082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G032082F02AtanReduced q11EdgeS005G032082F02AtanRatio q11EdgeS005G032082F02AtanIndex q11EdgeS005G032082F02AtanSeries q11EdgeS005G032082F02AtanShifted
    q11EdgeS005G032082F02AtanIndex_exact q11EdgeS005G032082F02AtanRatio_exact q11EdgeS005G032082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G032082F02AtanSeries.lo = N3.frac (-292034096620318892143268258676716555605531131062422911034276364233402199874625096390769391606333772140935692251942742446067889949491970679993800386854650065) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4f3373ab5f9d9411
  have hBridge9 : q11EdgeS005G032082F02AtanSeries.hi = N3.frac (-292034096616883686832158956461966723642873794857387160153169929521696560169359386920571167377269630233556401974262506030579255833223278832362058518895132463) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_285f526007d61c22
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (-292034096620318892143268258676716555605531131062422911034276364233402199874625096390769391606333772140935692251942742446067889949491970679993800386854650065 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (301690583067551184416880336188445808248076690639469849632346717217686032420107947666574354505684147481631979047422112039620087686359682507901280527584388861401003572439547 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G032082F02AtanSeries.lo) = N3.frac (301690583067551184416880336188445808248076690639469849632346717217686032420107947666574354505684147481631979047422112039620087686359682507901280527584388861401003572439547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (-292034096616883686832158956461966723642873794857387160153169929521696560169359386920571167377269630233556401974262506030579255833223278832362058518895132463 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (301690583069189217958873828347003287888100988189474823099343999784263440353109552836635375351215338569357044099784477035930489926835728187775979006092536705496454830380549 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G032082F02AtanSeries.hi) = N3.frac (301690583069189217958873828347003287888100988189474823099343999784263440353109552836635375351215338569357044099784477035930489926835728187775979006092536705496454830380549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G032082F02AtanShifted.lo = N3.frac (301690583067551184416880336188445808248076690639469849632346717217686032420107947666574354505684147481631979047422112039620087686359682507901280527584388861401003572439547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1d5a927c9d84bdfd
  have hBridge21 : q11EdgeS005G032082F02AtanShifted.hi = N3.frac (301690583069189217958873828347003287888100988189474823099343999784263440353109552836635375351215338569357044099784477035930489926835728187775979006092536705496454830380549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2785a4aeee19c690
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (301690583067551184416880336188445808248076690639469849632346717217686032420107947666574354505684147481631979047422112039620087686359682507901280527584388861401003572439547 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (301690583067551184416880336188445808248076690639469849632346717217686032420107947666574354505684147481631979047422112039620087686359682507901280527584388861401003572439547 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G032082F02AtanSeries.lo) = q11EdgeS005G032082F02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (301690583069189217958873828347003287888100988189474823099343999784263440353109552836635375351215338569357044099784477035930489926835728187775979006092536705496454830380549 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (301690583069189217958873828347003287888100988189474823099343999784263440353109552836635375351215338569357044099784477035930489926835728187775979006092536705496454830380549 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G032082F02AtanSeries.hi) = q11EdgeS005G032082F02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G032082F02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_66e43d212e95dd4d : q11EdgeS005G032082F02AtanPositive.lo = N3.frac (2525625454340539411188217068609222109686292665854949805549066928764640020851077660616563592873868566641418935636281574527818193600963599864848993159265732843268794160359931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G032082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1c4e5c00923bfbf5 : q11EdgeS005G032082F02AtanPositive.hi = N3.frac (2525625454342177444739210187228514557010322342426780902295580729944743420815468112202389405397808483640076428747043619257945837704630926269736520697900187299308043240887813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G032082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082F02AtanPositive_exact : atanP q11EdgeS005G032082F02AtanMagnitude = q11EdgeS005G032082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G032082F02AtanMagnitude q11EdgeS005G032082F02AtanReduced q11EdgeS005G032082F02AtanShifted q11EdgeS005G032082F02AtanPositive
    q11EdgeS005G032082F02AtanReduced_exact q11EdgeS005G032082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082F02AtanMagnitude = N3.frac (14538469077314785476181) (2459913619230000000000) := by simp only [q11EdgeS005G032082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (2459913619230000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 2459913619230000000000 < (14538469077314785476181 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G032082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G032082F02AtanShifted.lo = N3.frac (301690583067551184416880336188445808248076690639469849632346717217686032420107947666574354505684147481631979047422112039620087686359682507901280527584388861401003572439547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1d5a927c9d84bdfd
  have hBridge24 : q11EdgeS005G032082F02AtanShifted.hi = N3.frac (301690583069189217958873828347003287888100988189474823099343999784263440353109552836635375351215338569357044099784477035930489926835728187775979006092536705496454830380549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2785a4aeee19c690
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (301690583069189217958873828347003287888100988189474823099343999784263440353109552836635375351215338569357044099784477035930489926835728187775979006092536705496454830380549 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2525625454340539411188217068609222109686292665854949805549066928764640020851077660616563592873868566641418935636281574527818193600963599864848993159265732843268794160359931 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G032082F02AtanShifted.hi) = N3.frac (2525625454340539411188217068609222109686292665854949805549066928764640020851077660616563592873868566641418935636281574527818193600963599864848993159265732843268794160359931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (301690583067551184416880336188445808248076690639469849632346717217686032420107947666574354505684147481631979047422112039620087686359682507901280527584388861401003572439547 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2525625454342177444739210187228514557010322342426780902295580729944743420815468112202389405397808483640076428747043619257945837704630926269736520697900187299308043240887813 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G032082F02AtanShifted.lo) = N3.frac (2525625454342177444739210187228514557010322342426780902295580729944743420815468112202389405397808483640076428747043619257945837704630926269736520697900187299308043240887813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G032082F02AtanPositive.lo = N3.frac (2525625454340539411188217068609222109686292665854949805549066928764640020851077660616563592873868566641418935636281574527818193600963599864848993159265732843268794160359931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_66e43d212e95dd4d
  have hBridge46 : q11EdgeS005G032082F02AtanPositive.hi = N3.frac (2525625454342177444739210187228514557010322342426780902295580729944743420815468112202389405397808483640076428747043619257945837704630926269736520697900187299308043240887813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1c4e5c00923bfbf5
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (2525625454340539411188217068609222109686292665854949805549066928764640020851077660616563592873868566641418935636281574527818193600963599864848993159265732843268794160359931 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2525625454340539411188217068609222109686292665854949805549066928764640020851077660616563592873868566641418935636281574527818193600963599864848993159265732843268794160359931 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G032082F02AtanShifted.hi) = q11EdgeS005G032082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2525625454342177444739210187228514557010322342426780902295580729944743420815468112202389405397808483640076428747043619257945837704630926269736520697900187299308043240887813 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2525625454342177444739210187228514557010322342426780902295580729944743420815468112202389405397808483640076428747043619257945837704630926269736520697900187299308043240887813 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G032082F02AtanShifted.lo) = q11EdgeS005G032082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G032082F02AtanValue_exact : atanI q11EdgeS005G032082F02AtanArgument = q11EdgeS005G032082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G032082F02AtanArgument q11EdgeS005G032082F02AtanMagnitude q11EdgeS005G032082F02AtanPositive q11EdgeS005G032082F02AtanValue
    q11EdgeS005G032082F02AtanMagnitude_exact q11EdgeS005G032082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082F02AtanArgument = N3.frac (14538469077314785476181) (2459913619230000000000) := by simp only [q11EdgeS005G032082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (2459913619230000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 2459913619230000000000 ≤ (14538469077314785476181 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G032082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G032082F02AtanPositive.lo = N3.frac (2525625454340539411188217068609222109686292665854949805549066928764640020851077660616563592873868566641418935636281574527818193600963599864848993159265732843268794160359931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_66e43d212e95dd4d
  have hBridge10 : q11EdgeS005G032082F02AtanPositive.hi = N3.frac (2525625454342177444739210187228514557010322342426780902295580729944743420815468112202389405397808483640076428747043619257945837704630926269736520697900187299308043240887813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1c4e5c00923bfbf5
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1542816563870 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (2525625454340539411188217068609222109686292665854949805549066928764640020851077660616563592873868566641418935636281574527818193600963599864848993159265732843268794160359931 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1535589222902971207600624124966305303892809245961014081298127034858863642427058824932265954907801237899656151186582197633395642886518432683339506634896551962030907857043456 rfl
  have hInt13 : (2525625454340539411188217068609222109686292665854949805549066928764640020851077660616563592873868566641418935636281574527818193600963599864848993159265732843268794160359931 : Int) * 1099511627776 < ((1542816563870 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 264336069244022329200451679398919352010494476744184324979642248294094693254686357254219656772134708863792221451673947369170169138742889705420057882479448037969092142956543 rfl
  have hBridge14 : (rdn q11EdgeS005G032082F02AtanPositive.lo) = N3.frac (1542816563870) 1099511627776 := root129_rdn_cert (1542816563870 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1542816563872 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2525625454342177444739210187228514557010322342426780902295580729944743420815468112202389405397808483640076428747043619257945837704630926269736520697900187299308043240887813 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1536700866760123025272440715227685655214326095950542863805076790544831165508373340140765451244097948049689443569094649310100377485048556498575689314971942237953751030693887 rfl
  have hInt17 : (2525625454342177444739210187228514557010322342426780902295580729944743420815468112202389405397808483640076428747043619257945837704630926269736520697900187299308043240887813 : Int) * 1099511627776 ≤ (1542816563872 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 263224425386870511528635089137539000688977626754655542472692492608127170173371842045720160435837998713758929069161495692465434540212765890183875202404057762046248969306112 rfl
  have hBridge18 : (rup q11EdgeS005G032082F02AtanPositive.hi) = N3.frac (1542816563872) 1099511627776 := root129_rup_cert (1542816563872 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G032082F02AtanValue.lo = N3.frac (771408281935) (549755813888) := by simp only [q11EdgeS005G032082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G032082F02AtanValue.hi = N3.frac (48213017621) (34359738368) := by simp only [q11EdgeS005G032082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1542816563870 : Int) * 549755813888 = (771408281935 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G032082F02AtanPositive.lo) = q11EdgeS005G032082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1542816563872 : Int) * 34359738368 = (48213017621 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G032082F02AtanPositive.hi) = q11EdgeS005G032082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G032082F02 : EV := ⟨⟨((189677577101 : Rat) / 549755813888), ((379355154233 : Rat) / 1099511627776)⟩, ⟨((248557529365 : Rat) / 274877906944), ((31069691171 : Rat) / 34359738368)⟩, ⟨((771408281935 : Rat) / 549755813888), ((48213017621 : Rat) / 34359738368)⟩⟩
theorem q11EdgeS005G032082F02AtU_exact : edge q11EdgeS005G032082F02U q11EdgeS005G032082Y = q11EdgeS005G032082F02 := by
  refine q11Edge082_exact q11EdgeS005G032082F02U q11EdgeS005G032082Y q11EdgeS005G032082F02LogArgument q11EdgeS005G032082F02AtanArgument q11EdgeS005G032082F02LogValue q11EdgeS005G032082F02AtanValue q11EdgeS005G032082F02
    q11EdgeS005G032082F02LogArgument_exact q11EdgeS005G032082F02AtanArgument_exact q11EdgeS005G032082F02LogValue_exact q11EdgeS005G032082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082F02U = N3.frac (14538469077314785476181) (5969507650572297845000) := by simp only [q11EdgeS005G032082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 5969507650572297845000 ≤ (14538469077314785476181 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G032082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (5213543799626461 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 5213543799626461 ≤ (2148396174000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G032082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G032082F02LogValue.lo = N3.frac (248557529365) (137438953472) := by simp only [q11EdgeS005G032082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G032082F02LogValue.hi = N3.frac (31069691171) (17179869184) := by simp only [q11EdgeS005G032082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (248557529365 : Int) * (274877906944 : Int) = (248557529365 : Int) * 2 * 137438953472 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082F02LogValue.lo) = N3.frac (248557529365) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (31069691171 : Int) * (34359738368 : Int) = (31069691171 : Int) * 2 * 17179869184 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082F02LogValue.hi) = N3.frac (31069691171) (34359738368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G032082F02AtanValue.lo = N3.frac (771408281935) (549755813888) := by simp only [q11EdgeS005G032082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G032082F02AtanValue.hi = N3.frac (48213017621) (34359738368) := by simp only [q11EdgeS005G032082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((248557529365 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-26320377579 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082F02LogValue.lo) - (1 : Rat)) = N3.frac (-26320377579) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1640885768475508155382161735680000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (14538469077314785476181 : Int) * (-26320377579 : Int) * (1640885768475508155382161735680000 : Int) = (-382657995535540897172469230945799 : Int) * 5969507650572297845000 * 274877906944 := by decide +kernel
  have hBridge47 : (q11EdgeS005G032082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082F02LogValue.lo) - (1 : Rat))) = N3.frac (-382657995535540897172469230945799) (1640885768475508155382161735680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (5213543799626461 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (22392000115659227011219456 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (2148396174000000 : Int) * (771408281935 : Int) * (22392000115659227011219456 : Int) = (12947582824227088411640625 : Int) * 5213543799626461 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G032082Y * q11EdgeS005G032082F02AtanValue.lo) = N3.frac (12947582824227088411640625) (22392000115659227011219456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1640885768475508155382161735680000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (22392000115659227011219456 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (1640885768475508155382161735680000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-382657995535540897172469230945799 : Int) * 22392000115659227011219456 + (12947582824227088411640625 : Int) * 1640885768475508155382161735680000) * (1640885768475508155382161735680000 : Int) = (566140873823820141632555769054201 : Int) * 1640885768475508155382161735680000 * 22392000115659227011219456 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G032082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G032082Y * q11EdgeS005G032082F02AtanValue.lo)) = N3.frac (566140873823820141632555769054201) (1640885768475508155382161735680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((31069691171 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (-3290047197 : Int) * 34359738368 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082F02LogValue.hi) - (1 : Rat)) = N3.frac (-3290047197) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (205110721059438519422770216960000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (14538469077314785476181 : Int) * (-3290047197 : Int) * (205110721059438519422770216960000 : Int) = (-47832249436490686242565609314657 : Int) * 5969507650572297845000 * 34359738368 := by decide +kernel
  have hBridge67 : (q11EdgeS005G032082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082F02LogValue.hi) - (1 : Rat))) = N3.frac (-47832249436490686242565609314657) (205110721059438519422770216960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (5213543799626461 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (196863132258925543424 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (2148396174000000 : Int) * (48213017621 : Int) * (196863132258925543424 : Int) = (113830908217082859375 : Int) * 5213543799626461 * 34359738368 := by decide +kernel
  have hBridge72 : (q11EdgeS005G032082Y * q11EdgeS005G032082F02AtanValue.hi) = N3.frac (113830908217082859375) (196863132258925543424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (205110721059438519422770216960000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (196863132258925543424 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (205110721059438519422770216960000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-47832249436490686242565609314657 : Int) * 196863132258925543424 + (113830908217082859375 : Int) * 205110721059438519422770216960000) * (205110721059438519422770216960000 : Int) = (70767609233583188209264390685343 : Int) * 205110721059438519422770216960000 * 196863132258925543424 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G032082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G032082Y * q11EdgeS005G032082F02AtanValue.hi)) = N3.frac (70767609233583188209264390685343) (205110721059438519422770216960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1640885768475508155382161735680000 : Nat) := by decide +kernel
  have hInt79 : (379355154202 : Int) * 1640885768475508155382161735680000 ≤ (566140873823820141632555769054201 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (566140873823820141632555769054201 : Int) * 1099511627776 < ((379355154202 : Int)+1) * 1640885768475508155382161735680000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G032082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G032082Y * q11EdgeS005G032082F02AtanValue.lo))) = N3.frac (379355154202) 1099511627776 := root129_rdn_cert (379355154202 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (205110721059438519422770216960000 : Nat) := by decide +kernel
  have hInt83 : ((379355154233 : Int)-1) * 205110721059438519422770216960000 < (70767609233583188209264390685343 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (70767609233583188209264390685343 : Int) * 1099511627776 ≤ (379355154233 : Int) * 205110721059438519422770216960000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G032082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G032082Y * q11EdgeS005G032082F02AtanValue.hi))) = N3.frac (379355154233) 1099511627776 := root129_rup_cert (379355154233 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G032082F02.g.lo = N3.frac (189677577101) (549755813888) := by simp only [q11EdgeS005G032082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (379355154202 : Int) * 549755813888 = (189677577101 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G032082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G032082Y * q11EdgeS005G032082F02AtanValue.lo))) = q11EdgeS005G032082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G032082F02.g.hi = N3.frac (379355154233) (1099511627776) := by simp only [q11EdgeS005G032082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (379355154233 : Int) * 1099511627776 = (379355154233 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G032082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G032082Y * q11EdgeS005G032082F02AtanValue.hi))) = q11EdgeS005G032082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G032082F02.l.lo = N3.frac (248557529365) (274877906944) := by simp only [q11EdgeS005G032082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (248557529365 : Int) * 274877906944 = (248557529365 : Int) * 274877906944 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082F02LogValue.lo) = q11EdgeS005G032082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G032082F02.l.hi = N3.frac (31069691171) (34359738368) := by simp only [q11EdgeS005G032082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (31069691171 : Int) * 34359738368 = (31069691171 : Int) * 34359738368 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082F02LogValue.hi) = q11EdgeS005G032082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G032082F02.a.lo = N3.frac (771408281935) (549755813888) := by simp only [q11EdgeS005G032082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (771408281935 : Int) * 549755813888 = (771408281935 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G032082F02AtanValue.lo = q11EdgeS005G032082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G032082F02.a.hi = N3.frac (48213017621) (34359738368) := by simp only [q11EdgeS005G032082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (48213017621 : Int) * 34359738368 = (48213017621 : Int) * 34359738368 := by decide +kernel
  have hBridge115 : q11EdgeS005G032082F02AtanValue.hi = q11EdgeS005G032082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G032082F02_exact : edge (q11EdgeS005G032082X + frequencyEdge 2) q11EdgeS005G032082Y = q11EdgeS005G032082F02 := by
  rw [q11EdgeS005G032082F02U_exact]
  exact q11EdgeS005G032082F02AtU_exact

end Li2Lean.P0.Q11Data
end
