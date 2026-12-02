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

def q11EdgeS005G032082F00U : Rat := ((2599453776170189786181 : Rat) / 5969507650572297845000)
def q11EdgeS005G032082F00LogArgument : Rat := ((12808334948518696566471530702232334498564761 : Rat) / 35635021590241195227939553323391644025000000)
def q11EdgeS005G032082F00AtanArgument : Rat := ((866484592056729928727 : Rat) / 819971206410000000000)
theorem q11EdgeS005G032082F00U_exact : q11EdgeS005G032082X + frequencyEdge 0 = q11EdgeS005G032082F00U := by
  have hBridge1 : q11EdgeS005G032082X = N3.frac (-385300049115959136319) (5969507650572297845000) := by simp only [q11EdgeS005G032082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-385300049115959136319 : Int) * 2 + (1 : Int) * 5969507650572297845000) * (5969507650572297845000 : Int) = (2599453776170189786181 : Int) * 5969507650572297845000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G032082X + frequencyEdge 0) = N3.frac (2599453776170189786181) (5969507650572297845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G032082F00U = N3.frac (2599453776170189786181) (5969507650572297845000) := by simp only [q11EdgeS005G032082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2599453776170189786181 : Int) * 5969507650572297845000 = (2599453776170189786181 : Int) * 5969507650572297845000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G032082X + frequencyEdge 0) = q11EdgeS005G032082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G032082F00LogArgument_exact : q11EdgeS005G032082F00U ^ 2 + q11EdgeS005G032082Y ^ 2 = q11EdgeS005G032082F00LogArgument := by
  have hBridge1 : q11EdgeS005G032082F00U = N3.frac (2599453776170189786181) (5969507650572297845000) := by simp only [q11EdgeS005G032082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (35635021590241195227939553323391644025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2599453776170189786181 : Int) * (2599453776170189786181 : Int) * (35635021590241195227939553323391644025000000 : Int) = (6757159934445459140678630702232334498564761 : Int) * 5969507650572297845000 * 5969507650572297845000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082F00U * q11EdgeS005G032082F00U) = N3.frac (6757159934445459140678630702232334498564761) (35635021590241195227939553323391644025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082F00U ^ 2) = (q11EdgeS005G032082F00U * q11EdgeS005G032082F00U) := pow_two q11EdgeS005G032082F00U
  have hBridge8 : (q11EdgeS005G032082F00U ^ 2) = N3.frac (6757159934445459140678630702232334498564761) (35635021590241195227939553323391644025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((6757159934445459140678630702232334498564761 : Int) * 27181038950623516125123131384521 + (4615606120457838276000000000000 : Int) * 35635021590241195227939553323391644025000000) * (35635021590241195227939553323391644025000000 : Int) = (12808334948518696566471530702232334498564761 : Int) * 35635021590241195227939553323391644025000000 * 27181038950623516125123131384521 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G032082F00U ^ 2) + (q11EdgeS005G032082Y ^ 2)) = N3.frac (12808334948518696566471530702232334498564761) (35635021590241195227939553323391644025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G032082F00LogArgument = N3.frac (12808334948518696566471530702232334498564761) (35635021590241195227939553323391644025000000) := by simp only [q11EdgeS005G032082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (35635021590241195227939553323391644025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (35635021590241195227939553323391644025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (12808334948518696566471530702232334498564761 : Int) * 35635021590241195227939553323391644025000000 = (12808334948518696566471530702232334498564761 : Int) * 35635021590241195227939553323391644025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G032082F00U ^ 2) + (q11EdgeS005G032082Y ^ 2)) = q11EdgeS005G032082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G032082F00AtanArgument_exact : q11EdgeS005G032082F00U / q11EdgeS005G032082Y = q11EdgeS005G032082F00AtanArgument := by
  have hBridge1 : q11EdgeS005G032082F00U = N3.frac (2599453776170189786181) (5969507650572297845000) := by simp only [q11EdgeS005G032082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082Y = N3.frac (2148396174000000) (5213543799626461) := by simp only [q11EdgeS005G032082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5213543799626461 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (819971206410000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2148396174000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (2599453776170189786181 : Int) * 5213543799626461 * (819971206410000000000 : Int) = (866484592056729928727 : Int) * 5969507650572297845000 * (2148396174000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082F00U / q11EdgeS005G032082Y) = N3.frac (866484592056729928727) (819971206410000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G032082F00AtanArgument = N3.frac (866484592056729928727) (819971206410000000000) := by simp only [q11EdgeS005G032082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (819971206410000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (819971206410000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (866484592056729928727 : Int) * 819971206410000000000 = (866484592056729928727 : Int) * 819971206410000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G032082F00U / q11EdgeS005G032082Y) = q11EdgeS005G032082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G032082F00LogK : Int := -1
def q11EdgeS005G032082F00LogDown : Rat := ((395198671977 : Rat) / 549755813888)
def q11EdgeS005G032082F00LogUp : Rat := ((790397343955 : Rat) / 1099511627776)
def q11EdgeS005G032082F00LogY : Rat := ((-154557141911 : Rat) / 944954485865)
theorem q11EdgeS005G032082F00LogK_exact : logRed q11EdgeS005G032082F00LogArgument = q11EdgeS005G032082F00LogK := by
  have hBridge1 : q11EdgeS005G032082F00LogArgument = N3.frac (12808334948518696566471530702232334498564761) (35635021590241195227939553323391644025000000) := by simp only [q11EdgeS005G032082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (35635021590241195227939553323391644025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-6671667717885265202531266826741568021723159 : Int) * 12808334948518696566471530702232334498564761 + (2398004855405938053706557951572632836322543 : Int) * 35635021590241195227939553323391644025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G032082F00LogArgument.num = (12808334948518696566471530702232334498564761 : Int) ∧ q11EdgeS005G032082F00LogArgument.den = (35635021590241195227939553323391644025000000 : Nat) := N3.canonical hInt2 (-6671667717885265202531266826741568021723159) (2398004855405938053706557951572632836322543) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 12808334948518696566471530702232334498564761 := by decide +kernel
  have hInt6 : (12808334948518696566471530702232334498564761 : Nat) < 2 ^ (143 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 12808334948518696566471530702232334498564761 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 35635021590241195227939553323391644025000000 := by decide +kernel
  have hInt9 : (35635021590241195227939553323391644025000000 : Nat) < 2 ^ (144 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 35635021590241195227939553323391644025000000 = 144 := N3.log2 hInt8 hInt9
  have hInt11 : (-1 : Int) < 0 := by decide +kernel
  have hInt12 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge13 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge13]
  have hBridge16 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge15
  have hBridge17 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge16.trans hBridge14
  have hInt18 : (35635021590241195227939553323391644025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (17817510795120597613969776661695822012500000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (12808334948518696566471530702232334498564761 : Int) * 2 * (17817510795120597613969776661695822012500000 : Int) = (12808334948518696566471530702232334498564761 : Int) * 35635021590241195227939553323391644025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G032082F00LogArgument / pow2z (-1 : Int)) = N3.frac (12808334948518696566471530702232334498564761) (17817510795120597613969776661695822012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (17817510795120597613969776661695822012500000 : Int) := by decide +kernel
  have hInt41 : 0 < (3 : Int) := by decide +kernel
  have hInt42 : (12808334948518696566471530702232334498564761 : Int) * 3 ≤ (4 : Int) * 17817510795120597613969776661695822012500000 := by decide +kernel
  have hBridge43 : (q11EdgeS005G032082F00LogArgument / pow2z (-1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : 0 < (17817510795120597613969776661695822012500000 : Int) := by decide +kernel
  have hInt46 : (2 : Int) * 17817510795120597613969776661695822012500000 ≤ (12808334948518696566471530702232334498564761 : Int) * 3 := by decide +kernel
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G032082F00LogArgument / pow2z (-1 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (143 : Int) - 144 = -1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G032082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G032082F00LogArgument.den : Int) = -1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 12808334948518696566471530702232334498564761 : Int) - (Nat.log2 35635021590241195227939553323391644025000000 : Int)) = -1
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS005G032082F00LogArgument (-1) he hBridge43 hBridge47
theorem q11EdgeS005G032082F00LogDown_exact : rdn (q11EdgeS005G032082F00LogArgument / pow2z q11EdgeS005G032082F00LogK) = q11EdgeS005G032082F00LogDown := by
  have hInt1 : (-1 : Int) < 0 := by decide +kernel
  have hInt2 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge3 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge3]
  have hBridge6 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge5
  have hBridge7 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS005G032082F00LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G032082F00LogK]
  have hBridge9 : pow2z q11EdgeS005G032082F00LogK = N3.frac (1) (2) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G032082F00LogArgument = N3.frac (12808334948518696566471530702232334498564761) (35635021590241195227939553323391644025000000) := by simp only [q11EdgeS005G032082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (35635021590241195227939553323391644025000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (17817510795120597613969776661695822012500000 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (12808334948518696566471530702232334498564761 : Int) * 2 * (17817510795120597613969776661695822012500000 : Int) = (12808334948518696566471530702232334498564761 : Int) * 35635021590241195227939553323391644025000000 * (1 : Int) := by decide +kernel
  have hBridge16 : (q11EdgeS005G032082F00LogArgument / pow2z q11EdgeS005G032082F00LogK) = N3.frac (12808334948518696566471530702232334498564761) (17817510795120597613969776661695822012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (17817510795120597613969776661695822012500000 : Nat) := by decide +kernel
  have hInt18 : (790397343954 : Int) * 17817510795120597613969776661695822012500000 ≤ (12808334948518696566471530702232334498564761 : Int) * 1099511627776 := by decide +kernel
  have hInt19 : (12808334948518696566471530702232334498564761 : Int) * 1099511627776 < ((790397343954 : Int)+1) * 17817510795120597613969776661695822012500000 := by decide +kernel
  have hBridge20 : (rdn (q11EdgeS005G032082F00LogArgument / pow2z q11EdgeS005G032082F00LogK)) = N3.frac (790397343954) 1099511627776 := root129_rdn_cert (790397343954 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G032082F00LogDown = N3.frac (395198671977) (549755813888) := by simp only [q11EdgeS005G032082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (790397343954 : Int) * 549755813888 = (395198671977 : Int) * 1099511627776 := by decide +kernel
  have hBridge25 : (rdn (q11EdgeS005G032082F00LogArgument / pow2z q11EdgeS005G032082F00LogK)) = q11EdgeS005G032082F00LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS005G032082F00LogUp_exact : rup (q11EdgeS005G032082F00LogArgument / pow2z q11EdgeS005G032082F00LogK) = q11EdgeS005G032082F00LogUp := by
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
  have hBridge15 : pow2z q11EdgeS005G032082F00LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G032082F00LogK]
  have hBridge16 : pow2z q11EdgeS005G032082F00LogK = N3.frac (1) (2) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS005G032082F00LogArgument = N3.frac (12808334948518696566471530702232334498564761) (35635021590241195227939553323391644025000000) := by simp only [q11EdgeS005G032082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (35635021590241195227939553323391644025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (17817510795120597613969776661695822012500000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (12808334948518696566471530702232334498564761 : Int) * 2 * (17817510795120597613969776661695822012500000 : Int) = (12808334948518696566471530702232334498564761 : Int) * 35635021590241195227939553323391644025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G032082F00LogArgument / pow2z q11EdgeS005G032082F00LogK) = N3.frac (12808334948518696566471530702232334498564761) (17817510795120597613969776661695822012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (17817510795120597613969776661695822012500000 : Nat) := by decide +kernel
  have hInt25 : ((790397343955 : Int)-1) * 17817510795120597613969776661695822012500000 < (12808334948518696566471530702232334498564761 : Int) * 1099511627776 := by decide +kernel
  have hInt26 : (12808334948518696566471530702232334498564761 : Int) * 1099511627776 ≤ (790397343955 : Int) * 17817510795120597613969776661695822012500000 := by decide +kernel
  have hBridge27 : (rup (q11EdgeS005G032082F00LogArgument / pow2z q11EdgeS005G032082F00LogK)) = N3.frac (790397343955) 1099511627776 := root129_rup_cert (790397343955 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS005G032082F00LogUp = N3.frac (790397343955) (1099511627776) := by simp only [q11EdgeS005G032082F00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt29 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (790397343955 : Int) * 1099511627776 = (790397343955 : Int) * 1099511627776 := by decide +kernel
  have hBridge32 : (rup (q11EdgeS005G032082F00LogArgument / pow2z q11EdgeS005G032082F00LogK)) = q11EdgeS005G032082F00LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS005G032082F00LogY_exact : logCoordinate q11EdgeS005G032082F00LogDown = q11EdgeS005G032082F00LogY := by
  have hBridge1 : q11EdgeS005G032082F00LogDown = N3.frac (395198671977) (549755813888) := by simp only [q11EdgeS005G032082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((395198671977 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-154557141911 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G032082F00LogDown - (1 : Rat)) = N3.frac (-154557141911) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((395198671977 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (944954485865 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G032082F00LogDown + (1 : Rat)) = N3.frac (944954485865) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (944954485865 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (944954485865 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-154557141911 : Int) * 549755813888 * (944954485865 : Int) = (-154557141911 : Int) * 549755813888 * (944954485865 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G032082F00LogDown - (1 : Rat)) / (q11EdgeS005G032082F00LogDown + (1 : Rat))) = N3.frac (-154557141911) (944954485865) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G032082F00LogDown = ((q11EdgeS005G032082F00LogDown - (1 : Rat)) / (q11EdgeS005G032082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G032082F00LogDown = N3.frac (-154557141911) (944954485865) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G032082F00LogY = N3.frac (-154557141911) (944954485865) := by simp only [q11EdgeS005G032082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (944954485865 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (944954485865 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-154557141911 : Int) * 944954485865 = (-154557141911 : Int) * 944954485865 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G032082F00LogDown = q11EdgeS005G032082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G032082F00LogH0 : Rat := ((396972607573689783653235180513699983897620618867778372753489805177298577374635752582794119666800843602044533187763069296188 : Rat) / 393407055965297904422410926011284980689611020581510582287636356963765445980379114774671757913710531469991398952536689453125)
def q11EdgeS005G032082F00LogH1 : Rat := ((149261764261617779700867785301367667682132734250384243358851545716747308442827690017401576822151303 : Rat) / 440575520410457099112393423396235260960063762364446339236879212959325217277176158008317121458203125)
def q11EdgeS005G032082F00LogH2 : Rat := ((100605596994141177378637108298452404762612036791408750865049289187317670368 : Rat) / 493399358861695382595993133244600520118620482029610436028087083291494953125)
def q11EdgeS005G032082F00LogH3 : Rat := ((80615056422901009857903105926991265433911136274383 : Rat) / 552556635689452895819035226009309973100141463383125)
def q11EdgeS005G032082F00LogH4 : Rat := ((10037319974961524267367764 : Rat) / 88400959055282261995024275)
def q11EdgeS005G032082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G032082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G032082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G032082F00LogP1 : Rat := ((23887910115696992731921 : Rat) / 892938980356386484798225)
def q11EdgeS005G032082F00LogP2 : Rat := ((570632249695618712687360077430180698972350241 : Rat) / 797340022639903168570036401167835459018963150625)
def q11EdgeS005G032082F00LogP3 : Rat := ((13631211889846902448625243133551929009192867165820011426716632742961 : Rat) / 711975986813413250499268590540549091080260435829163688352218013407640625)
def q11EdgeS005G032082F00LogP4 : Rat := ((325621164392682942418431623154416313418837425212680020438771582817796929693161427172758081 : Rat) / 635751111703401297420481130441897923463295472387368454887271591571897860428825624831626437890625)
def q11EdgeS005G032082F00LogP5 : Rat := ((7778409106781004277126568466045249051965391747204499955000481803263445001450692287693406162964289253104619403601 : Rat) / 567686949444874320955859922094206321341430044129163899404958668057381595931282993902845249514733811645009233697744140625)
def q11EdgeS005G032082F00LogP6 : Rat := ((185809937585903561774764495572664771603179170611516091136802105936350795236828018957778856924854136082205971102591044633055806695047521 : Rat) / 506909805798933598761004610145661298164828169293144858399406960940981669218468456697314932417808728620564005850626774976074911077327129150390625)
theorem q11EdgeS005G032082F00LogH6_exact : hsum (q11EdgeS005G032082F00LogY ^ 2) 6 0 = q11EdgeS005G032082F00LogH6 := by
  have hBridge1 : q11EdgeS005G032082F00LogY = N3.frac (-154557141911) (944954485865) := by simp only [q11EdgeS005G032082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (944954485865 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (944954485865 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (892938980356386484798225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-154557141911 : Int) * (-154557141911 : Int) * (892938980356386484798225 : Int) = (23887910115696992731921 : Int) * 944954485865 * 944954485865 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082F00LogY * q11EdgeS005G032082F00LogY) = N3.frac (23887910115696992731921) (892938980356386484798225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082F00LogY ^ 2) = (q11EdgeS005G032082F00LogY * q11EdgeS005G032082F00LogY) := pow_two q11EdgeS005G032082F00LogY
  have hBridge8 : (q11EdgeS005G032082F00LogY ^ 2) = N3.frac (23887910115696992731921) (892938980356386484798225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082F00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G032082F00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G032082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G032082F00LogH5_exact : hsum (q11EdgeS005G032082F00LogY ^ 2) 5 1 = q11EdgeS005G032082F00LogH5 := by
  have hBridge1 : q11EdgeS005G032082F00LogY = N3.frac (-154557141911) (944954485865) := by simp only [q11EdgeS005G032082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (944954485865 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (944954485865 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (892938980356386484798225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-154557141911 : Int) * (-154557141911 : Int) * (892938980356386484798225 : Int) = (23887910115696992731921 : Int) * 944954485865 * 944954485865 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082F00LogY * q11EdgeS005G032082F00LogY) = N3.frac (23887910115696992731921) (892938980356386484798225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082F00LogY ^ 2) = (q11EdgeS005G032082F00LogY * q11EdgeS005G032082F00LogY) := pow_two q11EdgeS005G032082F00LogY
  have hBridge8 : (q11EdgeS005G032082F00LogY ^ 2) = N3.frac (23887910115696992731921) (892938980356386484798225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082F00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G032082F00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G032082F00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G032082F00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (892938980356386484798225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (23887910115696992731921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 892938980356386484798225 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G032082F00LogY ^ 2) * q11EdgeS005G032082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G032082F00LogY ^ 2) * q11EdgeS005G032082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G032082F00LogY ^ 2) * q11EdgeS005G032082F00LogH6)) = q11EdgeS005G032082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G032082F00LogY ^ 2) 5 0 q11EdgeS005G032082F00LogH6 q11EdgeS005G032082F00LogH5 q11EdgeS005G032082F00LogH6_exact hBridge32
theorem q11EdgeS005G032082F00LogH4_exact : hsum (q11EdgeS005G032082F00LogY ^ 2) 4 2 = q11EdgeS005G032082F00LogH4 := by
  have hBridge1 : q11EdgeS005G032082F00LogY = N3.frac (-154557141911) (944954485865) := by simp only [q11EdgeS005G032082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (944954485865 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (944954485865 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (892938980356386484798225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-154557141911 : Int) * (-154557141911 : Int) * (892938980356386484798225 : Int) = (23887910115696992731921 : Int) * 944954485865 * 944954485865 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082F00LogY * q11EdgeS005G032082F00LogY) = N3.frac (23887910115696992731921) (892938980356386484798225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082F00LogY ^ 2) = (q11EdgeS005G032082F00LogY * q11EdgeS005G032082F00LogY) := pow_two q11EdgeS005G032082F00LogY
  have hBridge8 : (q11EdgeS005G032082F00LogY ^ 2) = N3.frac (23887910115696992731921) (892938980356386484798225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082F00LogH4 = N3.frac (10037319974961524267367764) (88400959055282261995024275) := by simp only [q11EdgeS005G032082F00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G032082F00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G032082F00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (892938980356386484798225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9822328783920251332780475 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (23887910115696992731921 : Int) * (1 : Int) * (9822328783920251332780475 : Int) = (23887910115696992731921 : Int) * 892938980356386484798225 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G032082F00LogY ^ 2) * q11EdgeS005G032082F00LogH5) = N3.frac (23887910115696992731921) (9822328783920251332780475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9822328783920251332780475 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (88400959055282261995024275 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 9822328783920251332780475 + (23887910115696992731921 : Int) * 9) * (88400959055282261995024275 : Int) = (10037319974961524267367764 : Int) * 9 * 9822328783920251332780475 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G032082F00LogY ^ 2) * q11EdgeS005G032082F00LogH5)) = N3.frac (10037319974961524267367764) (88400959055282261995024275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (88400959055282261995024275 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (88400959055282261995024275 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (10037319974961524267367764 : Int) * 88400959055282261995024275 = (10037319974961524267367764 : Int) * 88400959055282261995024275 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G032082F00LogY ^ 2) * q11EdgeS005G032082F00LogH5)) = q11EdgeS005G032082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G032082F00LogY ^ 2) 4 1 q11EdgeS005G032082F00LogH5 q11EdgeS005G032082F00LogH4 q11EdgeS005G032082F00LogH5_exact hBridge32
theorem q11EdgeS005G032082F00LogH3_exact : hsum (q11EdgeS005G032082F00LogY ^ 2) 3 3 = q11EdgeS005G032082F00LogH3 := by
  have hBridge1 : q11EdgeS005G032082F00LogY = N3.frac (-154557141911) (944954485865) := by simp only [q11EdgeS005G032082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (944954485865 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (944954485865 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (892938980356386484798225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-154557141911 : Int) * (-154557141911 : Int) * (892938980356386484798225 : Int) = (23887910115696992731921 : Int) * 944954485865 * 944954485865 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082F00LogY * q11EdgeS005G032082F00LogY) = N3.frac (23887910115696992731921) (892938980356386484798225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082F00LogY ^ 2) = (q11EdgeS005G032082F00LogY * q11EdgeS005G032082F00LogY) := pow_two q11EdgeS005G032082F00LogY
  have hBridge8 : (q11EdgeS005G032082F00LogY ^ 2) = N3.frac (23887910115696992731921) (892938980356386484798225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082F00LogH3 = N3.frac (80615056422901009857903105926991265433911136274383) (552556635689452895819035226009309973100141463383125) := by simp only [q11EdgeS005G032082F00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G032082F00LogH4 = N3.frac (10037319974961524267367764) (88400959055282261995024275) := by simp only [q11EdgeS005G032082F00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (892938980356386484798225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (88400959055282261995024275 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (78936662241350413688433603715615710442877351911875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (23887910115696992731921 : Int) * (10037319974961524267367764 : Int) * (78936662241350413688433603715615710442877351911875 : Int) = (239770597364370881352786030196507855861969194644 : Int) * 892938980356386484798225 * 88400959055282261995024275 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G032082F00LogY ^ 2) * q11EdgeS005G032082F00LogH4) = N3.frac (239770597364370881352786030196507855861969194644) (78936662241350413688433603715615710442877351911875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (78936662241350413688433603715615710442877351911875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (552556635689452895819035226009309973100141463383125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 78936662241350413688433603715615710442877351911875 + (239770597364370881352786030196507855861969194644 : Int) * 7) * (552556635689452895819035226009309973100141463383125 : Int) = (80615056422901009857903105926991265433911136274383 : Int) * 7 * 78936662241350413688433603715615710442877351911875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G032082F00LogY ^ 2) * q11EdgeS005G032082F00LogH4)) = N3.frac (80615056422901009857903105926991265433911136274383) (552556635689452895819035226009309973100141463383125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (552556635689452895819035226009309973100141463383125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (552556635689452895819035226009309973100141463383125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (80615056422901009857903105926991265433911136274383 : Int) * 552556635689452895819035226009309973100141463383125 = (80615056422901009857903105926991265433911136274383 : Int) * 552556635689452895819035226009309973100141463383125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G032082F00LogY ^ 2) * q11EdgeS005G032082F00LogH4)) = q11EdgeS005G032082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G032082F00LogY ^ 2) 3 2 q11EdgeS005G032082F00LogH4 q11EdgeS005G032082F00LogH3 q11EdgeS005G032082F00LogH4_exact hBridge32
theorem q11EdgeS005G032082F00LogH2_exact : hsum (q11EdgeS005G032082F00LogY ^ 2) 2 4 = q11EdgeS005G032082F00LogH2 := by
  have hBridge1 : q11EdgeS005G032082F00LogY = N3.frac (-154557141911) (944954485865) := by simp only [q11EdgeS005G032082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (944954485865 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (944954485865 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (892938980356386484798225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-154557141911 : Int) * (-154557141911 : Int) * (892938980356386484798225 : Int) = (23887910115696992731921 : Int) * 944954485865 * 944954485865 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082F00LogY * q11EdgeS005G032082F00LogY) = N3.frac (23887910115696992731921) (892938980356386484798225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082F00LogY ^ 2) = (q11EdgeS005G032082F00LogY * q11EdgeS005G032082F00LogY) := pow_two q11EdgeS005G032082F00LogY
  have hBridge8 : (q11EdgeS005G032082F00LogY ^ 2) = N3.frac (23887910115696992731921) (892938980356386484798225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082F00LogH2 = N3.frac (100605596994141177378637108298452404762612036791408750865049289187317670368) (493399358861695382595993133244600520118620482029610436028087083291494953125) := by simp only [q11EdgeS005G032082F00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G032082F00LogH3 = N3.frac (80615056422901009857903105926991265433911136274383) (552556635689452895819035226009309973100141463383125) := by simp only [q11EdgeS005G032082F00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (892938980356386484798225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (552556635689452895819035226009309973100141463383125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (493399358861695382595993133244600520118620482029610436028087083291494953125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (23887910115696992731921 : Int) * (80615056422901009857903105926991265433911136274383 : Int) * (493399358861695382595993133244600520118620482029610436028087083291494953125 : Int) = (1925725221802100859438481649532300738887940385486663659431872529018679743 : Int) * 892938980356386484798225 * 552556635689452895819035226009309973100141463383125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G032082F00LogY ^ 2) * q11EdgeS005G032082F00LogH3) = N3.frac (1925725221802100859438481649532300738887940385486663659431872529018679743) (493399358861695382595993133244600520118620482029610436028087083291494953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (493399358861695382595993133244600520118620482029610436028087083291494953125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (493399358861695382595993133244600520118620482029610436028087083291494953125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 493399358861695382595993133244600520118620482029610436028087083291494953125 + (1925725221802100859438481649532300738887940385486663659431872529018679743 : Int) * 5) * (493399358861695382595993133244600520118620482029610436028087083291494953125 : Int) = (100605596994141177378637108298452404762612036791408750865049289187317670368 : Int) * 5 * 493399358861695382595993133244600520118620482029610436028087083291494953125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G032082F00LogY ^ 2) * q11EdgeS005G032082F00LogH3)) = N3.frac (100605596994141177378637108298452404762612036791408750865049289187317670368) (493399358861695382595993133244600520118620482029610436028087083291494953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (493399358861695382595993133244600520118620482029610436028087083291494953125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (493399358861695382595993133244600520118620482029610436028087083291494953125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (100605596994141177378637108298452404762612036791408750865049289187317670368 : Int) * 493399358861695382595993133244600520118620482029610436028087083291494953125 = (100605596994141177378637108298452404762612036791408750865049289187317670368 : Int) * 493399358861695382595993133244600520118620482029610436028087083291494953125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G032082F00LogY ^ 2) * q11EdgeS005G032082F00LogH3)) = q11EdgeS005G032082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G032082F00LogY ^ 2) 2 3 q11EdgeS005G032082F00LogH3 q11EdgeS005G032082F00LogH2 q11EdgeS005G032082F00LogH3_exact hBridge32
theorem q11EdgeS005G032082F00LogH1_exact : hsum (q11EdgeS005G032082F00LogY ^ 2) 1 5 = q11EdgeS005G032082F00LogH1 := by
  have hBridge1 : q11EdgeS005G032082F00LogY = N3.frac (-154557141911) (944954485865) := by simp only [q11EdgeS005G032082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (944954485865 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (944954485865 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (892938980356386484798225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-154557141911 : Int) * (-154557141911 : Int) * (892938980356386484798225 : Int) = (23887910115696992731921 : Int) * 944954485865 * 944954485865 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082F00LogY * q11EdgeS005G032082F00LogY) = N3.frac (23887910115696992731921) (892938980356386484798225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082F00LogY ^ 2) = (q11EdgeS005G032082F00LogY * q11EdgeS005G032082F00LogY) := pow_two q11EdgeS005G032082F00LogY
  have hBridge8 : (q11EdgeS005G032082F00LogY ^ 2) = N3.frac (23887910115696992731921) (892938980356386484798225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082F00LogH1 = N3.frac (149261764261617779700867785301367667682132734250384243358851545716747308442827690017401576822151303) (440575520410457099112393423396235260960063762364446339236879212959325217277176158008317121458203125) := by simp only [q11EdgeS005G032082F00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G032082F00LogH2 = N3.frac (100605596994141177378637108298452404762612036791408750865049289187317670368) (493399358861695382595993133244600520118620482029610436028087083291494953125) := by simp only [q11EdgeS005G032082F00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (892938980356386484798225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (493399358861695382595993133244600520118620482029610436028087083291494953125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (440575520410457099112393423396235260960063762364446339236879212959325217277176158008317121458203125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (23887910115696992731921 : Int) * (100605596994141177378637108298452404762612036791408750865049289187317670368 : Int) * (440575520410457099112393423396235260960063762364446339236879212959325217277176158008317121458203125 : Int) = (2403257458132079996736644169289247362111480128902130279891808063638902683768970681295869669416928 : Int) * 892938980356386484798225 * 493399358861695382595993133244600520118620482029610436028087083291494953125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G032082F00LogY ^ 2) * q11EdgeS005G032082F00LogH2) = N3.frac (2403257458132079996736644169289247362111480128902130279891808063638902683768970681295869669416928) (440575520410457099112393423396235260960063762364446339236879212959325217277176158008317121458203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (440575520410457099112393423396235260960063762364446339236879212959325217277176158008317121458203125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (440575520410457099112393423396235260960063762364446339236879212959325217277176158008317121458203125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 440575520410457099112393423396235260960063762364446339236879212959325217277176158008317121458203125 + (2403257458132079996736644169289247362111480128902130279891808063638902683768970681295869669416928 : Int) * 3) * (440575520410457099112393423396235260960063762364446339236879212959325217277176158008317121458203125 : Int) = (149261764261617779700867785301367667682132734250384243358851545716747308442827690017401576822151303 : Int) * 3 * 440575520410457099112393423396235260960063762364446339236879212959325217277176158008317121458203125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G032082F00LogY ^ 2) * q11EdgeS005G032082F00LogH2)) = N3.frac (149261764261617779700867785301367667682132734250384243358851545716747308442827690017401576822151303) (440575520410457099112393423396235260960063762364446339236879212959325217277176158008317121458203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (440575520410457099112393423396235260960063762364446339236879212959325217277176158008317121458203125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (440575520410457099112393423396235260960063762364446339236879212959325217277176158008317121458203125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (149261764261617779700867785301367667682132734250384243358851545716747308442827690017401576822151303 : Int) * 440575520410457099112393423396235260960063762364446339236879212959325217277176158008317121458203125 = (149261764261617779700867785301367667682132734250384243358851545716747308442827690017401576822151303 : Int) * 440575520410457099112393423396235260960063762364446339236879212959325217277176158008317121458203125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G032082F00LogY ^ 2) * q11EdgeS005G032082F00LogH2)) = q11EdgeS005G032082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G032082F00LogY ^ 2) 1 4 q11EdgeS005G032082F00LogH2 q11EdgeS005G032082F00LogH1 q11EdgeS005G032082F00LogH2_exact hBridge32
theorem q11EdgeS005G032082F00LogH0_exact : hsum (q11EdgeS005G032082F00LogY ^ 2) 0 6 = q11EdgeS005G032082F00LogH0 := by
  have hBridge1 : q11EdgeS005G032082F00LogY = N3.frac (-154557141911) (944954485865) := by simp only [q11EdgeS005G032082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (944954485865 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (944954485865 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (892938980356386484798225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-154557141911 : Int) * (-154557141911 : Int) * (892938980356386484798225 : Int) = (23887910115696992731921 : Int) * 944954485865 * 944954485865 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082F00LogY * q11EdgeS005G032082F00LogY) = N3.frac (23887910115696992731921) (892938980356386484798225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082F00LogY ^ 2) = (q11EdgeS005G032082F00LogY * q11EdgeS005G032082F00LogY) := pow_two q11EdgeS005G032082F00LogY
  have hBridge8 : (q11EdgeS005G032082F00LogY ^ 2) = N3.frac (23887910115696992731921) (892938980356386484798225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082F00LogH0 = N3.frac (396972607573689783653235180513699983897620618867778372753489805177298577374635752582794119666800843602044533187763069296188) (393407055965297904422410926011284980689611020581510582287636356963765445980379114774671757913710531469991398952536689453125) := by simp only [q11EdgeS005G032082F00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G032082F00LogH1 = N3.frac (149261764261617779700867785301367667682132734250384243358851545716747308442827690017401576822151303) (440575520410457099112393423396235260960063762364446339236879212959325217277176158008317121458203125) := by simp only [q11EdgeS005G032082F00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (892938980356386484798225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (440575520410457099112393423396235260960063762364446339236879212959325217277176158008317121458203125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (393407055965297904422410926011284980689611020581510582287636356963765445980379114774671757913710531469991398952536689453125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (23887910115696992731921 : Int) * (149261764261617779700867785301367667682132734250384243358851545716747308442827690017401576822151303 : Int) * (393407055965297904422410926011284980689611020581510582287636356963765445980379114774671757913710531469991398952536689453125 : Int) = (3565551608391879230824254502415003208009598286267790465853448213533131394256637808122361753090312132053134235226379843063 : Int) * 892938980356386484798225 * 440575520410457099112393423396235260960063762364446339236879212959325217277176158008317121458203125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G032082F00LogY ^ 2) * q11EdgeS005G032082F00LogH1) = N3.frac (3565551608391879230824254502415003208009598286267790465853448213533131394256637808122361753090312132053134235226379843063) (393407055965297904422410926011284980689611020581510582287636356963765445980379114774671757913710531469991398952536689453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (393407055965297904422410926011284980689611020581510582287636356963765445980379114774671757913710531469991398952536689453125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (393407055965297904422410926011284980689611020581510582287636356963765445980379114774671757913710531469991398952536689453125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 393407055965297904422410926011284980689611020581510582287636356963765445980379114774671757913710531469991398952536689453125 + (3565551608391879230824254502415003208009598286267790465853448213533131394256637808122361753090312132053134235226379843063 : Int) * 1) * (393407055965297904422410926011284980689611020581510582287636356963765445980379114774671757913710531469991398952536689453125 : Int) = (396972607573689783653235180513699983897620618867778372753489805177298577374635752582794119666800843602044533187763069296188 : Int) * 1 * 393407055965297904422410926011284980689611020581510582287636356963765445980379114774671757913710531469991398952536689453125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G032082F00LogY ^ 2) * q11EdgeS005G032082F00LogH1)) = N3.frac (396972607573689783653235180513699983897620618867778372753489805177298577374635752582794119666800843602044533187763069296188) (393407055965297904422410926011284980689611020581510582287636356963765445980379114774671757913710531469991398952536689453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (393407055965297904422410926011284980689611020581510582287636356963765445980379114774671757913710531469991398952536689453125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (393407055965297904422410926011284980689611020581510582287636356963765445980379114774671757913710531469991398952536689453125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (396972607573689783653235180513699983897620618867778372753489805177298577374635752582794119666800843602044533187763069296188 : Int) * 393407055965297904422410926011284980689611020581510582287636356963765445980379114774671757913710531469991398952536689453125 = (396972607573689783653235180513699983897620618867778372753489805177298577374635752582794119666800843602044533187763069296188 : Int) * 393407055965297904422410926011284980689611020581510582287636356963765445980379114774671757913710531469991398952536689453125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G032082F00LogY ^ 2) * q11EdgeS005G032082F00LogH1)) = q11EdgeS005G032082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G032082F00LogY ^ 2) 0 5 q11EdgeS005G032082F00LogH1 q11EdgeS005G032082F00LogH0 q11EdgeS005G032082F00LogH1_exact hBridge32
theorem q11EdgeS005G032082F00LogP0_exact : (q11EdgeS005G032082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G032082F00LogP0 := by
  have hBridge1 : q11EdgeS005G032082F00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G032082F00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G032082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G032082F00LogP1_exact : (q11EdgeS005G032082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G032082F00LogP1 := by
  have hBridge1 : q11EdgeS005G032082F00LogP1 = N3.frac (23887910115696992731921) (892938980356386484798225) := by simp only [q11EdgeS005G032082F00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082F00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G032082F00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082F00LogY = N3.frac (-154557141911) (944954485865) := by simp only [q11EdgeS005G032082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (944954485865 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (944954485865 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (892938980356386484798225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-154557141911 : Int) * (-154557141911 : Int) * (892938980356386484798225 : Int) = (23887910115696992731921 : Int) * 944954485865 * 944954485865 := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082F00LogY * q11EdgeS005G032082F00LogY) = N3.frac (23887910115696992731921) (892938980356386484798225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082F00LogY ^ 2) = (q11EdgeS005G032082F00LogY * q11EdgeS005G032082F00LogY) := pow_two q11EdgeS005G032082F00LogY
  have hBridge10 : (q11EdgeS005G032082F00LogY ^ 2) = N3.frac (23887910115696992731921) (892938980356386484798225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (892938980356386484798225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (892938980356386484798225 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (23887910115696992731921 : Int) * (892938980356386484798225 : Int) = (23887910115696992731921 : Int) * 1 * 892938980356386484798225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082F00LogP0 * (q11EdgeS005G032082F00LogY ^ 2)) = N3.frac (23887910115696992731921) (892938980356386484798225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (892938980356386484798225 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (892938980356386484798225 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (23887910115696992731921 : Int) * 892938980356386484798225 = (23887910115696992731921 : Int) * 892938980356386484798225 := by decide +kernel
  have hBridge19 : (q11EdgeS005G032082F00LogP0 * (q11EdgeS005G032082F00LogY ^ 2)) = q11EdgeS005G032082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082F00LogY ^ 2) 0 q11EdgeS005G032082F00LogP0 q11EdgeS005G032082F00LogP1 q11EdgeS005G032082F00LogP0_exact hBridge19
theorem q11EdgeS005G032082F00LogP2_exact : (q11EdgeS005G032082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G032082F00LogP2 := by
  have hBridge1 : q11EdgeS005G032082F00LogP2 = N3.frac (570632249695618712687360077430180698972350241) (797340022639903168570036401167835459018963150625) := by simp only [q11EdgeS005G032082F00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082F00LogP1 = N3.frac (23887910115696992731921) (892938980356386484798225) := by simp only [q11EdgeS005G032082F00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082F00LogY = N3.frac (-154557141911) (944954485865) := by simp only [q11EdgeS005G032082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (944954485865 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (944954485865 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (892938980356386484798225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-154557141911 : Int) * (-154557141911 : Int) * (892938980356386484798225 : Int) = (23887910115696992731921 : Int) * 944954485865 * 944954485865 := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082F00LogY * q11EdgeS005G032082F00LogY) = N3.frac (23887910115696992731921) (892938980356386484798225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082F00LogY ^ 2) = (q11EdgeS005G032082F00LogY * q11EdgeS005G032082F00LogY) := pow_two q11EdgeS005G032082F00LogY
  have hBridge10 : (q11EdgeS005G032082F00LogY ^ 2) = N3.frac (23887910115696992731921) (892938980356386484798225) := hBridge9.trans hBridge8
  have hInt11 : (892938980356386484798225 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (892938980356386484798225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (797340022639903168570036401167835459018963150625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (23887910115696992731921 : Int) * (23887910115696992731921 : Int) * (797340022639903168570036401167835459018963150625 : Int) = (570632249695618712687360077430180698972350241 : Int) * 892938980356386484798225 * 892938980356386484798225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082F00LogP1 * (q11EdgeS005G032082F00LogY ^ 2)) = N3.frac (570632249695618712687360077430180698972350241) (797340022639903168570036401167835459018963150625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (797340022639903168570036401167835459018963150625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (797340022639903168570036401167835459018963150625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (570632249695618712687360077430180698972350241 : Int) * 797340022639903168570036401167835459018963150625 = (570632249695618712687360077430180698972350241 : Int) * 797340022639903168570036401167835459018963150625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G032082F00LogP1 * (q11EdgeS005G032082F00LogY ^ 2)) = q11EdgeS005G032082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082F00LogY ^ 2) 1 q11EdgeS005G032082F00LogP1 q11EdgeS005G032082F00LogP2 q11EdgeS005G032082F00LogP1_exact hBridge19
theorem q11EdgeS005G032082F00LogP3_exact : (q11EdgeS005G032082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G032082F00LogP3 := by
  have hBridge1 : q11EdgeS005G032082F00LogP3 = N3.frac (13631211889846902448625243133551929009192867165820011426716632742961) (711975986813413250499268590540549091080260435829163688352218013407640625) := by simp only [q11EdgeS005G032082F00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082F00LogP2 = N3.frac (570632249695618712687360077430180698972350241) (797340022639903168570036401167835459018963150625) := by simp only [q11EdgeS005G032082F00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082F00LogY = N3.frac (-154557141911) (944954485865) := by simp only [q11EdgeS005G032082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (944954485865 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (944954485865 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (892938980356386484798225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-154557141911 : Int) * (-154557141911 : Int) * (892938980356386484798225 : Int) = (23887910115696992731921 : Int) * 944954485865 * 944954485865 := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082F00LogY * q11EdgeS005G032082F00LogY) = N3.frac (23887910115696992731921) (892938980356386484798225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082F00LogY ^ 2) = (q11EdgeS005G032082F00LogY * q11EdgeS005G032082F00LogY) := pow_two q11EdgeS005G032082F00LogY
  have hBridge10 : (q11EdgeS005G032082F00LogY ^ 2) = N3.frac (23887910115696992731921) (892938980356386484798225) := hBridge9.trans hBridge8
  have hInt11 : (797340022639903168570036401167835459018963150625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (892938980356386484798225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (711975986813413250499268590540549091080260435829163688352218013407640625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (570632249695618712687360077430180698972350241 : Int) * (23887910115696992731921 : Int) * (711975986813413250499268590540549091080260435829163688352218013407640625 : Int) = (13631211889846902448625243133551929009192867165820011426716632742961 : Int) * 797340022639903168570036401167835459018963150625 * 892938980356386484798225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082F00LogP2 * (q11EdgeS005G032082F00LogY ^ 2)) = N3.frac (13631211889846902448625243133551929009192867165820011426716632742961) (711975986813413250499268590540549091080260435829163688352218013407640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (711975986813413250499268590540549091080260435829163688352218013407640625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (711975986813413250499268590540549091080260435829163688352218013407640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (13631211889846902448625243133551929009192867165820011426716632742961 : Int) * 711975986813413250499268590540549091080260435829163688352218013407640625 = (13631211889846902448625243133551929009192867165820011426716632742961 : Int) * 711975986813413250499268590540549091080260435829163688352218013407640625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G032082F00LogP2 * (q11EdgeS005G032082F00LogY ^ 2)) = q11EdgeS005G032082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082F00LogY ^ 2) 2 q11EdgeS005G032082F00LogP2 q11EdgeS005G032082F00LogP3 q11EdgeS005G032082F00LogP2_exact hBridge19
theorem q11EdgeS005G032082F00LogP4_exact : (q11EdgeS005G032082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G032082F00LogP4 := by
  have hBridge1 : q11EdgeS005G032082F00LogP4 = N3.frac (325621164392682942418431623154416313418837425212680020438771582817796929693161427172758081) (635751111703401297420481130441897923463295472387368454887271591571897860428825624831626437890625) := by simp only [q11EdgeS005G032082F00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082F00LogP3 = N3.frac (13631211889846902448625243133551929009192867165820011426716632742961) (711975986813413250499268590540549091080260435829163688352218013407640625) := by simp only [q11EdgeS005G032082F00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082F00LogY = N3.frac (-154557141911) (944954485865) := by simp only [q11EdgeS005G032082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (944954485865 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (944954485865 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (892938980356386484798225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-154557141911 : Int) * (-154557141911 : Int) * (892938980356386484798225 : Int) = (23887910115696992731921 : Int) * 944954485865 * 944954485865 := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082F00LogY * q11EdgeS005G032082F00LogY) = N3.frac (23887910115696992731921) (892938980356386484798225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082F00LogY ^ 2) = (q11EdgeS005G032082F00LogY * q11EdgeS005G032082F00LogY) := pow_two q11EdgeS005G032082F00LogY
  have hBridge10 : (q11EdgeS005G032082F00LogY ^ 2) = N3.frac (23887910115696992731921) (892938980356386484798225) := hBridge9.trans hBridge8
  have hInt11 : (711975986813413250499268590540549091080260435829163688352218013407640625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (892938980356386484798225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (635751111703401297420481130441897923463295472387368454887271591571897860428825624831626437890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (13631211889846902448625243133551929009192867165820011426716632742961 : Int) * (23887910115696992731921 : Int) * (635751111703401297420481130441897923463295472387368454887271591571897860428825624831626437890625 : Int) = (325621164392682942418431623154416313418837425212680020438771582817796929693161427172758081 : Int) * 711975986813413250499268590540549091080260435829163688352218013407640625 * 892938980356386484798225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082F00LogP3 * (q11EdgeS005G032082F00LogY ^ 2)) = N3.frac (325621164392682942418431623154416313418837425212680020438771582817796929693161427172758081) (635751111703401297420481130441897923463295472387368454887271591571897860428825624831626437890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (635751111703401297420481130441897923463295472387368454887271591571897860428825624831626437890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (635751111703401297420481130441897923463295472387368454887271591571897860428825624831626437890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (325621164392682942418431623154416313418837425212680020438771582817796929693161427172758081 : Int) * 635751111703401297420481130441897923463295472387368454887271591571897860428825624831626437890625 = (325621164392682942418431623154416313418837425212680020438771582817796929693161427172758081 : Int) * 635751111703401297420481130441897923463295472387368454887271591571897860428825624831626437890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G032082F00LogP3 * (q11EdgeS005G032082F00LogY ^ 2)) = q11EdgeS005G032082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082F00LogY ^ 2) 3 q11EdgeS005G032082F00LogP3 q11EdgeS005G032082F00LogP4 q11EdgeS005G032082F00LogP3_exact hBridge19
theorem q11EdgeS005G032082F00LogP5_exact : (q11EdgeS005G032082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G032082F00LogP5 := by
  have hBridge1 : q11EdgeS005G032082F00LogP5 = N3.frac (7778409106781004277126568466045249051965391747204499955000481803263445001450692287693406162964289253104619403601) (567686949444874320955859922094206321341430044129163899404958668057381595931282993902845249514733811645009233697744140625) := by simp only [q11EdgeS005G032082F00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082F00LogP4 = N3.frac (325621164392682942418431623154416313418837425212680020438771582817796929693161427172758081) (635751111703401297420481130441897923463295472387368454887271591571897860428825624831626437890625) := by simp only [q11EdgeS005G032082F00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082F00LogY = N3.frac (-154557141911) (944954485865) := by simp only [q11EdgeS005G032082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (944954485865 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (944954485865 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (892938980356386484798225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-154557141911 : Int) * (-154557141911 : Int) * (892938980356386484798225 : Int) = (23887910115696992731921 : Int) * 944954485865 * 944954485865 := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082F00LogY * q11EdgeS005G032082F00LogY) = N3.frac (23887910115696992731921) (892938980356386484798225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082F00LogY ^ 2) = (q11EdgeS005G032082F00LogY * q11EdgeS005G032082F00LogY) := pow_two q11EdgeS005G032082F00LogY
  have hBridge10 : (q11EdgeS005G032082F00LogY ^ 2) = N3.frac (23887910115696992731921) (892938980356386484798225) := hBridge9.trans hBridge8
  have hInt11 : (635751111703401297420481130441897923463295472387368454887271591571897860428825624831626437890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (892938980356386484798225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (567686949444874320955859922094206321341430044129163899404958668057381595931282993902845249514733811645009233697744140625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (325621164392682942418431623154416313418837425212680020438771582817796929693161427172758081 : Int) * (23887910115696992731921 : Int) * (567686949444874320955859922094206321341430044129163899404958668057381595931282993902845249514733811645009233697744140625 : Int) = (7778409106781004277126568466045249051965391747204499955000481803263445001450692287693406162964289253104619403601 : Int) * 635751111703401297420481130441897923463295472387368454887271591571897860428825624831626437890625 * 892938980356386484798225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082F00LogP4 * (q11EdgeS005G032082F00LogY ^ 2)) = N3.frac (7778409106781004277126568466045249051965391747204499955000481803263445001450692287693406162964289253104619403601) (567686949444874320955859922094206321341430044129163899404958668057381595931282993902845249514733811645009233697744140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (567686949444874320955859922094206321341430044129163899404958668057381595931282993902845249514733811645009233697744140625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (567686949444874320955859922094206321341430044129163899404958668057381595931282993902845249514733811645009233697744140625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (7778409106781004277126568466045249051965391747204499955000481803263445001450692287693406162964289253104619403601 : Int) * 567686949444874320955859922094206321341430044129163899404958668057381595931282993902845249514733811645009233697744140625 = (7778409106781004277126568466045249051965391747204499955000481803263445001450692287693406162964289253104619403601 : Int) * 567686949444874320955859922094206321341430044129163899404958668057381595931282993902845249514733811645009233697744140625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G032082F00LogP4 * (q11EdgeS005G032082F00LogY ^ 2)) = q11EdgeS005G032082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082F00LogY ^ 2) 4 q11EdgeS005G032082F00LogP4 q11EdgeS005G032082F00LogP5 q11EdgeS005G032082F00LogP4_exact hBridge19
theorem q11EdgeS005G032082F00LogP6_exact : (q11EdgeS005G032082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G032082F00LogP6 := by
  have hBridge1 : q11EdgeS005G032082F00LogP6 = N3.frac (185809937585903561774764495572664771603179170611516091136802105936350795236828018957778856924854136082205971102591044633055806695047521) (506909805798933598761004610145661298164828169293144858399406960940981669218468456697314932417808728620564005850626774976074911077327129150390625) := by simp only [q11EdgeS005G032082F00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082F00LogP5 = N3.frac (7778409106781004277126568466045249051965391747204499955000481803263445001450692287693406162964289253104619403601) (567686949444874320955859922094206321341430044129163899404958668057381595931282993902845249514733811645009233697744140625) := by simp only [q11EdgeS005G032082F00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082F00LogY = N3.frac (-154557141911) (944954485865) := by simp only [q11EdgeS005G032082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (944954485865 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (944954485865 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (892938980356386484798225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-154557141911 : Int) * (-154557141911 : Int) * (892938980356386484798225 : Int) = (23887910115696992731921 : Int) * 944954485865 * 944954485865 := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082F00LogY * q11EdgeS005G032082F00LogY) = N3.frac (23887910115696992731921) (892938980356386484798225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082F00LogY ^ 2) = (q11EdgeS005G032082F00LogY * q11EdgeS005G032082F00LogY) := pow_two q11EdgeS005G032082F00LogY
  have hBridge10 : (q11EdgeS005G032082F00LogY ^ 2) = N3.frac (23887910115696992731921) (892938980356386484798225) := hBridge9.trans hBridge8
  have hInt11 : (567686949444874320955859922094206321341430044129163899404958668057381595931282993902845249514733811645009233697744140625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (892938980356386484798225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (506909805798933598761004610145661298164828169293144858399406960940981669218468456697314932417808728620564005850626774976074911077327129150390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7778409106781004277126568466045249051965391747204499955000481803263445001450692287693406162964289253104619403601 : Int) * (23887910115696992731921 : Int) * (506909805798933598761004610145661298164828169293144858399406960940981669218468456697314932417808728620564005850626774976074911077327129150390625 : Int) = (185809937585903561774764495572664771603179170611516091136802105936350795236828018957778856924854136082205971102591044633055806695047521 : Int) * 567686949444874320955859922094206321341430044129163899404958668057381595931282993902845249514733811645009233697744140625 * 892938980356386484798225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082F00LogP5 * (q11EdgeS005G032082F00LogY ^ 2)) = N3.frac (185809937585903561774764495572664771603179170611516091136802105936350795236828018957778856924854136082205971102591044633055806695047521) (506909805798933598761004610145661298164828169293144858399406960940981669218468456697314932417808728620564005850626774976074911077327129150390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (506909805798933598761004610145661298164828169293144858399406960940981669218468456697314932417808728620564005850626774976074911077327129150390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (506909805798933598761004610145661298164828169293144858399406960940981669218468456697314932417808728620564005850626774976074911077327129150390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (185809937585903561774764495572664771603179170611516091136802105936350795236828018957778856924854136082205971102591044633055806695047521 : Int) * 506909805798933598761004610145661298164828169293144858399406960940981669218468456697314932417808728620564005850626774976074911077327129150390625 = (185809937585903561774764495572664771603179170611516091136802105936350795236828018957778856924854136082205971102591044633055806695047521 : Int) * 506909805798933598761004610145661298164828169293144858399406960940981669218468456697314932417808728620564005850626774976074911077327129150390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G032082F00LogP5 * (q11EdgeS005G032082F00LogY ^ 2)) = q11EdgeS005G032082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082F00LogY ^ 2) 5 q11EdgeS005G032082F00LogP5 q11EdgeS005G032082F00LogP6 q11EdgeS005G032082F00LogP5_exact hBridge19
def q11EdgeS005G032082F00LogPositive : QI := ⟨((-1125056339619 : Rat) / 1099511627776), ((-562528169673 : Rat) / 549755813888)⟩
theorem q11EdgeS005G032082F00LogPositive_exact : logPos q11EdgeS005G032082F00LogArgument q11EdgeS005G032082F00LogK = q11EdgeS005G032082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G032082F00LogArgument q11EdgeS005G032082F00LogK q11EdgeS005G032082F00LogDown q11EdgeS005G032082F00LogUp q11EdgeS005G032082F00LogY q11EdgeS005G032082F00LogH0 q11EdgeS005G032082F00LogP6 q11EdgeS005G032082F00LogPositive
    q11EdgeS005G032082F00LogDown_exact q11EdgeS005G032082F00LogUp_exact q11EdgeS005G032082F00LogY_exact q11EdgeS005G032082F00LogH0_exact q11EdgeS005G032082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082F00LogDown = N3.frac (395198671977) (549755813888) := by simp only [q11EdgeS005G032082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G032082F00LogUp = N3.frac (790397343955) (1099511627776) := by simp only [q11EdgeS005G032082F00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G032082F00LogY = N3.frac (-154557141911) (944954485865) := by simp only [q11EdgeS005G032082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G032082F00LogH0 = N3.frac (396972607573689783653235180513699983897620618867778372753489805177298577374635752582794119666800843602044533187763069296188) (393407055965297904422410926011284980689611020581510582287636356963765445980379114774671757913710531469991398952536689453125) := by simp only [q11EdgeS005G032082F00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G032082F00LogP6 = N3.frac (185809937585903561774764495572664771603179170611516091136802105936350795236828018957778856924854136082205971102591044633055806695047521) (506909805798933598761004610145661298164828169293144858399406960940981669218468456697314932417808728620564005850626774976074911077327129150390625) := by simp only [q11EdgeS005G032082F00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (395198671977 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G032082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (944954485865 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-154557141911 : Int) * 1 < (0 : Int) * 944954485865 := by decide +kernel
  have hBridge16 : q11EdgeS005G032082F00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G032082F00LogY) = N3.frac (154557141911) (944954485865) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-154557141911) (944954485865))
  have hInt18 : (944954485865 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (393407055965297904422410926011284980689611020581510582287636356963765445980379114774671757913710531469991398952536689453125 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (371751762305351362555041226372752354115547835100439265610670189240776589440841577279683776323486080299661625073166406919726902392578125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-154557141911 : Int) * (396972607573689783653235180513699983897620618867778372753489805177298577374635752582794119666800843602044533187763069296188 : Int) * (371751762305351362555041226372752354115547835100439265610670189240776589440841577279683776323486080299661625073166406919726902392578125 : Int) = (-61354951643546485281983957808913630290942964885586866102957779639279478738909991823873195530238054019975713325642845909855855607335268 : Int) * 944954485865 * 393407055965297904422410926011284980689611020581510582287636356963765445980379114774671757913710531469991398952536689453125 := by decide +kernel
  have hBridge22 : (q11EdgeS005G032082F00LogY * q11EdgeS005G032082F00LogH0) = N3.frac (-61354951643546485281983957808913630290942964885586866102957779639279478738909991823873195530238054019975713325642845909855855607335268) (371751762305351362555041226372752354115547835100439265610670189240776589440841577279683776323486080299661625073166406919726902392578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (371751762305351362555041226372752354115547835100439265610670189240776589440841577279683776323486080299661625073166406919726902392578125 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (371751762305351362555041226372752354115547835100439265610670189240776589440841577279683776323486080299661625073166406919726902392578125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-61354951643546485281983957808913630290942964885586866102957779639279478738909991823873195530238054019975713325642845909855855607335268 : Int) * (371751762305351362555041226372752354115547835100439265610670189240776589440841577279683776323486080299661625073166406919726902392578125 : Int) = (-122709903287092970563967915617827260581885929771173732205915559278558957477819983647746391060476108039951426651285691819711711214670536 : Int) * 1 * 371751762305351362555041226372752354115547835100439265610670189240776589440841577279683776323486080299661625073166406919726902392578125 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G032082F00LogY * q11EdgeS005G032082F00LogH0)) = N3.frac (-122709903287092970563967915617827260581885929771173732205915559278558957477819983647746391060476108039951426651285691819711711214670536) (371751762305351362555041226372752354115547835100439265610670189240776589440841577279683776323486080299661625073166406919726902392578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (944954485865 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (506909805798933598761004610145661298164828169293144858399406960940981669218468456697314932417808728620564005850626774976074911077327129150390625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (479006694918658294382479312391088134767773670740472880137779831596887469844727356861131247888857668523554370814903876135519915272801250584723827310791015625 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (154557141911 : Int) * (185809937585903561774764495572664771603179170611516091136802105936350795236828018957778856924854136082205971102591044633055806695047521 : Int) * (479006694918658294382479312391088134767773670740472880137779831596887469844727356861131247888857668523554370814903876135519915272801250584723827310791015625 : Int) = (28718252891938549550382631160828680317102966050963373148690732401928225392896130979558425107090045773432813837634729225148941236949043604085752631 : Int) * 944954485865 * 506909805798933598761004610145661298164828169293144858399406960940981669218468456697314932417808728620564005850626774976074911077327129150390625 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G032082F00LogY) * q11EdgeS005G032082F00LogP6) = N3.frac (28718252891938549550382631160828680317102966050963373148690732401928225392896130979558425107090045773432813837634729225148941236949043604085752631) (479006694918658294382479312391088134767773670740472880137779831596887469844727356861131247888857668523554370814903876135519915272801250584723827310791015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (944954485865 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (944954485865 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (892938980356386484798225 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-154557141911 : Int) * (-154557141911 : Int) * (892938980356386484798225 : Int) = (23887910115696992731921 : Int) * 944954485865 * 944954485865 := by decide +kernel
  have hBridge37 : (q11EdgeS005G032082F00LogY * q11EdgeS005G032082F00LogY) = N3.frac (23887910115696992731921) (892938980356386484798225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G032082F00LogY ^ 2) = (q11EdgeS005G032082F00LogY * q11EdgeS005G032082F00LogY) := pow_two q11EdgeS005G032082F00LogY
  have hBridge39 : (q11EdgeS005G032082F00LogY ^ 2) = N3.frac (23887910115696992731921) (892938980356386484798225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (892938980356386484798225 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (892938980356386484798225 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 892938980356386484798225 - (23887910115696992731921 : Int) * 1) * (892938980356386484798225 : Int) = (869051070240689492066304 : Int) * 1 * 892938980356386484798225 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G032082F00LogY ^ 2)) = N3.frac (869051070240689492066304) (892938980356386484798225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (479006694918658294382479312391088134767773670740472880137779831596887469844727356861131247888857668523554370814903876135519915272801250584723827310791015625 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (892938980356386484798225 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (466192304322262642421998425477817263703751760400453955365467403826817006319582011054583043794772920921241704689066781530429607985398496320133529600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (869051070240689492066304 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (28718252891938549550382631160828680317102966050963373148690732401928225392896130979558425107090045773432813837634729225148941236949043604085752631 : Int) * 892938980356386484798225 * (466192304322262642421998425477817263703751760400453955365467403826817006319582011054583043794772920921241704689066781530429607985398496320133529600000000000 : Int) = (28718252891938549550382631160828680317102966050963373148690732401928225392896130979558425107090045773432813837634729225148941236949043604085752631 : Int) * 479006694918658294382479312391088134767773670740472880137779831596887469844727356861131247888857668523554370814903876135519915272801250584723827310791015625 * (869051070240689492066304 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G032082F00LogY) * q11EdgeS005G032082F00LogP6) / ((1 : Rat) - (q11EdgeS005G032082F00LogY ^ 2))) = N3.frac (28718252891938549550382631160828680317102966050963373148690732401928225392896130979558425107090045773432813837634729225148941236949043604085752631) (466192304322262642421998425477817263703751760400453955365467403826817006319582011054583043794772920921241704689066781530429607985398496320133529600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (466192304322262642421998425477817263703751760400453955365467403826817006319582011054583043794772920921241704689066781530429607985398496320133529600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (233096152161131321210999212738908631851875880200226977682733701913408503159791005527291521897386460460620852344533390765214803992699248160066764800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (28718252891938549550382631160828680317102966050963373148690732401928225392896130979558425107090045773432813837634729225148941236949043604085752631 : Int) * (233096152161131321210999212738908631851875880200226977682733701913408503159791005527291521897386460460620852344533390765214803992699248160066764800000000000 : Int) = (28718252891938549550382631160828680317102966050963373148690732401928225392896130979558425107090045773432813837634729225148941236949043604085752631 : Int) * 1 * 466192304322262642421998425477817263703751760400453955365467403826817006319582011054583043794772920921241704689066781530429607985398496320133529600000000000 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G032082F00LogY) * q11EdgeS005G032082F00LogP6) / ((1 : Rat) - (q11EdgeS005G032082F00LogY ^ 2)))) = N3.frac (28718252891938549550382631160828680317102966050963373148690732401928225392896130979558425107090045773432813837634729225148941236949043604085752631) (233096152161131321210999212738908631851875880200226977682733701913408503159791005527291521897386460460620852344533390765214803992699248160066764800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-1 : Int)
  have hBridge61 : (q11EdgeS005G032082F00LogK : Rat) = (-1 : Rat) := by simp only [q11EdgeS005G032082F00LogK, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
  have hBridge62 : (q11EdgeS005G032082F00LogK : Rat) = N3.frac (-1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (-1 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge66 : (q11EdgeS005G032082F00LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((790397343955 : Int) * 549755813888 - (395198671977 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeS005G032082F00LogUp - q11EdgeS005G032082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (790397343954 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (395198671977 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (790397343954 : Int) = (1 : Int) * 1099511627776 * (395198671977 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G032082F00LogUp - q11EdgeS005G032082F00LogDown) / q11EdgeS005G032082F00LogDown) = N3.frac (1) (790397343954) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (371751762305351362555041226372752354115547835100439265610670189240776589440841577279683776323486080299661625073166406919726902392578125 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (233096152161131321210999212738908631851875880200226977682733701913408503159791005527291521897386460460620852344533390765214803992699248160066764800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (3589680743281422346649387876179192930518888555083495456314099009466490948660781485120289437219751491093561126105814217784307981487568421665028177920000000000 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-122709903287092970563967915617827260581885929771173732205915559278558957477819983647746391060476108039951426651285691819711711214670536 : Int) * 233096152161131321210999212738908631851875880200226977682733701913408503159791005527291521897386460460620852344533390765214803992699248160066764800000000000 - (28718252891938549550382631160828680317102966050963373148690732401928225392896130979558425107090045773432813837634729225148941236949043604085752631 : Int) * 371751762305351362555041226372752354115547835100439265610670189240776589440841577279683776323486080299661625073166406919726902392578125) * (3589680743281422346649387876179192930518888555083495456314099009466490948660781485120289437219751491093561126105814217784307981487568421665028177920000000000 : Int) = (-1184901920228701622888859387328140245637693099726869617780805098229991151789886062897802311396077062277130066182789553149184423692651949242320155476089781839 : Int) * 371751762305351362555041226372752354115547835100439265610670189240776589440841577279683776323486080299661625073166406919726902392578125 * 233096152161131321210999212738908631851875880200226977682733701913408503159791005527291521897386460460620852344533390765214803992699248160066764800000000000 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G032082F00LogY * q11EdgeS005G032082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G032082F00LogY) * q11EdgeS005G032082F00LogP6) / ((1 : Rat) - (q11EdgeS005G032082F00LogY ^ 2))))) = N3.frac (-1184901920228701622888859387328140245637693099726869617780805098229991151789886062897802311396077062277130066182789553149184423692651949242320155476089781839) (3589680743281422346649387876179192930518888555083495456314099009466490948660781485120289437219751491093561126105814217784307981487568421665028177920000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (-1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G032082F00LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (3589680743281422346649387876179192930518888555083495456314099009466490948660781485120289437219751491093561126105814217784307981487568421665028177920000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (175277380043038200519989642391562154810492605228686301577836865696606003352577220953139132676745678276052789360635459852749413158572676839112704000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-1184901920228701622888859387328140245637693099726869617780805098229991151789886062897802311396077062277130066182789553149184423692651949242320155476089781839 : Int) * 500000000000000000000 + (-346573590279972654709 : Int) * 3589680743281422346649387876179192930518888555083495456314099009466490948660781485120289437219751491093561126105814217784307981487568421665028177920000000000) * (175277380043038200519989642391562154810492605228686301577836865696606003352577220953139132676745678276052789360635459852749413158572676839112704000000000000000000000 : Int) = (-179349560866433025555000844871761140136242807397958319586788223681312398877013335510532252783012738305818257384868653113041992621987801604274846553298151624712068147 : Int) * 3589680743281422346649387876179192930518888555083495456314099009466490948660781485120289437219751491093561126105814217784307981487568421665028177920000000000 * 500000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G032082F00LogY * q11EdgeS005G032082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G032082F00LogY) * q11EdgeS005G032082F00LogP6) / ((1 : Rat) - (q11EdgeS005G032082F00LogY ^ 2))))) + ((q11EdgeS005G032082F00LogK : Rat) * L2.hi)) = N3.frac (-179349560866433025555000844871761140136242807397958319586788223681312398877013335510532252783012738305818257384868653113041992621987801604274846553298151624712068147) (175277380043038200519989642391562154810492605228686301577836865696606003352577220953139132676745678276052789360635459852749413158572676839112704000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (371751762305351362555041226372752354115547835100439265610670189240776589440841577279683776323486080299661625073166406919726902392578125 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (233096152161131321210999212738908631851875880200226977682733701913408503159791005527291521897386460460620852344533390765214803992699248160066764800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (17948403716407111733246939380895964652594442775417477281570495047332454743303907425601447186098757455467805630529071088921539907437842108325140889600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-122709903287092970563967915617827260581885929771173732205915559278558957477819983647746391060476108039951426651285691819711711214670536 : Int) * 233096152161131321210999212738908631851875880200226977682733701913408503159791005527291521897386460460620852344533390765214803992699248160066764800000000000 + (28718252891938549550382631160828680317102966050963373148690732401928225392896130979558425107090045773432813837634729225148941236949043604085752631 : Int) * 371751762305351362555041226372752354115547835100439265610670189240776589440841577279683776323486080299661625073166406919726902392578125) * (17948403716407111733246939380895964652594442775417477281570495047332454743303907425601447186098757455467805630529071088921539907437842108325140889600000000000 : Int) = (-5924509596720897169085760305881776029420848729800491317055666026251582969052483603983007386128387844893783281805294434750173817790322795721448062351243004021 : Int) * 371751762305351362555041226372752354115547835100439265610670189240776589440841577279683776323486080299661625073166406919726902392578125 * 233096152161131321210999212738908631851875880200226977682733701913408503159791005527291521897386460460620852344533390765214803992699248160066764800000000000 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G032082F00LogY * q11EdgeS005G032082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G032082F00LogY) * q11EdgeS005G032082F00LogP6) / ((1 : Rat) - (q11EdgeS005G032082F00LogY ^ 2))))) = N3.frac (-5924509596720897169085760305881776029420848729800491317055666026251582969052483603983007386128387844893783281805294434750173817790322795721448062351243004021) (17948403716407111733246939380895964652594442775417477281570495047332454743303907425601447186098757455467805630529071088921539907437842108325140889600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (17948403716407111733246939380895964652594442775417477281570495047332454743303907425601447186098757455467805630529071088921539907437842108325140889600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (790397343954 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (5982801238802370577748979793631988217531480925139159093856831682444151581101302475200482395366252485155935210176357029640513302479280702775046963200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-5924509596720897169085760305881776029420848729800491317055666026251582969052483603983007386128387844893783281805294434750173817790322795721448062351243004021 : Int) * 790397343954 + (1 : Int) * 17948403716407111733246939380895964652594442775417477281570495047332454743303907425601447186098757455467805630529071088921539907437842108325140889600000000000) * (5982801238802370577748979793631988217531480925139159093856831682444151581101302475200482395366252485155935210176357029640513302479280702775046963200000000000 : Int) = (-1974836532232729697374865407238397326229099720285220772852605771613782952675894456337845918037423274095706003770484093078832039056573707525389319983747668007 : Int) * 17948403716407111733246939380895964652594442775417477281570495047332454743303907425601447186098757455467805630529071088921539907437842108325140889600000000000 * 790397343954 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G032082F00LogY * q11EdgeS005G032082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G032082F00LogY) * q11EdgeS005G032082F00LogP6) / ((1 : Rat) - (q11EdgeS005G032082F00LogY ^ 2))))) + ((q11EdgeS005G032082F00LogUp - q11EdgeS005G032082F00LogDown) / q11EdgeS005G032082F00LogDown)) = N3.frac (-1974836532232729697374865407238397326229099720285220772852605771613782952675894456337845918037423274095706003770484093078832039056573707525389319983747668007) (5982801238802370577748979793631988217531480925139159093856831682444151581101302475200482395366252485155935210176357029640513302479280702775046963200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (-1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G032082F00LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (5982801238802370577748979793631988217531480925139159093856831682444151581101302475200482395366252485155935210176357029640513302479280702775046963200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (58425793347679400173329880797187384936830868409562100525945621898868667784192406984379710892248559425350929786878486617583137719524225613037568000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-1974836532232729697374865407238397326229099720285220772852605771613782952675894456337845918037423274095706003770484093078832039056573707525389319983747668007 : Int) * 1000000000000000000000 + (-693147180559945309417 : Int) * 5982801238802370577748979793631988217531480925139159093856831682444151581101302475200482395366252485155935210176357029640513302479280702775046963200000000000) * (58425793347679400173329880797187384936830868409562100525945621898868667784192406984379710892248559425350929786878486617583137719524225613037568000000000000000000000 : Int) = (-59783186941007235659161580065841225223687663412732259735313513951439991102873854543475574307842073587212421189524595816440775512914984340994107844144163343386037231 : Int) * 5982801238802370577748979793631988217531480925139159093856831682444151581101302475200482395366252485155935210176357029640513302479280702775046963200000000000 * 1000000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G032082F00LogY * q11EdgeS005G032082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G032082F00LogY) * q11EdgeS005G032082F00LogP6) / ((1 : Rat) - (q11EdgeS005G032082F00LogY ^ 2))))) + ((q11EdgeS005G032082F00LogUp - q11EdgeS005G032082F00LogDown) / q11EdgeS005G032082F00LogDown)) + ((q11EdgeS005G032082F00LogK : Rat) * L2.lo)) = N3.frac (-59783186941007235659161580065841225223687663412732259735313513951439991102873854543475574307842073587212421189524595816440775512914984340994107844144163343386037231) (58425793347679400173329880797187384936830868409562100525945621898868667784192406984379710892248559425350929786878486617583137719524225613037568000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (175277380043038200519989642391562154810492605228686301577836865696606003352577220953139132676745678276052789360635459852749413158572676839112704000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (-1125056339619 : Int) * 175277380043038200519989642391562154810492605228686301577836865696606003352577220953139132676745678276052789360635459852749413158572676839112704000000000000000000000 ≤ (-179349560866433025555000844871761140136242807397958319586788223681312398877013335510532252783012738305818257384868653113041992621987801604274846553298151624712068147 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (-179349560866433025555000844871761140136242807397958319586788223681312398877013335510532252783012738305818257384868653113041992621987801604274846553298151624712068147 : Int) * 1099511627776 < ((-1125056339619 : Int)+1) * 175277380043038200519989642391562154810492605228686301577836865696606003352577220953139132676745678276052789360635459852749413158572676839112704000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G032082F00LogY * q11EdgeS005G032082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G032082F00LogY) * q11EdgeS005G032082F00LogP6) / ((1 : Rat) - (q11EdgeS005G032082F00LogY ^ 2))))) + ((q11EdgeS005G032082F00LogK : Rat) * L2.hi))) = N3.frac (-1125056339619) 1099511627776 := root129_rdn_cert (-1125056339619 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (58425793347679400173329880797187384936830868409562100525945621898868667784192406984379710892248559425350929786878486617583137719524225613037568000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((-1125056339346 : Int)-1) * 58425793347679400173329880797187384936830868409562100525945621898868667784192406984379710892248559425350929786878486617583137719524225613037568000000000000000000000 < (-59783186941007235659161580065841225223687663412732259735313513951439991102873854543475574307842073587212421189524595816440775512914984340994107844144163343386037231 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (-59783186941007235659161580065841225223687663412732259735313513951439991102873854543475574307842073587212421189524595816440775512914984340994107844144163343386037231 : Int) * 1099511627776 ≤ (-1125056339346 : Int) * 58425793347679400173329880797187384936830868409562100525945621898868667784192406984379710892248559425350929786878486617583137719524225613037568000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G032082F00LogY * q11EdgeS005G032082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G032082F00LogY) * q11EdgeS005G032082F00LogP6) / ((1 : Rat) - (q11EdgeS005G032082F00LogY ^ 2))))) + ((q11EdgeS005G032082F00LogUp - q11EdgeS005G032082F00LogDown) / q11EdgeS005G032082F00LogDown)) + ((q11EdgeS005G032082F00LogK : Rat) * L2.lo))) = N3.frac (-1125056339346) 1099511627776 := root129_rup_cert (-1125056339346 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G032082F00LogPositive.lo = N3.frac (-1125056339619) (1099511627776) := by simp only [q11EdgeS005G032082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G032082F00LogPositive.hi = N3.frac (-562528169673) (549755813888) := by simp only [q11EdgeS005G032082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (-1125056339619 : Int) * 1099511627776 = (-1125056339619 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G032082F00LogY * q11EdgeS005G032082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G032082F00LogY) * q11EdgeS005G032082F00LogP6) / ((1 : Rat) - (q11EdgeS005G032082F00LogY ^ 2))))) + ((q11EdgeS005G032082F00LogK : Rat) * L2.hi))) = q11EdgeS005G032082F00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (-1125056339346 : Int) * 549755813888 = (-562528169673 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G032082F00LogY * q11EdgeS005G032082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G032082F00LogY) * q11EdgeS005G032082F00LogP6) / ((1 : Rat) - (q11EdgeS005G032082F00LogY ^ 2))))) + ((q11EdgeS005G032082F00LogUp - q11EdgeS005G032082F00LogDown) / q11EdgeS005G032082F00LogDown)) + ((q11EdgeS005G032082F00LogK : Rat) * L2.lo))) = q11EdgeS005G032082F00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G032082F00LogValue : QI := ⟨((-1125056339619 : Rat) / 1099511627776), ((-562528169673 : Rat) / 549755813888)⟩
theorem q11EdgeS005G032082F00LogValue_exact : logI q11EdgeS005G032082F00LogArgument = q11EdgeS005G032082F00LogValue := by
  refine q11LogI082_exact q11EdgeS005G032082F00LogArgument q11EdgeS005G032082F00LogK q11EdgeS005G032082F00LogPositive q11EdgeS005G032082F00LogValue q11EdgeS005G032082F00LogK_exact q11EdgeS005G032082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082F00LogArgument = N3.frac (12808334948518696566471530702232334498564761) (35635021590241195227939553323391644025000000) := by simp only [q11EdgeS005G032082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (35635021590241195227939553323391644025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 35635021590241195227939553323391644025000000 < (12808334948518696566471530702232334498564761 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G032082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G032082F00LogPositive.lo = N3.frac (-1125056339619) (1099511627776) := by simp only [q11EdgeS005G032082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G032082F00LogPositive.hi = N3.frac (-562528169673) (549755813888) := by simp only [q11EdgeS005G032082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G032082F00LogValue.lo = N3.frac (-1125056339619) (1099511627776) := by simp only [q11EdgeS005G032082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G032082F00LogValue.hi = N3.frac (-562528169673) (549755813888) := by simp only [q11EdgeS005G032082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-1125056339619 : Int) * 1099511627776 = (-1125056339619 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G032082F00LogPositive.lo = q11EdgeS005G032082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-562528169673 : Int) * 549755813888 = (-562528169673 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G032082F00LogPositive.hi = q11EdgeS005G032082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G032082F00AtanMagnitude : Rat := ((866484592056729928727 : Rat) / 819971206410000000000)
def q11EdgeS005G032082F00AtanReduced : Rat := ((819971206410000000000 : Rat) / 866484592056729928727)
def q11EdgeS005G032082F00AtanRatio : Rat := ((680431049469810213819 : Rat) / 5925851987456919714908)
def q11EdgeS005G032082F00AtanDown : Rat := ((126250512563 : Rat) / 1099511627776)
def q11EdgeS005G032082F00AtanUp : Rat := ((31562628141 : Rat) / 274877906944)
def q11EdgeS005G032082F00AtanIndex : Nat := 3
theorem q11EdgeS005G032082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G032082F00AtanArgument = q11EdgeS005G032082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS005G032082F00AtanArgument = N3.frac (866484592056729928727) (819971206410000000000) := by simp only [q11EdgeS005G032082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (819971206410000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 819971206410000000000 ≤ (866484592056729928727 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G032082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G032082F00AtanMagnitude = N3.frac (866484592056729928727) (819971206410000000000) := by simp only [q11EdgeS005G032082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (819971206410000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (819971206410000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (866484592056729928727 : Int) * 819971206410000000000 = (866484592056729928727 : Int) * 819971206410000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G032082F00AtanArgument = q11EdgeS005G032082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G032082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS005G032082F00AtanMagnitude = q11EdgeS005G032082F00AtanReduced := by
  have hBridge1 : q11EdgeS005G032082F00AtanMagnitude = N3.frac (866484592056729928727) (819971206410000000000) := by simp only [q11EdgeS005G032082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (819971206410000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 819971206410000000000 < (866484592056729928727 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G032082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (819971206410000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (866484592056729928727 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (866484592056729928727 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 819971206410000000000 * (866484592056729928727 : Int) = (819971206410000000000 : Int) * 1 * (866484592056729928727 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G032082F00AtanMagnitude) = N3.frac (819971206410000000000) (866484592056729928727) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G032082F00AtanReduced = N3.frac (819971206410000000000) (866484592056729928727) := by simp only [q11EdgeS005G032082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (866484592056729928727 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (866484592056729928727 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (819971206410000000000 : Int) * 866484592056729928727 = (819971206410000000000 : Int) * 866484592056729928727 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G032082F00AtanMagnitude) = q11EdgeS005G032082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G032082F00AtanIndex_exact : atIdx q11EdgeS005G032082F00AtanReduced = q11EdgeS005G032082F00AtanIndex := by
  have hBridge1 : q11EdgeS005G032082F00AtanReduced = N3.frac (819971206410000000000) (866484592056729928727) := by simp only [q11EdgeS005G032082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (866484592056729928727 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 866484592056729928727 ≤ (819971206410000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G032082F00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (866484592056729928727 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 866484592056729928727 ≤ (819971206410000000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G032082F00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (866484592056729928727 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 866484592056729928727 ≤ (819971206410000000000 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G032082F00AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G032082F00AtanIndex]
theorem q11EdgeS005G032082F00AtanRatio_exact : (q11EdgeS005G032082F00AtanReduced - (q11EdgeS005G032082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS005G032082F00AtanReduced * ((q11EdgeS005G032082F00AtanIndex : Rat) / 4)) = q11EdgeS005G032082F00AtanRatio := by
  have hBridge1 : q11EdgeS005G032082F00AtanReduced = N3.frac (819971206410000000000) (866484592056729928727) := by simp only [q11EdgeS005G032082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G032082F00AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G032082F00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G032082F00AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G032082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (866484592056729928727 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3465938368226919714908 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((819971206410000000000 : Int) * 4 - (3 : Int) * 866484592056729928727) * (3465938368226919714908 : Int) = (680431049469810213819 : Int) * 866484592056729928727 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G032082F00AtanReduced - ((q11EdgeS005G032082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (680431049469810213819) (3465938368226919714908) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (866484592056729928727 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (866484592056729928727 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (819971206410000000000 : Int) * (3 : Int) * (866484592056729928727 : Int) = (614978404807500000000 : Int) * 866484592056729928727 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G032082F00AtanReduced * ((q11EdgeS005G032082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (614978404807500000000) (866484592056729928727) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (866484592056729928727 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (866484592056729928727 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 866484592056729928727 + (614978404807500000000 : Int) * 1) * (866484592056729928727 : Int) = (1481462996864229928727 : Int) * 1 * 866484592056729928727 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G032082F00AtanReduced * ((q11EdgeS005G032082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1481462996864229928727) (866484592056729928727) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3465938368226919714908 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (866484592056729928727 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5925851987456919714908 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1481462996864229928727 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (680431049469810213819 : Int) * 866484592056729928727 * (5925851987456919714908 : Int) = (680431049469810213819 : Int) * 3465938368226919714908 * (1481462996864229928727 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G032082F00AtanReduced - ((q11EdgeS005G032082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G032082F00AtanReduced * ((q11EdgeS005G032082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (680431049469810213819) (5925851987456919714908) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G032082F00AtanRatio = N3.frac (680431049469810213819) (5925851987456919714908) := by simp only [q11EdgeS005G032082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (5925851987456919714908 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (5925851987456919714908 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (680431049469810213819 : Int) * 5925851987456919714908 = (680431049469810213819 : Int) * 5925851987456919714908 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G032082F00AtanReduced - ((q11EdgeS005G032082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G032082F00AtanReduced * ((q11EdgeS005G032082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G032082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G032082F00AtanDown_exact : rdn q11EdgeS005G032082F00AtanRatio = q11EdgeS005G032082F00AtanDown := by
  have hBridge1 : q11EdgeS005G032082F00AtanRatio = N3.frac (680431049469810213819) (5925851987456919714908) := by simp only [q11EdgeS005G032082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (5925851987456919714908 : Nat) := by decide +kernel
  have hInt3 : (126250512563 : Int) * 5925851987456919714908 ≤ (680431049469810213819 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (680431049469810213819 : Int) * 1099511627776 < ((126250512563 : Int)+1) * 5925851987456919714908 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G032082F00AtanRatio) = N3.frac (126250512563) 1099511627776 := root129_rdn_cert (126250512563 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G032082F00AtanDown = N3.frac (126250512563) (1099511627776) := by simp only [q11EdgeS005G032082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (126250512563 : Int) * 1099511627776 = (126250512563 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G032082F00AtanRatio) = q11EdgeS005G032082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G032082F00AtanUp_exact : rup q11EdgeS005G032082F00AtanRatio = q11EdgeS005G032082F00AtanUp := by
  have hBridge1 : q11EdgeS005G032082F00AtanRatio = N3.frac (680431049469810213819) (5925851987456919714908) := by simp only [q11EdgeS005G032082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (5925851987456919714908 : Nat) := by decide +kernel
  have hInt3 : ((126250512564 : Int)-1) * 5925851987456919714908 < (680431049469810213819 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (680431049469810213819 : Int) * 1099511627776 ≤ (126250512564 : Int) * 5925851987456919714908 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G032082F00AtanRatio) = N3.frac (126250512564) 1099511627776 := root129_rup_cert (126250512564 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G032082F00AtanUp = N3.frac (31562628141) (274877906944) := by simp only [q11EdgeS005G032082F00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (126250512564 : Int) * 274877906944 = (31562628141 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G032082F00AtanRatio) = q11EdgeS005G032082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G032082F00AtanH0 : Rat := ((1272640139936210616737658726862261857902621195579008367055308340381811962669782439616419991196160265479160825750985947266859 : Rat) / (495 * 2 ^ 400))
def q11EdgeS005G032082F00AtanH1 : Rat := ((349675801881105807208460639008891448685854405030406204059390679510005620490779166156148266729246669 : Rat) / (495 * 2 ^ 320))
def q11EdgeS005G032082F00AtanH2 : Rat := ((173287269473129157713530522012360877763958928025432159171479864713001316859 : Rat) / (495 * 2 ^ 240))
def q11EdgeS005G032082F00AtanH3 : Rat := ((143220931588897073743654996503172188688090197775279 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G032082F00AtanH4 : Rat := ((13154731288459138934307215 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G032082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G032082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G032082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G032082F00AtanP1 : Rat := ((15939191922420220828969 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G032082F00AtanP2 : Rat := ((254057839139746014969294242321935393549602961 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G032082F00AtanP3 : Rat := ((4049476657443775506699642789505414257861124876728356453692236977209 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G032082F00AtanP4 : Rat := ((64545385628357062163450041818704707220465815385934018795605488586838863789060760739967521 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G032082F00AtanP5 : Rat := ((1028801289237007094822186733823110698977897606154629409595714880822832178610503285238330242497624283524755915849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G032082F00AtanP6 : Rat := ((16398261199182012759854037873027603927000741309097751721398746961123777724839734727343329207079583079384561650357970191969453585429681 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G032082F00AtanH6_exact : hsum (-q11EdgeS005G032082F00AtanDown ^ 2) 6 0 = q11EdgeS005G032082F00AtanH6 := by
  have hBridge1 : q11EdgeS005G032082F00AtanDown = N3.frac (126250512563) (1099511627776) := by simp only [q11EdgeS005G032082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (126250512563 : Int) * (126250512563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15939191922420220828969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G032082F00AtanDown * q11EdgeS005G032082F00AtanDown) = N3.frac (15939191922420220828969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082F00AtanDown ^ 2) = (q11EdgeS005G032082F00AtanDown * q11EdgeS005G032082F00AtanDown) := pow_two q11EdgeS005G032082F00AtanDown
  have hBridge8 : (q11EdgeS005G032082F00AtanDown ^ 2) = N3.frac (15939191922420220828969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082F00AtanDown ^ 2)) = N3.frac (-15939191922420220828969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15939191922420220828969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082F00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G032082F00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G032082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G032082F00AtanH5_exact : hsum (-q11EdgeS005G032082F00AtanDown ^ 2) 5 1 = q11EdgeS005G032082F00AtanH5 := by
  have hBridge1 : q11EdgeS005G032082F00AtanDown = N3.frac (126250512563) (1099511627776) := by simp only [q11EdgeS005G032082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (126250512563 : Int) * (126250512563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15939191922420220828969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G032082F00AtanDown * q11EdgeS005G032082F00AtanDown) = N3.frac (15939191922420220828969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082F00AtanDown ^ 2) = (q11EdgeS005G032082F00AtanDown * q11EdgeS005G032082F00AtanDown) := pow_two q11EdgeS005G032082F00AtanDown
  have hBridge8 : (q11EdgeS005G032082F00AtanDown ^ 2) = N3.frac (15939191922420220828969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082F00AtanDown ^ 2)) = N3.frac (-15939191922420220828969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15939191922420220828969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082F00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G032082F00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G032082F00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G032082F00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-15939191922420220828969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G032082F00AtanDown ^ 2)) * q11EdgeS005G032082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G032082F00AtanDown ^ 2)) * q11EdgeS005G032082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G032082F00AtanDown ^ 2)) * q11EdgeS005G032082F00AtanH6)) = q11EdgeS005G032082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G032082F00AtanDown ^ 2) 5 0 q11EdgeS005G032082F00AtanH6 q11EdgeS005G032082F00AtanH5 q11EdgeS005G032082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c31e783180cc723f : q11EdgeS005G032082F00AtanH4 = N3.frac (13154731288459138934307215) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G032082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082F00AtanH4_exact : hsum (-q11EdgeS005G032082F00AtanDown ^ 2) 4 2 = q11EdgeS005G032082F00AtanH4 := by
  have hBridge1 : q11EdgeS005G032082F00AtanDown = N3.frac (126250512563) (1099511627776) := by simp only [q11EdgeS005G032082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (126250512563 : Int) * (126250512563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15939191922420220828969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G032082F00AtanDown * q11EdgeS005G032082F00AtanDown) = N3.frac (15939191922420220828969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082F00AtanDown ^ 2) = (q11EdgeS005G032082F00AtanDown * q11EdgeS005G032082F00AtanDown) := pow_two q11EdgeS005G032082F00AtanDown
  have hBridge8 : (q11EdgeS005G032082F00AtanDown ^ 2) = N3.frac (15939191922420220828969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082F00AtanDown ^ 2)) = N3.frac (-15939191922420220828969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15939191922420220828969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082F00AtanH4 = N3.frac (13154731288459138934307215) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c31e783180cc723f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G032082F00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G032082F00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-15939191922420220828969 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-15939191922420220828969 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G032082F00AtanDown ^ 2)) * q11EdgeS005G032082F00AtanH5) = N3.frac (-15939191922420220828969) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-15939191922420220828969 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13154731288459138934307215 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G032082F00AtanDown ^ 2)) * q11EdgeS005G032082F00AtanH5)) = N3.frac (13154731288459138934307215) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13154731288459138934307215 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13154731288459138934307215 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G032082F00AtanDown ^ 2)) * q11EdgeS005G032082F00AtanH5)) = q11EdgeS005G032082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G032082F00AtanDown ^ 2) 4 1 q11EdgeS005G032082F00AtanH5 q11EdgeS005G032082F00AtanH4 q11EdgeS005G032082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_51dcd86d92c6ddb8 : q11EdgeS005G032082F00AtanH3 = N3.frac (143220931588897073743654996503172188688090197775279) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G032082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082F00AtanH3_exact : hsum (-q11EdgeS005G032082F00AtanDown ^ 2) 3 3 = q11EdgeS005G032082F00AtanH3 := by
  have hBridge1 : q11EdgeS005G032082F00AtanDown = N3.frac (126250512563) (1099511627776) := by simp only [q11EdgeS005G032082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (126250512563 : Int) * (126250512563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15939191922420220828969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G032082F00AtanDown * q11EdgeS005G032082F00AtanDown) = N3.frac (15939191922420220828969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082F00AtanDown ^ 2) = (q11EdgeS005G032082F00AtanDown * q11EdgeS005G032082F00AtanDown) := pow_two q11EdgeS005G032082F00AtanDown
  have hBridge8 : (q11EdgeS005G032082F00AtanDown ^ 2) = N3.frac (15939191922420220828969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082F00AtanDown ^ 2)) = N3.frac (-15939191922420220828969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15939191922420220828969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082F00AtanH3 = N3.frac (143220931588897073743654996503172188688090197775279) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_51dcd86d92c6ddb8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G032082F00AtanH4 = N3.frac (13154731288459138934307215) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c31e783180cc723f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-15939191922420220828969 : Int) * (13154731288459138934307215 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-209675786694616451215685990819975751121017711335 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G032082F00AtanDown ^ 2)) * q11EdgeS005G032082F00AtanH4) = N3.frac (-209675786694616451215685990819975751121017711335) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-209675786694616451215685990819975751121017711335 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143220931588897073743654996503172188688090197775279 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G032082F00AtanDown ^ 2)) * q11EdgeS005G032082F00AtanH4)) = N3.frac (143220931588897073743654996503172188688090197775279) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143220931588897073743654996503172188688090197775279 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143220931588897073743654996503172188688090197775279 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G032082F00AtanDown ^ 2)) * q11EdgeS005G032082F00AtanH4)) = q11EdgeS005G032082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G032082F00AtanDown ^ 2) 3 2 q11EdgeS005G032082F00AtanH4 q11EdgeS005G032082F00AtanH3 q11EdgeS005G032082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_01d61a03e7efcd2f : q11EdgeS005G032082F00AtanH2 = N3.frac (173287269473129157713530522012360877763958928025432159171479864713001316859) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G032082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082F00AtanH2_exact : hsum (-q11EdgeS005G032082F00AtanDown ^ 2) 2 4 = q11EdgeS005G032082F00AtanH2 := by
  have hBridge1 : q11EdgeS005G032082F00AtanDown = N3.frac (126250512563) (1099511627776) := by simp only [q11EdgeS005G032082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (126250512563 : Int) * (126250512563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15939191922420220828969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G032082F00AtanDown * q11EdgeS005G032082F00AtanDown) = N3.frac (15939191922420220828969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082F00AtanDown ^ 2) = (q11EdgeS005G032082F00AtanDown * q11EdgeS005G032082F00AtanDown) := pow_two q11EdgeS005G032082F00AtanDown
  have hBridge8 : (q11EdgeS005G032082F00AtanDown ^ 2) = N3.frac (15939191922420220828969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082F00AtanDown ^ 2)) = N3.frac (-15939191922420220828969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15939191922420220828969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082F00AtanH2 = N3.frac (173287269473129157713530522012360877763958928025432159171479864713001316859) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_01d61a03e7efcd2f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G032082F00AtanH3 = N3.frac (143220931588897073743654996503172188688090197775279) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_51dcd86d92c6ddb8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-15939191922420220828969 : Int) * (143220931588897073743654996503172188688090197775279 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-326117987986178183043186112237611060592395553050823536511829842993608193 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G032082F00AtanDown ^ 2)) * q11EdgeS005G032082F00AtanH3) = N3.frac (-326117987986178183043186112237611060592395553050823536511829842993608193) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-326117987986178183043186112237611060592395553050823536511829842993608193 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (173287269473129157713530522012360877763958928025432159171479864713001316859 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G032082F00AtanDown ^ 2)) * q11EdgeS005G032082F00AtanH3)) = N3.frac (173287269473129157713530522012360877763958928025432159171479864713001316859) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (173287269473129157713530522012360877763958928025432159171479864713001316859 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (173287269473129157713530522012360877763958928025432159171479864713001316859 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G032082F00AtanDown ^ 2)) * q11EdgeS005G032082F00AtanH3)) = q11EdgeS005G032082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G032082F00AtanDown ^ 2) 2 3 q11EdgeS005G032082F00AtanH3 q11EdgeS005G032082F00AtanH2 q11EdgeS005G032082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3c0f7f078fc7d3ac : q11EdgeS005G032082F00AtanH1 = N3.frac (349675801881105807208460639008891448685854405030406204059390679510005620490779166156148266729246669) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G032082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082F00AtanH1_exact : hsum (-q11EdgeS005G032082F00AtanDown ^ 2) 1 5 = q11EdgeS005G032082F00AtanH1 := by
  have hBridge1 : q11EdgeS005G032082F00AtanDown = N3.frac (126250512563) (1099511627776) := by simp only [q11EdgeS005G032082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (126250512563 : Int) * (126250512563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15939191922420220828969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G032082F00AtanDown * q11EdgeS005G032082F00AtanDown) = N3.frac (15939191922420220828969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082F00AtanDown ^ 2) = (q11EdgeS005G032082F00AtanDown * q11EdgeS005G032082F00AtanDown) := pow_two q11EdgeS005G032082F00AtanDown
  have hBridge8 : (q11EdgeS005G032082F00AtanDown ^ 2) = N3.frac (15939191922420220828969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082F00AtanDown ^ 2)) = N3.frac (-15939191922420220828969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15939191922420220828969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082F00AtanH1 = N3.frac (349675801881105807208460639008891448685854405030406204059390679510005620490779166156148266729246669) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3c0f7f078fc7d3ac
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G032082F00AtanH2 = N3.frac (173287269473129157713530522012360877763958928025432159171479864713001316859) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_01d61a03e7efcd2f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-15939191922420220828969 : Int) * (173287269473129157713530522012360877763958928025432159171479864713001316859 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-2762059045844356386717942509084650223591841158441502981871185780660634263026524597640477615288371 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G032082F00AtanDown ^ 2)) * q11EdgeS005G032082F00AtanH2) = N3.frac (-2762059045844356386717942509084650223591841158441502981871185780660634263026524597640477615288371) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-2762059045844356386717942509084650223591841158441502981871185780660634263026524597640477615288371 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (349675801881105807208460639008891448685854405030406204059390679510005620490779166156148266729246669 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G032082F00AtanDown ^ 2)) * q11EdgeS005G032082F00AtanH2)) = N3.frac (349675801881105807208460639008891448685854405030406204059390679510005620490779166156148266729246669) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (349675801881105807208460639008891448685854405030406204059390679510005620490779166156148266729246669 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (349675801881105807208460639008891448685854405030406204059390679510005620490779166156148266729246669 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G032082F00AtanDown ^ 2)) * q11EdgeS005G032082F00AtanH2)) = q11EdgeS005G032082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G032082F00AtanDown ^ 2) 1 4 q11EdgeS005G032082F00AtanH2 q11EdgeS005G032082F00AtanH1 q11EdgeS005G032082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d065e63efeff925a : q11EdgeS005G032082F00AtanH0 = N3.frac (1272640139936210616737658726862261857902621195579008367055308340381811962669782439616419991196160265479160825750985947266859) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G032082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082F00AtanH0_exact : hsum (-q11EdgeS005G032082F00AtanDown ^ 2) 0 6 = q11EdgeS005G032082F00AtanH0 := by
  have hBridge1 : q11EdgeS005G032082F00AtanDown = N3.frac (126250512563) (1099511627776) := by simp only [q11EdgeS005G032082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (126250512563 : Int) * (126250512563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15939191922420220828969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G032082F00AtanDown * q11EdgeS005G032082F00AtanDown) = N3.frac (15939191922420220828969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082F00AtanDown ^ 2) = (q11EdgeS005G032082F00AtanDown * q11EdgeS005G032082F00AtanDown) := pow_two q11EdgeS005G032082F00AtanDown
  have hBridge8 : (q11EdgeS005G032082F00AtanDown ^ 2) = N3.frac (15939191922420220828969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082F00AtanDown ^ 2)) = N3.frac (-15939191922420220828969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15939191922420220828969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082F00AtanH0 = N3.frac (1272640139936210616737658726862261857902621195579008367055308340381811962669782439616419991196160265479160825750985947266859) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d065e63efeff925a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G032082F00AtanH1 = N3.frac (349675801881105807208460639008891448685854405030406204059390679510005620490779166156148266729246669) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3c0f7f078fc7d3ac
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-15939191922420220828969 : Int) * (349675801881105807208460639008891448685854405030406204059390679510005620490779166156148266729246669 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-5573549716809135142021263279229019890583171871457271795868041105808610228553951725254458677507961081611244375524061954261 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G032082F00AtanDown ^ 2)) * q11EdgeS005G032082F00AtanH1) = N3.frac (-5573549716809135142021263279229019890583171871457271795868041105808610228553951725254458677507961081611244375524061954261) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-5573549716809135142021263279229019890583171871457271795868041105808610228553951725254458677507961081611244375524061954261 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1272640139936210616737658726862261857902621195579008367055308340381811962669782439616419991196160265479160825750985947266859 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G032082F00AtanDown ^ 2)) * q11EdgeS005G032082F00AtanH1)) = N3.frac (1272640139936210616737658726862261857902621195579008367055308340381811962669782439616419991196160265479160825750985947266859) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1272640139936210616737658726862261857902621195579008367055308340381811962669782439616419991196160265479160825750985947266859 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1272640139936210616737658726862261857902621195579008367055308340381811962669782439616419991196160265479160825750985947266859 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G032082F00AtanDown ^ 2)) * q11EdgeS005G032082F00AtanH1)) = q11EdgeS005G032082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G032082F00AtanDown ^ 2) 0 5 q11EdgeS005G032082F00AtanH1 q11EdgeS005G032082F00AtanH0 q11EdgeS005G032082F00AtanH1_exact hBridge33
theorem q11EdgeS005G032082F00AtanP0_exact : (q11EdgeS005G032082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G032082F00AtanP0 := by
  have hBridge1 : q11EdgeS005G032082F00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G032082F00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G032082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9324f9a446558f64 : q11EdgeS005G032082F00AtanP1 = N3.frac (15939191922420220828969) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G032082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082F00AtanP1_exact : (q11EdgeS005G032082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G032082F00AtanP1 := by
  have hBridge1 : q11EdgeS005G032082F00AtanP1 = N3.frac (15939191922420220828969) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9324f9a446558f64
  have hBridge2 : q11EdgeS005G032082F00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G032082F00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082F00AtanDown = N3.frac (126250512563) (1099511627776) := by simp only [q11EdgeS005G032082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (126250512563 : Int) * (126250512563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15939191922420220828969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G032082F00AtanDown * q11EdgeS005G032082F00AtanDown) = N3.frac (15939191922420220828969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082F00AtanDown ^ 2) = (q11EdgeS005G032082F00AtanDown * q11EdgeS005G032082F00AtanDown) := pow_two q11EdgeS005G032082F00AtanDown
  have hBridge10 : (q11EdgeS005G032082F00AtanDown ^ 2) = N3.frac (15939191922420220828969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (15939191922420220828969 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15939191922420220828969 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G032082F00AtanP0 * (q11EdgeS005G032082F00AtanDown ^ 2)) = N3.frac (15939191922420220828969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15939191922420220828969 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (15939191922420220828969 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082F00AtanP0 * (q11EdgeS005G032082F00AtanDown ^ 2)) = q11EdgeS005G032082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082F00AtanDown ^ 2) 0 q11EdgeS005G032082F00AtanP0 q11EdgeS005G032082F00AtanP1 q11EdgeS005G032082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2f01dd71f2cf930c : q11EdgeS005G032082F00AtanP2 = N3.frac (254057839139746014969294242321935393549602961) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G032082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082F00AtanP2_exact : (q11EdgeS005G032082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G032082F00AtanP2 := by
  have hBridge1 : q11EdgeS005G032082F00AtanP2 = N3.frac (254057839139746014969294242321935393549602961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2f01dd71f2cf930c
  have hBridge2 : q11EdgeS005G032082F00AtanP1 = N3.frac (15939191922420220828969) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9324f9a446558f64
  have hBridge3 : q11EdgeS005G032082F00AtanDown = N3.frac (126250512563) (1099511627776) := by simp only [q11EdgeS005G032082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (126250512563 : Int) * (126250512563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15939191922420220828969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G032082F00AtanDown * q11EdgeS005G032082F00AtanDown) = N3.frac (15939191922420220828969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082F00AtanDown ^ 2) = (q11EdgeS005G032082F00AtanDown * q11EdgeS005G032082F00AtanDown) := pow_two q11EdgeS005G032082F00AtanDown
  have hBridge10 : (q11EdgeS005G032082F00AtanDown ^ 2) = N3.frac (15939191922420220828969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15939191922420220828969 : Int) * (15939191922420220828969 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (254057839139746014969294242321935393549602961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G032082F00AtanP1 * (q11EdgeS005G032082F00AtanDown ^ 2)) = N3.frac (254057839139746014969294242321935393549602961) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (254057839139746014969294242321935393549602961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (254057839139746014969294242321935393549602961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082F00AtanP1 * (q11EdgeS005G032082F00AtanDown ^ 2)) = q11EdgeS005G032082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082F00AtanDown ^ 2) 1 q11EdgeS005G032082F00AtanP1 q11EdgeS005G032082F00AtanP2 q11EdgeS005G032082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_da15693e94ebfbb2 : q11EdgeS005G032082F00AtanP3 = N3.frac (4049476657443775506699642789505414257861124876728356453692236977209) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G032082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082F00AtanP3_exact : (q11EdgeS005G032082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G032082F00AtanP3 := by
  have hBridge1 : q11EdgeS005G032082F00AtanP3 = N3.frac (4049476657443775506699642789505414257861124876728356453692236977209) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_da15693e94ebfbb2
  have hBridge2 : q11EdgeS005G032082F00AtanP2 = N3.frac (254057839139746014969294242321935393549602961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2f01dd71f2cf930c
  have hBridge3 : q11EdgeS005G032082F00AtanDown = N3.frac (126250512563) (1099511627776) := by simp only [q11EdgeS005G032082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (126250512563 : Int) * (126250512563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15939191922420220828969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G032082F00AtanDown * q11EdgeS005G032082F00AtanDown) = N3.frac (15939191922420220828969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082F00AtanDown ^ 2) = (q11EdgeS005G032082F00AtanDown * q11EdgeS005G032082F00AtanDown) := pow_two q11EdgeS005G032082F00AtanDown
  have hBridge10 : (q11EdgeS005G032082F00AtanDown ^ 2) = N3.frac (15939191922420220828969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (254057839139746014969294242321935393549602961 : Int) * (15939191922420220828969 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (4049476657443775506699642789505414257861124876728356453692236977209 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G032082F00AtanP2 * (q11EdgeS005G032082F00AtanDown ^ 2)) = N3.frac (4049476657443775506699642789505414257861124876728356453692236977209) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4049476657443775506699642789505414257861124876728356453692236977209 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (4049476657443775506699642789505414257861124876728356453692236977209 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082F00AtanP2 * (q11EdgeS005G032082F00AtanDown ^ 2)) = q11EdgeS005G032082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082F00AtanDown ^ 2) 2 q11EdgeS005G032082F00AtanP2 q11EdgeS005G032082F00AtanP3 q11EdgeS005G032082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_63af3444e26c5b6c : q11EdgeS005G032082F00AtanP4 = N3.frac (64545385628357062163450041818704707220465815385934018795605488586838863789060760739967521) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G032082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082F00AtanP4_exact : (q11EdgeS005G032082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G032082F00AtanP4 := by
  have hBridge1 : q11EdgeS005G032082F00AtanP4 = N3.frac (64545385628357062163450041818704707220465815385934018795605488586838863789060760739967521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_63af3444e26c5b6c
  have hBridge2 : q11EdgeS005G032082F00AtanP3 = N3.frac (4049476657443775506699642789505414257861124876728356453692236977209) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_da15693e94ebfbb2
  have hBridge3 : q11EdgeS005G032082F00AtanDown = N3.frac (126250512563) (1099511627776) := by simp only [q11EdgeS005G032082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (126250512563 : Int) * (126250512563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15939191922420220828969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G032082F00AtanDown * q11EdgeS005G032082F00AtanDown) = N3.frac (15939191922420220828969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082F00AtanDown ^ 2) = (q11EdgeS005G032082F00AtanDown * q11EdgeS005G032082F00AtanDown) := pow_two q11EdgeS005G032082F00AtanDown
  have hBridge10 : (q11EdgeS005G032082F00AtanDown ^ 2) = N3.frac (15939191922420220828969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4049476657443775506699642789505414257861124876728356453692236977209 : Int) * (15939191922420220828969 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (64545385628357062163450041818704707220465815385934018795605488586838863789060760739967521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G032082F00AtanP3 * (q11EdgeS005G032082F00AtanDown ^ 2)) = N3.frac (64545385628357062163450041818704707220465815385934018795605488586838863789060760739967521) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (64545385628357062163450041818704707220465815385934018795605488586838863789060760739967521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (64545385628357062163450041818704707220465815385934018795605488586838863789060760739967521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082F00AtanP3 * (q11EdgeS005G032082F00AtanDown ^ 2)) = q11EdgeS005G032082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082F00AtanDown ^ 2) 3 q11EdgeS005G032082F00AtanP3 q11EdgeS005G032082F00AtanP4 q11EdgeS005G032082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3c2dff509daf301c : q11EdgeS005G032082F00AtanP5 = N3.frac (1028801289237007094822186733823110698977897606154629409595714880822832178610503285238330242497624283524755915849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G032082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082F00AtanP5_exact : (q11EdgeS005G032082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G032082F00AtanP5 := by
  have hBridge1 : q11EdgeS005G032082F00AtanP5 = N3.frac (1028801289237007094822186733823110698977897606154629409595714880822832178610503285238330242497624283524755915849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3c2dff509daf301c
  have hBridge2 : q11EdgeS005G032082F00AtanP4 = N3.frac (64545385628357062163450041818704707220465815385934018795605488586838863789060760739967521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_63af3444e26c5b6c
  have hBridge3 : q11EdgeS005G032082F00AtanDown = N3.frac (126250512563) (1099511627776) := by simp only [q11EdgeS005G032082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (126250512563 : Int) * (126250512563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15939191922420220828969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G032082F00AtanDown * q11EdgeS005G032082F00AtanDown) = N3.frac (15939191922420220828969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082F00AtanDown ^ 2) = (q11EdgeS005G032082F00AtanDown * q11EdgeS005G032082F00AtanDown) := pow_two q11EdgeS005G032082F00AtanDown
  have hBridge10 : (q11EdgeS005G032082F00AtanDown ^ 2) = N3.frac (15939191922420220828969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (64545385628357062163450041818704707220465815385934018795605488586838863789060760739967521 : Int) * (15939191922420220828969 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1028801289237007094822186733823110698977897606154629409595714880822832178610503285238330242497624283524755915849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G032082F00AtanP4 * (q11EdgeS005G032082F00AtanDown ^ 2)) = N3.frac (1028801289237007094822186733823110698977897606154629409595714880822832178610503285238330242497624283524755915849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1028801289237007094822186733823110698977897606154629409595714880822832178610503285238330242497624283524755915849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1028801289237007094822186733823110698977897606154629409595714880822832178610503285238330242497624283524755915849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082F00AtanP4 * (q11EdgeS005G032082F00AtanDown ^ 2)) = q11EdgeS005G032082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082F00AtanDown ^ 2) 4 q11EdgeS005G032082F00AtanP4 q11EdgeS005G032082F00AtanP5 q11EdgeS005G032082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_21c13f64dd1b722e : q11EdgeS005G032082F00AtanP6 = N3.frac (16398261199182012759854037873027603927000741309097751721398746961123777724839734727343329207079583079384561650357970191969453585429681) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G032082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082F00AtanP6_exact : (q11EdgeS005G032082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G032082F00AtanP6 := by
  have hBridge1 : q11EdgeS005G032082F00AtanP6 = N3.frac (16398261199182012759854037873027603927000741309097751721398746961123777724839734727343329207079583079384561650357970191969453585429681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_21c13f64dd1b722e
  have hBridge2 : q11EdgeS005G032082F00AtanP5 = N3.frac (1028801289237007094822186733823110698977897606154629409595714880822832178610503285238330242497624283524755915849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3c2dff509daf301c
  have hBridge3 : q11EdgeS005G032082F00AtanDown = N3.frac (126250512563) (1099511627776) := by simp only [q11EdgeS005G032082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (126250512563 : Int) * (126250512563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15939191922420220828969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G032082F00AtanDown * q11EdgeS005G032082F00AtanDown) = N3.frac (15939191922420220828969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082F00AtanDown ^ 2) = (q11EdgeS005G032082F00AtanDown * q11EdgeS005G032082F00AtanDown) := pow_two q11EdgeS005G032082F00AtanDown
  have hBridge10 : (q11EdgeS005G032082F00AtanDown ^ 2) = N3.frac (15939191922420220828969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1028801289237007094822186733823110698977897606154629409595714880822832178610503285238330242497624283524755915849 : Int) * (15939191922420220828969 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (16398261199182012759854037873027603927000741309097751721398746961123777724839734727343329207079583079384561650357970191969453585429681 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G032082F00AtanP5 * (q11EdgeS005G032082F00AtanDown ^ 2)) = N3.frac (16398261199182012759854037873027603927000741309097751721398746961123777724839734727343329207079583079384561650357970191969453585429681) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16398261199182012759854037873027603927000741309097751721398746961123777724839734727343329207079583079384561650357970191969453585429681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (16398261199182012759854037873027603927000741309097751721398746961123777724839734727343329207079583079384561650357970191969453585429681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082F00AtanP5 * (q11EdgeS005G032082F00AtanDown ^ 2)) = q11EdgeS005G032082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082F00AtanDown ^ 2) 5 q11EdgeS005G032082F00AtanP5 q11EdgeS005G032082F00AtanP6 q11EdgeS005G032082F00AtanP5_exact hBridge19
def q11EdgeS005G032082F00AtanSeries : QI := ⟨((2525118550868818168663216890471690047963885047621154209463415523138762589836189762412373511255435139130041903344120344284028382584177746776069901020746163060211 : Rat) / (6435 * 2 ^ 520)), ((2525118550890956206577223597786419588863033672613993717784763625676739797176735366968204122522401794803291393453317426984471933462386689330949661118187286921741 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS005G032082F00AtanShifted : QI := ⟨((1596302088328989417357144564968852069408072229206005680350700899236491986397087368065536543030713418115279372218371453598182862275907184350802967278979814127739125798604979587 : Rat) / (613689422607421875 * 2 ^ 520)), ((1596302088331100665176672590957068448350285563367180825595100209407255792978133690958274894514969076648466649607232662774349682969887499770535461642176207347019078509331399293 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS005G032082F00AtanPositive : QI := ⟨((1712465480020398896248037213023702759782490552908808682674582980117403800476823687985811669442157687849630039821032064998540204952931371001907934354768784673478767166689459587 : Rat) / (613689422607421875 * 2 ^ 520)), ((1712465480022510144078097373292824975191471324919526628191239336071311168018032500855399331416345386763154238731951870800340003553092110950112585240901564144907804414934696573 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS005G032082F00AtanValue : QI := ⟨((446935933693 : Rat) / 549755813888), ((223467966847 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_3aea016d05346719 : q11EdgeS005G032082F00AtanSeries.lo = N3.frac (2525118550868818168663216890471690047963885047621154209463415523138762589836189762412373511255435139130041903344120344284028382584177746776069901020746163060211) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G032082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b1c6d761a29a19bb : q11EdgeS005G032082F00AtanSeries.hi = N3.frac (2525118550890956206577223597786419588863033672613993717784763625676739797176735366968204122522401794803291393453317426984471933462386689330949661118187286921741) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G032082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082F00AtanSeries_exact : atser q11EdgeS005G032082F00AtanRatio = q11EdgeS005G032082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G032082F00AtanRatio q11EdgeS005G032082F00AtanDown q11EdgeS005G032082F00AtanUp q11EdgeS005G032082F00AtanH0 q11EdgeS005G032082F00AtanP6 q11EdgeS005G032082F00AtanSeries
    q11EdgeS005G032082F00AtanDown_exact q11EdgeS005G032082F00AtanUp_exact q11EdgeS005G032082F00AtanH0_exact q11EdgeS005G032082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082F00AtanDown = N3.frac (126250512563) (1099511627776) := by simp only [q11EdgeS005G032082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G032082F00AtanUp = N3.frac (31562628141) (274877906944) := by simp only [q11EdgeS005G032082F00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G032082F00AtanH0 = N3.frac (1272640139936210616737658726862261857902621195579008367055308340381811962669782439616419991196160265479160825750985947266859) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d065e63efeff925a
  have hBridge7 : q11EdgeS005G032082F00AtanP6 = N3.frac (16398261199182012759854037873027603927000741309097751721398746961123777724839734727343329207079583079384561650357970191969453585429681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_21c13f64dd1b722e
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (126250512563 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G032082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (126250512563 : Int) * (1272640139936210616737658726862261857902621195579008367055308340381811962669782439616419991196160265479160825750985947266859 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (160671469975194636487051761170930576261730598083077675903998320943212631409745054913269620999595180994238209046172305245051037693049617 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G032082F00AtanDown * q11EdgeS005G032082F00AtanH0) = N3.frac (160671469975194636487051761170930576261730598083077675903998320943212631409745054913269620999595180994238209046172305245051037693049617) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (126250512563 : Int) * (16398261199182012759854037873027603927000741309097751721398746961123777724839734727343329207079583079384561650357970191969453585429681 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2070288881538684147261578510534949308431595225554558769897507379147815572247898486356046363672645732104642826946766929168419021599535334843582403 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G032082F00AtanDown * q11EdgeS005G032082F00AtanP6) = N3.frac (2070288881538684147261578510534949308431595225554558769897507379147815572247898486356046363672645732104642826946766929168419021599535334843582403) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (2070288881538684147261578510534949308431595225554558769897507379147815572247898486356046363672645732104642826946766929168419021599535334843582403 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2070288881538684147261578510534949308431595225554558769897507379147815572247898486356046363672645732104642826946766929168419021599535334843582403 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G032082F00AtanDown * q11EdgeS005G032082F00AtanP6) / (13 : Rat)) = N3.frac (2070288881538684147261578510534949308431595225554558769897507379147815572247898486356046363672645732104642826946766929168419021599535334843582403) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((160671469975194636487051761170930576261730598083077675903998320943212631409745054913269620999595180994238209046172305245051037693049617 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2070288881538684147261578510534949308431595225554558769897507379147815572247898486356046363672645732104642826946766929168419021599535334843582403 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2525118550868818168663216890471690047963885047621154209463415523138762589836189762412373511255435139130041903344120344284028382584177746776069901020746163060211 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G032082F00AtanDown * q11EdgeS005G032082F00AtanH0) - ((q11EdgeS005G032082F00AtanDown * q11EdgeS005G032082F00AtanP6) / (13 : Rat))) = N3.frac (2525118550868818168663216890471690047963885047621154209463415523138762589836189762412373511255435139130041903344120344284028382584177746776069901020746163060211) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((160671469975194636487051761170930576261730598083077675903998320943212631409745054913269620999595180994238209046172305245051037693049617 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2070288881538684147261578510534949308431595225554558769897507379147815572247898486356046363672645732104642826946766929168419021599535334843582403 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2525118550870867754655940187777479010689314647436501488736714536320961122141546099828898930756927625030077822618903940682705681844054481607453441002241309639181 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G032082F00AtanDown * q11EdgeS005G032082F00AtanH0) + ((q11EdgeS005G032082F00AtanDown * q11EdgeS005G032082F00AtanP6) / (13 : Rat))) = N3.frac (2525118550870867754655940187777479010689314647436501488736714536320961122141546099828898930756927625030077822618903940682705681844054481607453441002241309639181) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((31562628141 : Int) * 1099511627776 - (126250512563 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G032082F00AtanUp - q11EdgeS005G032082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((2525118550870867754655940187777479010689314647436501488736714536320961122141546099828898930756927625030077822618903940682705681844054481607453441002241309639181 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2525118550890956206577223597786419588863033672613993717784763625676739797176735366968204122522401794803291393453317426984471933462386689330949661118187286921741 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G032082F00AtanDown * q11EdgeS005G032082F00AtanH0) + ((q11EdgeS005G032082F00AtanDown * q11EdgeS005G032082F00AtanP6) / (13 : Rat))) + (q11EdgeS005G032082F00AtanUp - q11EdgeS005G032082F00AtanDown)) = N3.frac (2525118550890956206577223597786419588863033672613993717784763625676739797176735366968204122522401794803291393453317426984471933462386689330949661118187286921741) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G032082F00AtanSeries.lo = N3.frac (2525118550868818168663216890471690047963885047621154209463415523138762589836189762412373511255435139130041903344120344284028382584177746776069901020746163060211) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3aea016d05346719
  have hBridge52 : q11EdgeS005G032082F00AtanSeries.hi = N3.frac (2525118550890956206577223597786419588863033672613993717784763625676739797176735366968204122522401794803291393453317426984471933462386689330949661118187286921741) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b1c6d761a29a19bb
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (2525118550868818168663216890471690047963885047621154209463415523138762589836189762412373511255435139130041903344120344284028382584177746776069901020746163060211 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (2525118550868818168663216890471690047963885047621154209463415523138762589836189762412373511255435139130041903344120344284028382584177746776069901020746163060211 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G032082F00AtanDown * q11EdgeS005G032082F00AtanH0) - ((q11EdgeS005G032082F00AtanDown * q11EdgeS005G032082F00AtanP6) / (13 : Rat))) = q11EdgeS005G032082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (2525118550890956206577223597786419588863033672613993717784763625676739797176735366968204122522401794803291393453317426984471933462386689330949661118187286921741 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (2525118550890956206577223597786419588863033672613993717784763625676739797176735366968204122522401794803291393453317426984471933462386689330949661118187286921741 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G032082F00AtanDown * q11EdgeS005G032082F00AtanH0) + ((q11EdgeS005G032082F00AtanDown * q11EdgeS005G032082F00AtanP6) / (13 : Rat))) + (q11EdgeS005G032082F00AtanUp - q11EdgeS005G032082F00AtanDown)) = q11EdgeS005G032082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b137143099afd61b : q11EdgeS005G032082F00AtanShifted.lo = N3.frac (1596302088328989417357144564968852069408072229206005680350700899236491986397087368065536543030713418115279372218371453598182862275907184350802967278979814127739125798604979587) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G032082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2f5d57d68da6bf11 : q11EdgeS005G032082F00AtanShifted.hi = N3.frac (1596302088331100665176672590957068448350285563367180825595100209407255792978133690958274894514969076648466649607232662774349682969887499770535461642176207347019078509331399293) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G032082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082F00AtanShifted_exact : atanS q11EdgeS005G032082F00AtanReduced = q11EdgeS005G032082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G032082F00AtanReduced q11EdgeS005G032082F00AtanRatio q11EdgeS005G032082F00AtanIndex q11EdgeS005G032082F00AtanSeries q11EdgeS005G032082F00AtanShifted
    q11EdgeS005G032082F00AtanIndex_exact q11EdgeS005G032082F00AtanRatio_exact q11EdgeS005G032082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G032082F00AtanSeries.lo = N3.frac (2525118550868818168663216890471690047963885047621154209463415523138762589836189762412373511255435139130041903344120344284028382584177746776069901020746163060211) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3aea016d05346719
  have hBridge9 : q11EdgeS005G032082F00AtanSeries.hi = N3.frac (2525118550890956206577223597786419588863033672613993717784763625676739797176735366968204122522401794803291393453317426984471933462386689330949661118187286921741) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b1c6d761a29a19bb
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((643501108793284386802 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (2525118550868818168663216890471690047963885047621154209463415523138762589836189762412373511255435139130041903344120344284028382584177746776069901020746163060211 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (1596302088328989417357144564968852069408072229206005680350700899236491986397087368065536543030713418115279372218371453598182862275907184350802967278979814127739125798604979587 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G032082F00AtanSeries.lo) = N3.frac (1596302088328989417357144564968852069408072229206005680350700899236491986397087368065536543030713418115279372218371453598182862275907184350802967278979814127739125798604979587) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((643501108793284386803 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (2525118550890956206577223597786419588863033672613993717784763625676739797176735366968204122522401794803291393453317426984471933462386689330949661118187286921741 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (1596302088331100665176672590957068448350285563367180825595100209407255792978133690958274894514969076648466649607232662774349682969887499770535461642176207347019078509331399293 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G032082F00AtanSeries.hi) = N3.frac (1596302088331100665176672590957068448350285563367180825595100209407255792978133690958274894514969076648466649607232662774349682969887499770535461642176207347019078509331399293) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G032082F00AtanShifted.lo = N3.frac (1596302088328989417357144564968852069408072229206005680350700899236491986397087368065536543030713418115279372218371453598182862275907184350802967278979814127739125798604979587) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b137143099afd61b
  have hBridge21 : q11EdgeS005G032082F00AtanShifted.hi = N3.frac (1596302088331100665176672590957068448350285563367180825595100209407255792978133690958274894514969076648466649607232662774349682969887499770535461642176207347019078509331399293) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2f5d57d68da6bf11
  have hInt22 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (1596302088328989417357144564968852069408072229206005680350700899236491986397087368065536543030713418115279372218371453598182862275907184350802967278979814127739125798604979587 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (1596302088328989417357144564968852069408072229206005680350700899236491986397087368065536543030713418115279372218371453598182862275907184350802967278979814127739125798604979587 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G032082F00AtanSeries.lo) = q11EdgeS005G032082F00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (1596302088331100665176672590957068448350285563367180825595100209407255792978133690958274894514969076648466649607232662774349682969887499770535461642176207347019078509331399293 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (1596302088331100665176672590957068448350285563367180825595100209407255792978133690958274894514969076648466649607232662774349682969887499770535461642176207347019078509331399293 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G032082F00AtanSeries.hi) = q11EdgeS005G032082F00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G032082F00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_c93ad1cb49a1e14b : q11EdgeS005G032082F00AtanPositive.lo = N3.frac (1712465480020398896248037213023702759782490552908808682674582980117403800476823687985811669442157687849630039821032064998540204952931371001907934354768784673478767166689459587) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G032082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f89f4ec0a2b00e5e : q11EdgeS005G032082F00AtanPositive.hi = N3.frac (1712465480022510144078097373292824975191471324919526628191239336071311168018032500855399331416345386763154238731951870800340003553092110950112585240901564144907804414934696573) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G032082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082F00AtanPositive_exact : atanP q11EdgeS005G032082F00AtanMagnitude = q11EdgeS005G032082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G032082F00AtanMagnitude q11EdgeS005G032082F00AtanReduced q11EdgeS005G032082F00AtanShifted q11EdgeS005G032082F00AtanPositive
    q11EdgeS005G032082F00AtanReduced_exact q11EdgeS005G032082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082F00AtanMagnitude = N3.frac (866484592056729928727) (819971206410000000000) := by simp only [q11EdgeS005G032082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (819971206410000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 819971206410000000000 < (866484592056729928727 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G032082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G032082F00AtanShifted.lo = N3.frac (1596302088328989417357144564968852069408072229206005680350700899236491986397087368065536543030713418115279372218371453598182862275907184350802967278979814127739125798604979587) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b137143099afd61b
  have hBridge24 : q11EdgeS005G032082F00AtanShifted.hi = N3.frac (1596302088331100665176672590957068448350285563367180825595100209407255792978133690958274894514969076648466649607232662774349682969887499770535461642176207347019078509331399293) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2f5d57d68da6bf11
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (1596302088331100665176672590957068448350285563367180825595100209407255792978133690958274894514969076648466649607232662774349682969887499770535461642176207347019078509331399293 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (1712465480020398896248037213023702759782490552908808682674582980117403800476823687985811669442157687849630039821032064998540204952931371001907934354768784673478767166689459587 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G032082F00AtanShifted.hi) = N3.frac (1712465480020398896248037213023702759782490552908808682674582980117403800476823687985811669442157687849630039821032064998540204952931371001907934354768784673478767166689459587) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (1596302088328989417357144564968852069408072229206005680350700899236491986397087368065536543030713418115279372218371453598182862275907184350802967278979814127739125798604979587 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (1712465480022510144078097373292824975191471324919526628191239336071311168018032500855399331416345386763154238731951870800340003553092110950112585240901564144907804414934696573 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G032082F00AtanShifted.lo) = N3.frac (1712465480022510144078097373292824975191471324919526628191239336071311168018032500855399331416345386763154238731951870800340003553092110950112585240901564144907804414934696573) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G032082F00AtanPositive.lo = N3.frac (1712465480020398896248037213023702759782490552908808682674582980117403800476823687985811669442157687849630039821032064998540204952931371001907934354768784673478767166689459587) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c93ad1cb49a1e14b
  have hBridge46 : q11EdgeS005G032082F00AtanPositive.hi = N3.frac (1712465480022510144078097373292824975191471324919526628191239336071311168018032500855399331416345386763154238731951870800340003553092110950112585240901564144907804414934696573) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f89f4ec0a2b00e5e
  have hInt47 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (1712465480020398896248037213023702759782490552908808682674582980117403800476823687985811669442157687849630039821032064998540204952931371001907934354768784673478767166689459587 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (1712465480020398896248037213023702759782490552908808682674582980117403800476823687985811669442157687849630039821032064998540204952931371001907934354768784673478767166689459587 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G032082F00AtanShifted.hi) = q11EdgeS005G032082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (1712465480022510144078097373292824975191471324919526628191239336071311168018032500855399331416345386763154238731951870800340003553092110950112585240901564144907804414934696573 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (1712465480022510144078097373292824975191471324919526628191239336071311168018032500855399331416345386763154238731951870800340003553092110950112585240901564144907804414934696573 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G032082F00AtanShifted.lo) = q11EdgeS005G032082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G032082F00AtanValue_exact : atanI q11EdgeS005G032082F00AtanArgument = q11EdgeS005G032082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G032082F00AtanArgument q11EdgeS005G032082F00AtanMagnitude q11EdgeS005G032082F00AtanPositive q11EdgeS005G032082F00AtanValue
    q11EdgeS005G032082F00AtanMagnitude_exact q11EdgeS005G032082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082F00AtanArgument = N3.frac (866484592056729928727) (819971206410000000000) := by simp only [q11EdgeS005G032082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (819971206410000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 819971206410000000000 ≤ (866484592056729928727 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G032082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G032082F00AtanPositive.lo = N3.frac (1712465480020398896248037213023702759782490552908808682674582980117403800476823687985811669442157687849630039821032064998540204952931371001907934354768784673478767166689459587) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c93ad1cb49a1e14b
  have hBridge10 : q11EdgeS005G032082F00AtanPositive.hi = N3.frac (1712465480022510144078097373292824975191471324919526628191239336071311168018032500855399331416345386763154238731951870800340003553092110950112585240901564144907804414934696573) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f89f4ec0a2b00e5e
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (893871867386 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) ≤ (1712465480020398896248037213023702759782490552908808682674582980117403800476823687985811669442157687849630039821032064998540204952931371001907934354768784673478767166689459587 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 756730863363934826810091140422750897260159020058567851311480976946840738450980107912605911405559150695388726106560478852565334107146659636902466904833928020431235604138688512 rfl
  have hInt13 : (1712465480020398896248037213023702759782490552908808682674582980117403800476823687985811669442157687849630039821032064998540204952931371001907934354768784673478767166689459587 : Int) * 1099511627776 < ((893871867386 : Int)+1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1349695992817232466543396429485809157191250136570144340721017018423021359535427968154778393006160174431206855129524426841865970480130590792914440598929527979568764395861311487 rfl
  have hBridge14 : (rdn q11EdgeS005G032082F00AtanPositive.lo) = N3.frac (893871867386) 1099511627776 := root129_rdn_cert (893871867386 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((893871867388 : Int)-1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) < (1712465480022510144078097373292824975191471324919526628191239336071311168018032500855399331416345386763154238731951870800340003553092110950112585240901564144907804414934696573 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 971645545450762174966612865525949045398378656863166914976141894330587237421479855010396134758618430880635243405180962489835385218995033792738741703248101711087553719878811647 rfl
  have hInt17 : (1712465480022510144078097373292824975191471324919526628191239336071311168018032500855399331416345386763154238731951870800340003553092110950112585240901564144907804414934696573 : Int) * 1099511627776 ≤ (893871867388 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1134781310730405118386874704382611009053030499765545277056356101039274860564928221056988169653100894245960337830903943204595919368282216637078165800515354288912446280121188352 rfl
  have hBridge18 : (rup q11EdgeS005G032082F00AtanPositive.hi) = N3.frac (893871867388) 1099511627776 := root129_rup_cert (893871867388 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G032082F00AtanValue.lo = N3.frac (446935933693) (549755813888) := by simp only [q11EdgeS005G032082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G032082F00AtanValue.hi = N3.frac (223467966847) (274877906944) := by simp only [q11EdgeS005G032082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (893871867386 : Int) * 549755813888 = (446935933693 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G032082F00AtanPositive.lo) = q11EdgeS005G032082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (893871867388 : Int) * 274877906944 = (223467966847 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G032082F00AtanPositive.hi) = q11EdgeS005G032082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G032082F00 : EV := ⟨⟨((-355397492011 : Rat) / 1099511627776), ((-355397491949 : Rat) / 1099511627776)⟩, ⟨((-1125056339619 : Rat) / 2199023255552), ((-562528169673 : Rat) / 1099511627776)⟩, ⟨((446935933693 : Rat) / 549755813888), ((223467966847 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS005G032082F00AtU_exact : edge q11EdgeS005G032082F00U q11EdgeS005G032082Y = q11EdgeS005G032082F00 := by
  refine q11Edge082_exact q11EdgeS005G032082F00U q11EdgeS005G032082Y q11EdgeS005G032082F00LogArgument q11EdgeS005G032082F00AtanArgument q11EdgeS005G032082F00LogValue q11EdgeS005G032082F00AtanValue q11EdgeS005G032082F00
    q11EdgeS005G032082F00LogArgument_exact q11EdgeS005G032082F00AtanArgument_exact q11EdgeS005G032082F00LogValue_exact q11EdgeS005G032082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082F00U = N3.frac (2599453776170189786181) (5969507650572297845000) := by simp only [q11EdgeS005G032082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 5969507650572297845000 ≤ (2599453776170189786181 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G032082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (5213543799626461 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 5213543799626461 ≤ (2148396174000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G032082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G032082F00LogValue.lo = N3.frac (-1125056339619) (1099511627776) := by simp only [q11EdgeS005G032082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G032082F00LogValue.hi = N3.frac (-562528169673) (549755813888) := by simp only [q11EdgeS005G032082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-1125056339619 : Int) * (2199023255552 : Int) = (-1125056339619 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082F00LogValue.lo) = N3.frac (-1125056339619) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-562528169673 : Int) * (1099511627776 : Int) = (-562528169673 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082F00LogValue.hi) = N3.frac (-562528169673) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G032082F00AtanValue.lo = N3.frac (446935933693) (549755813888) := by simp only [q11EdgeS005G032082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G032082F00AtanValue.hi = N3.frac (223467966847) (274877906944) := by simp only [q11EdgeS005G032082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-1125056339619 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-3324079595171 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082F00LogValue.lo) - (1 : Rat)) = N3.frac (-3324079595171) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (13127086147804065243057293885440000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2599453776170189786181 : Int) * (-3324079595171 : Int) * (13127086147804065243057293885440000 : Int) = (-8640791255957531711246777530131951 : Int) * 5969507650572297845000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G032082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082F00LogValue.lo) - (1 : Rat))) = N3.frac (-8640791255957531711246777530131951) (13127086147804065243057293885440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (5213543799626461 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (22392000115659227011219456 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (2148396174000000 : Int) * (446935933693 : Int) * (22392000115659227011219456 : Int) = (7501526952884053832671875 : Int) * 5213543799626461 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G032082Y * q11EdgeS005G032082F00AtanValue.lo) = N3.frac (7501526952884053832671875) (22392000115659227011219456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (13127086147804065243057293885440000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (22392000115659227011219456 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (13127086147804065243057293885440000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-8640791255957531711246777530131951 : Int) * 22392000115659227011219456 + (7501526952884053832671875 : Int) * 13127086147804065243057293885440000) * (13127086147804065243057293885440000 : Int) = (-4243096095098783992381217530131951 : Int) * 13127086147804065243057293885440000 * 22392000115659227011219456 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G032082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G032082Y * q11EdgeS005G032082F00AtanValue.lo)) = N3.frac (-4243096095098783992381217530131951) (13127086147804065243057293885440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-562528169673 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1662039797449 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082F00LogValue.hi) - (1 : Rat)) = N3.frac (-1662039797449) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (6563543073902032621528646942720000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (2599453776170189786181 : Int) * (-1662039797449 : Int) * (6563543073902032621528646942720000 : Int) = (-4320395627623940415176157859252269 : Int) * 5969507650572297845000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G032082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082F00LogValue.hi) - (1 : Rat))) = N3.frac (-4320395627623940415176157859252269) (6563543073902032621528646942720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (5213543799626461 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (11196000057829613505609728 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (2148396174000000 : Int) * (223467966847 : Int) * (11196000057829613505609728 : Int) = (3750763476450419088890625 : Int) * 5213543799626461 * 274877906944 := by decide +kernel
  have hBridge72 : (q11EdgeS005G032082Y * q11EdgeS005G032082F00AtanValue.hi) = N3.frac (3750763476450419088890625) (11196000057829613505609728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (6563543073902032621528646942720000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (11196000057829613505609728 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (6563543073902032621528646942720000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-4320395627623940415176157859252269 : Int) * 11196000057829613505609728 + (3750763476450419088890625 : Int) * 6563543073902032621528646942720000) * (6563543073902032621528646942720000 : Int) = (-2121548047189646728504917859252269 : Int) * 6563543073902032621528646942720000 * 11196000057829613505609728 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G032082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G032082Y * q11EdgeS005G032082F00AtanValue.hi)) = N3.frac (-2121548047189646728504917859252269) (6563543073902032621528646942720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (13127086147804065243057293885440000 : Nat) := by decide +kernel
  have hInt79 : (-355397492011 : Int) * 13127086147804065243057293885440000 ≤ (-4243096095098783992381217530131951 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-4243096095098783992381217530131951 : Int) * 1099511627776 < ((-355397492011 : Int)+1) * 13127086147804065243057293885440000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G032082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G032082Y * q11EdgeS005G032082F00AtanValue.lo))) = N3.frac (-355397492011) 1099511627776 := root129_rdn_cert (-355397492011 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (6563543073902032621528646942720000 : Nat) := by decide +kernel
  have hInt83 : ((-355397491949 : Int)-1) * 6563543073902032621528646942720000 < (-2121548047189646728504917859252269 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-2121548047189646728504917859252269 : Int) * 1099511627776 ≤ (-355397491949 : Int) * 6563543073902032621528646942720000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G032082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G032082Y * q11EdgeS005G032082F00AtanValue.hi))) = N3.frac (-355397491949) 1099511627776 := root129_rup_cert (-355397491949 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G032082F00.g.lo = N3.frac (-355397492011) (1099511627776) := by simp only [q11EdgeS005G032082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-355397492011 : Int) * 1099511627776 = (-355397492011 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G032082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G032082Y * q11EdgeS005G032082F00AtanValue.lo))) = q11EdgeS005G032082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G032082F00.g.hi = N3.frac (-355397491949) (1099511627776) := by simp only [q11EdgeS005G032082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-355397491949 : Int) * 1099511627776 = (-355397491949 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G032082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G032082Y * q11EdgeS005G032082F00AtanValue.hi))) = q11EdgeS005G032082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G032082F00.l.lo = N3.frac (-1125056339619) (2199023255552) := by simp only [q11EdgeS005G032082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-1125056339619 : Int) * 2199023255552 = (-1125056339619 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082F00LogValue.lo) = q11EdgeS005G032082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G032082F00.l.hi = N3.frac (-562528169673) (1099511627776) := by simp only [q11EdgeS005G032082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-562528169673 : Int) * 1099511627776 = (-562528169673 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082F00LogValue.hi) = q11EdgeS005G032082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G032082F00.a.lo = N3.frac (446935933693) (549755813888) := by simp only [q11EdgeS005G032082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (446935933693 : Int) * 549755813888 = (446935933693 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G032082F00AtanValue.lo = q11EdgeS005G032082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G032082F00.a.hi = N3.frac (223467966847) (274877906944) := by simp only [q11EdgeS005G032082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (223467966847 : Int) * 274877906944 = (223467966847 : Int) * 274877906944 := by decide +kernel
  have hBridge115 : q11EdgeS005G032082F00AtanValue.hi = q11EdgeS005G032082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G032082F00_exact : edge (q11EdgeS005G032082X + frequencyEdge 0) q11EdgeS005G032082Y = q11EdgeS005G032082F00 := by
  rw [q11EdgeS005G032082F00U_exact]
  exact q11EdgeS005G032082F00AtU_exact

end Li2Lean.P0.Q11Data
end
