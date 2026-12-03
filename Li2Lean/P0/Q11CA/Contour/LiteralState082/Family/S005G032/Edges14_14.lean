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

def q11EdgeS005G032082E0U : Rat := ((-385300049115959136319 : Rat) / 5969507650572297845000)
def q11EdgeS005G032082E0LogArgument : Rat := ((6199631141921997948617763280557848424869761 : Rat) / 35635021590241195227939553323391644025000000)
def q11EdgeS005G032082E0AtanArgument : Rat := ((-385300049115959136319 : Rat) / 2459913619230000000000)
theorem q11EdgeS005G032082E0U_exact : q11EdgeS005G032082X = q11EdgeS005G032082E0U := by
  have hBridge1 : q11EdgeS005G032082X = N3.frac (-385300049115959136319) (5969507650572297845000) := by simp only [q11EdgeS005G032082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082E0U = N3.frac (-385300049115959136319) (5969507650572297845000) := by simp only [q11EdgeS005G032082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-385300049115959136319 : Int) * 5969507650572297845000 = (-385300049115959136319 : Int) * 5969507650572297845000 := by decide +kernel
  have hBridge6 : q11EdgeS005G032082X = q11EdgeS005G032082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS005G032082E0LogArgument_exact : q11EdgeS005G032082E0U ^ 2 + q11EdgeS005G032082Y ^ 2 = q11EdgeS005G032082E0LogArgument := by
  have hBridge1 : q11EdgeS005G032082E0U = N3.frac (-385300049115959136319) (5969507650572297845000) := by simp only [q11EdgeS005G032082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (35635021590241195227939553323391644025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-385300049115959136319 : Int) * (-385300049115959136319 : Int) * (35635021590241195227939553323391644025000000 : Int) = (148456127848760522824863280557848424869761 : Int) * 5969507650572297845000 * 5969507650572297845000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082E0U * q11EdgeS005G032082E0U) = N3.frac (148456127848760522824863280557848424869761) (35635021590241195227939553323391644025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082E0U ^ 2) = (q11EdgeS005G032082E0U * q11EdgeS005G032082E0U) := pow_two q11EdgeS005G032082E0U
  have hBridge8 : (q11EdgeS005G032082E0U ^ 2) = N3.frac (148456127848760522824863280557848424869761) (35635021590241195227939553323391644025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((148456127848760522824863280557848424869761 : Int) * 27181038950623516125123131384521 + (4615606120457838276000000000000 : Int) * 35635021590241195227939553323391644025000000) * (35635021590241195227939553323391644025000000 : Int) = (6199631141921997948617763280557848424869761 : Int) * 35635021590241195227939553323391644025000000 * 27181038950623516125123131384521 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G032082E0U ^ 2) + (q11EdgeS005G032082Y ^ 2)) = N3.frac (6199631141921997948617763280557848424869761) (35635021590241195227939553323391644025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G032082E0LogArgument = N3.frac (6199631141921997948617763280557848424869761) (35635021590241195227939553323391644025000000) := by simp only [q11EdgeS005G032082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (35635021590241195227939553323391644025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (35635021590241195227939553323391644025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (6199631141921997948617763280557848424869761 : Int) * 35635021590241195227939553323391644025000000 = (6199631141921997948617763280557848424869761 : Int) * 35635021590241195227939553323391644025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G032082E0U ^ 2) + (q11EdgeS005G032082Y ^ 2)) = q11EdgeS005G032082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G032082E0AtanArgument_exact : q11EdgeS005G032082E0U / q11EdgeS005G032082Y = q11EdgeS005G032082E0AtanArgument := by
  have hBridge1 : q11EdgeS005G032082E0U = N3.frac (-385300049115959136319) (5969507650572297845000) := by simp only [q11EdgeS005G032082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082Y = N3.frac (2148396174000000) (5213543799626461) := by simp only [q11EdgeS005G032082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5213543799626461 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2459913619230000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2148396174000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-385300049115959136319 : Int) * 5213543799626461 * (2459913619230000000000 : Int) = (-385300049115959136319 : Int) * 5969507650572297845000 * (2148396174000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082E0U / q11EdgeS005G032082Y) = N3.frac (-385300049115959136319) (2459913619230000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G032082E0AtanArgument = N3.frac (-385300049115959136319) (2459913619230000000000) := by simp only [q11EdgeS005G032082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (2459913619230000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2459913619230000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-385300049115959136319 : Int) * 2459913619230000000000 = (-385300049115959136319 : Int) * 2459913619230000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G032082E0U / q11EdgeS005G032082Y) = q11EdgeS005G032082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G032082E0LogK : Int := -2
def q11EdgeS005G032082E0LogDown : Rat := ((382576814845 : Rat) / 549755813888)
def q11EdgeS005G032082E0LogUp : Rat := ((765153629691 : Rat) / 1099511627776)
def q11EdgeS005G032082E0LogY : Rat := ((-167178999043 : Rat) / 932332628733)
theorem q11EdgeS005G032082E0LogK_exact : logRed q11EdgeS005G032082E0LogArgument = q11EdgeS005G032082E0LogK := by
  have hBridge1 : q11EdgeS005G032082E0LogArgument = N3.frac (6199631141921997948617763280557848424869761) (35635021590241195227939553323391644025000000) := by simp only [q11EdgeS005G032082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (35635021590241195227939553323391644025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (15112958160010965059482812011841210966571841 : Int) * 6199631141921997948617763280557848424869761 + (-2629288881391526171774731129593756689532523 : Int) * 35635021590241195227939553323391644025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G032082E0LogArgument.num = (6199631141921997948617763280557848424869761 : Int) ∧ q11EdgeS005G032082E0LogArgument.den = (35635021590241195227939553323391644025000000 : Nat) := N3.canonical hInt2 (15112958160010965059482812011841210966571841) (-2629288881391526171774731129593756689532523) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 6199631141921997948617763280557848424869761 := by decide +kernel
  have hInt6 : (6199631141921997948617763280557848424869761 : Nat) < 2 ^ (142 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 6199631141921997948617763280557848424869761 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 35635021590241195227939553323391644025000000 := by decide +kernel
  have hInt9 : (35635021590241195227939553323391644025000000 : Nat) < 2 ^ (144 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 35635021590241195227939553323391644025000000 = 144 := N3.log2 hInt8 hInt9
  have hInt11 : (-2 : Int) < 0 := by decide +kernel
  have hInt12 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge13 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge13]
  have hBridge16 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge15
  have hBridge17 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge16.trans hBridge14
  have hInt18 : (35635021590241195227939553323391644025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8908755397560298806984888330847911006250000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (6199631141921997948617763280557848424869761 : Int) * 4 * (8908755397560298806984888330847911006250000 : Int) = (6199631141921997948617763280557848424869761 : Int) * 35635021590241195227939553323391644025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G032082E0LogArgument / pow2z (-2 : Int)) = N3.frac (6199631141921997948617763280557848424869761) (8908755397560298806984888330847911006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (8908755397560298806984888330847911006250000 : Int) := by decide +kernel
  have hInt41 : 0 < (3 : Int) := by decide +kernel
  have hInt42 : (6199631141921997948617763280557848424869761 : Int) * 3 ≤ (4 : Int) * 8908755397560298806984888330847911006250000 := by decide +kernel
  have hBridge43 : (q11EdgeS005G032082E0LogArgument / pow2z (-2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : 0 < (8908755397560298806984888330847911006250000 : Int) := by decide +kernel
  have hInt46 : (2 : Int) * 8908755397560298806984888330847911006250000 ≤ (6199631141921997948617763280557848424869761 : Int) * 3 := by decide +kernel
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G032082E0LogArgument / pow2z (-2 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (142 : Int) - 144 = -2 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G032082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G032082E0LogArgument.den : Int) = -2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 6199631141921997948617763280557848424869761 : Int) - (Nat.log2 35635021590241195227939553323391644025000000 : Int)) = -2
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS005G032082E0LogArgument (-2) he hBridge43 hBridge47
theorem q11EdgeS005G032082E0LogDown_exact : rdn (q11EdgeS005G032082E0LogArgument / pow2z q11EdgeS005G032082E0LogK) = q11EdgeS005G032082E0LogDown := by
  have hInt1 : (-2 : Int) < 0 := by decide +kernel
  have hInt2 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS005G032082E0LogK = pow2z (-2 : Int) := by simp only [q11EdgeS005G032082E0LogK]
  have hBridge9 : pow2z q11EdgeS005G032082E0LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G032082E0LogArgument = N3.frac (6199631141921997948617763280557848424869761) (35635021590241195227939553323391644025000000) := by simp only [q11EdgeS005G032082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (35635021590241195227939553323391644025000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8908755397560298806984888330847911006250000 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (6199631141921997948617763280557848424869761 : Int) * 4 * (8908755397560298806984888330847911006250000 : Int) = (6199631141921997948617763280557848424869761 : Int) * 35635021590241195227939553323391644025000000 * (1 : Int) := by decide +kernel
  have hBridge16 : (q11EdgeS005G032082E0LogArgument / pow2z q11EdgeS005G032082E0LogK) = N3.frac (6199631141921997948617763280557848424869761) (8908755397560298806984888330847911006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (8908755397560298806984888330847911006250000 : Nat) := by decide +kernel
  have hInt18 : (765153629690 : Int) * 8908755397560298806984888330847911006250000 ≤ (6199631141921997948617763280557848424869761 : Int) * 1099511627776 := by decide +kernel
  have hInt19 : (6199631141921997948617763280557848424869761 : Int) * 1099511627776 < ((765153629690 : Int)+1) * 8908755397560298806984888330847911006250000 := by decide +kernel
  have hBridge20 : (rdn (q11EdgeS005G032082E0LogArgument / pow2z q11EdgeS005G032082E0LogK)) = N3.frac (765153629690) 1099511627776 := root129_rdn_cert (765153629690 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G032082E0LogDown = N3.frac (382576814845) (549755813888) := by simp only [q11EdgeS005G032082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (765153629690 : Int) * 549755813888 = (382576814845 : Int) * 1099511627776 := by decide +kernel
  have hBridge25 : (rdn (q11EdgeS005G032082E0LogArgument / pow2z q11EdgeS005G032082E0LogK)) = q11EdgeS005G032082E0LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS005G032082E0LogUp_exact : rup (q11EdgeS005G032082E0LogArgument / pow2z q11EdgeS005G032082E0LogK) = q11EdgeS005G032082E0LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge8 : ((1 : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-2 : Int) < 0 := by decide +kernel
  have hInt10 : (-(-2 : Int)).toNat = 2 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 2 = 4 := by decide +kernel
  have hBridge12 : (2 : Rat) ^ 2 = 4 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-2 : Int) = ((1 : Rat) / (4 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS005G032082E0LogK = pow2z (-2 : Int) := by simp only [q11EdgeS005G032082E0LogK]
  have hBridge16 : pow2z q11EdgeS005G032082E0LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS005G032082E0LogArgument = N3.frac (6199631141921997948617763280557848424869761) (35635021590241195227939553323391644025000000) := by simp only [q11EdgeS005G032082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (35635021590241195227939553323391644025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8908755397560298806984888330847911006250000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (6199631141921997948617763280557848424869761 : Int) * 4 * (8908755397560298806984888330847911006250000 : Int) = (6199631141921997948617763280557848424869761 : Int) * 35635021590241195227939553323391644025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G032082E0LogArgument / pow2z q11EdgeS005G032082E0LogK) = N3.frac (6199631141921997948617763280557848424869761) (8908755397560298806984888330847911006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (8908755397560298806984888330847911006250000 : Nat) := by decide +kernel
  have hInt25 : ((765153629691 : Int)-1) * 8908755397560298806984888330847911006250000 < (6199631141921997948617763280557848424869761 : Int) * 1099511627776 := by decide +kernel
  have hInt26 : (6199631141921997948617763280557848424869761 : Int) * 1099511627776 ≤ (765153629691 : Int) * 8908755397560298806984888330847911006250000 := by decide +kernel
  have hBridge27 : (rup (q11EdgeS005G032082E0LogArgument / pow2z q11EdgeS005G032082E0LogK)) = N3.frac (765153629691) 1099511627776 := root129_rup_cert (765153629691 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS005G032082E0LogUp = N3.frac (765153629691) (1099511627776) := by simp only [q11EdgeS005G032082E0LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt29 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (765153629691 : Int) * 1099511627776 = (765153629691 : Int) * 1099511627776 := by decide +kernel
  have hBridge32 : (rup (q11EdgeS005G032082E0LogArgument / pow2z q11EdgeS005G032082E0LogK)) = q11EdgeS005G032082E0LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS005G032082E0LogY_exact : logCoordinate q11EdgeS005G032082E0LogDown = q11EdgeS005G032082E0LogY := by
  have hBridge1 : q11EdgeS005G032082E0LogDown = N3.frac (382576814845) (549755813888) := by simp only [q11EdgeS005G032082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((382576814845 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-167178999043 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G032082E0LogDown - (1 : Rat)) = N3.frac (-167178999043) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((382576814845 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (932332628733 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G032082E0LogDown + (1 : Rat)) = N3.frac (932332628733) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (932332628733 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (932332628733 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-167178999043 : Int) * 549755813888 * (932332628733 : Int) = (-167178999043 : Int) * 549755813888 * (932332628733 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G032082E0LogDown - (1 : Rat)) / (q11EdgeS005G032082E0LogDown + (1 : Rat))) = N3.frac (-167178999043) (932332628733) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G032082E0LogDown = ((q11EdgeS005G032082E0LogDown - (1 : Rat)) / (q11EdgeS005G032082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G032082E0LogDown = N3.frac (-167178999043) (932332628733) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G032082E0LogY = N3.frac (-167178999043) (932332628733) := by simp only [q11EdgeS005G032082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (932332628733 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (932332628733 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-167178999043 : Int) * 932332628733 = (-167178999043 : Int) * 932332628733 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G032082E0LogDown = q11EdgeS005G032082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G032082E0LogH0 : Rat := ((3065842218662345616267328874559168243341675069577853112598011926947298757061568152997420077806453446913868120604242932756 : Rat) / 3032696949645323229290359839473234764041104695635045046921415040249505190948502916339525267081578370565170262715544488855)
def q11EdgeS005G032082E0LogH1 : Rat := ((1185927410163575914025543764923537769435553695414595743158720056693329390085620825147692178977749 : Rat) / 3488889763973833654133944661669534966102594747084012207214739213860969829758832456265558337217695)
def q11EdgeS005G032082E0LogH2 : Rat := ((821650337229140455791172869938876847854744480899371144998538436809888416 : Rat) / 4013705288484218884380697426048707666754394762725852060069010706815121255)
def q11EdgeS005G032082E0LogH3 : Rat := ((947195391571281975306516508623421063018841646319 : Rat) / 6464452512320137763231277203917195750982907449013)
def q11EdgeS005G032082E0LogH4 : Rat := ((121150923408533589423220 : Rat) / 1062409492955782909893131)
def q11EdgeS005G032082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G032082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G032082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G032082E0LogP1 : Rat := ((27948817721019394915849 : Rat) / 869244130600186017185289)
def q11EdgeS005G032082E0LogP2 : Rat := ((781136412002767763776556046083018789791390801 : Rat) / 755585358582873245053006426431880022842158013521)
def q11EdgeS005G032082E0LogP3 : Rat := ((21831839194316462852263134979448304404250409427721074365850067705049 : Rat) / 656788138115599453807750487898879436377991870264230337102201752024292569)
def q11EdgeS005G032082E0LogP4 : Rat := ((610174094156557746131372779624714718959047518943362404650203655989092825475819377907421601 : Rat) / 570909234104809143403736399182287539907697322250111088453320962268158699415081674661636818817441)
def q11EdgeS005G032082E0LogP5 : Rat := ((17053644535669757958645736977349981547171832534500172781919883494002246329561161486466093899665829292663959854249 : Rat) / 496259500851052892065695246459256597752180768376643734950777006586282667609755022673740498249712824274300588444361825449)
def q11EdgeS005G032082E0LogP6 : Rat := ((476629202606492501839066832428126271975297401083411873440834059439806675798472253970065074696759035356543127480819045040937273660092401 : Rat) / 431370658369355744053782139552043353386029504317328919884119933413948030984018966079365339849879045218442610936011773503766496225351904908619761)
theorem q11EdgeS005G032082E0LogH6_exact : hsum (q11EdgeS005G032082E0LogY ^ 2) 6 0 = q11EdgeS005G032082E0LogH6 := by
  have hBridge1 : q11EdgeS005G032082E0LogY = N3.frac (-167178999043) (932332628733) := by simp only [q11EdgeS005G032082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (932332628733 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (932332628733 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (869244130600186017185289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-167178999043 : Int) * (-167178999043 : Int) * (869244130600186017185289 : Int) = (27948817721019394915849 : Int) * 932332628733 * 932332628733 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082E0LogY * q11EdgeS005G032082E0LogY) = N3.frac (27948817721019394915849) (869244130600186017185289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082E0LogY ^ 2) = (q11EdgeS005G032082E0LogY * q11EdgeS005G032082E0LogY) := pow_two q11EdgeS005G032082E0LogY
  have hBridge8 : (q11EdgeS005G032082E0LogY ^ 2) = N3.frac (27948817721019394915849) (869244130600186017185289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082E0LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G032082E0LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G032082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G032082E0LogH5_exact : hsum (q11EdgeS005G032082E0LogY ^ 2) 5 1 = q11EdgeS005G032082E0LogH5 := by
  have hBridge1 : q11EdgeS005G032082E0LogY = N3.frac (-167178999043) (932332628733) := by simp only [q11EdgeS005G032082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (932332628733 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (932332628733 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (869244130600186017185289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-167178999043 : Int) * (-167178999043 : Int) * (869244130600186017185289 : Int) = (27948817721019394915849 : Int) * 932332628733 * 932332628733 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082E0LogY * q11EdgeS005G032082E0LogY) = N3.frac (27948817721019394915849) (869244130600186017185289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082E0LogY ^ 2) = (q11EdgeS005G032082E0LogY * q11EdgeS005G032082E0LogY) := pow_two q11EdgeS005G032082E0LogY
  have hBridge8 : (q11EdgeS005G032082E0LogY ^ 2) = N3.frac (27948817721019394915849) (869244130600186017185289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082E0LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G032082E0LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G032082E0LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G032082E0LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (869244130600186017185289 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (27948817721019394915849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 869244130600186017185289 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G032082E0LogY ^ 2) * q11EdgeS005G032082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G032082E0LogY ^ 2) * q11EdgeS005G032082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G032082E0LogY ^ 2) * q11EdgeS005G032082E0LogH6)) = q11EdgeS005G032082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G032082E0LogY ^ 2) 5 0 q11EdgeS005G032082E0LogH6 q11EdgeS005G032082E0LogH5 q11EdgeS005G032082E0LogH6_exact hBridge32
theorem q11EdgeS005G032082E0LogH4_exact : hsum (q11EdgeS005G032082E0LogY ^ 2) 4 2 = q11EdgeS005G032082E0LogH4 := by
  have hBridge1 : q11EdgeS005G032082E0LogY = N3.frac (-167178999043) (932332628733) := by simp only [q11EdgeS005G032082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (932332628733 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (932332628733 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (869244130600186017185289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-167178999043 : Int) * (-167178999043 : Int) * (869244130600186017185289 : Int) = (27948817721019394915849 : Int) * 932332628733 * 932332628733 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082E0LogY * q11EdgeS005G032082E0LogY) = N3.frac (27948817721019394915849) (869244130600186017185289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082E0LogY ^ 2) = (q11EdgeS005G032082E0LogY * q11EdgeS005G032082E0LogY) := pow_two q11EdgeS005G032082E0LogY
  have hBridge8 : (q11EdgeS005G032082E0LogY ^ 2) = N3.frac (27948817721019394915849) (869244130600186017185289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082E0LogH4 = N3.frac (121150923408533589423220) (1062409492955782909893131) := by simp only [q11EdgeS005G032082E0LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G032082E0LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G032082E0LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (869244130600186017185289 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9561685436602046189038179 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (27948817721019394915849 : Int) * (1 : Int) * (9561685436602046189038179 : Int) = (27948817721019394915849 : Int) * 869244130600186017185289 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G032082E0LogY ^ 2) * q11EdgeS005G032082E0LogH5) = N3.frac (27948817721019394915849) (9561685436602046189038179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9561685436602046189038179 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1062409492955782909893131 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 9561685436602046189038179 + (27948817721019394915849 : Int) * 9) * (1062409492955782909893131 : Int) = (121150923408533589423220 : Int) * 9 * 9561685436602046189038179 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G032082E0LogY ^ 2) * q11EdgeS005G032082E0LogH5)) = N3.frac (121150923408533589423220) (1062409492955782909893131) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1062409492955782909893131 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1062409492955782909893131 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (121150923408533589423220 : Int) * 1062409492955782909893131 = (121150923408533589423220 : Int) * 1062409492955782909893131 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G032082E0LogY ^ 2) * q11EdgeS005G032082E0LogH5)) = q11EdgeS005G032082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G032082E0LogY ^ 2) 4 1 q11EdgeS005G032082E0LogH5 q11EdgeS005G032082E0LogH4 q11EdgeS005G032082E0LogH5_exact hBridge32
theorem q11EdgeS005G032082E0LogH3_exact : hsum (q11EdgeS005G032082E0LogY ^ 2) 3 3 = q11EdgeS005G032082E0LogH3 := by
  have hBridge1 : q11EdgeS005G032082E0LogY = N3.frac (-167178999043) (932332628733) := by simp only [q11EdgeS005G032082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (932332628733 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (932332628733 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (869244130600186017185289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-167178999043 : Int) * (-167178999043 : Int) * (869244130600186017185289 : Int) = (27948817721019394915849 : Int) * 932332628733 * 932332628733 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082E0LogY * q11EdgeS005G032082E0LogY) = N3.frac (27948817721019394915849) (869244130600186017185289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082E0LogY ^ 2) = (q11EdgeS005G032082E0LogY * q11EdgeS005G032082E0LogY) := pow_two q11EdgeS005G032082E0LogY
  have hBridge8 : (q11EdgeS005G032082E0LogY ^ 2) = N3.frac (27948817721019394915849) (869244130600186017185289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082E0LogH3 = N3.frac (947195391571281975306516508623421063018841646319) (6464452512320137763231277203917195750982907449013) := by simp only [q11EdgeS005G032082E0LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G032082E0LogH4 = N3.frac (121150923408533589423220) (1062409492955782909893131) := by simp only [q11EdgeS005G032082E0LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (869244130600186017185289 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1062409492955782909893131 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (923493216045733966175896743416742250140415349859 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (27948817721019394915849 : Int) * (121150923408533589423220 : Int) * (923493216045733966175896743416742250140415349859 : Int) = (3386025075078287018659966458096973268346613780 : Int) * 869244130600186017185289 * 1062409492955782909893131 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G032082E0LogY ^ 2) * q11EdgeS005G032082E0LogH4) = N3.frac (3386025075078287018659966458096973268346613780) (923493216045733966175896743416742250140415349859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (923493216045733966175896743416742250140415349859 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (6464452512320137763231277203917195750982907449013 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 923493216045733966175896743416742250140415349859 + (3386025075078287018659966458096973268346613780 : Int) * 7) * (6464452512320137763231277203917195750982907449013 : Int) = (947195391571281975306516508623421063018841646319 : Int) * 7 * 923493216045733966175896743416742250140415349859 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G032082E0LogY ^ 2) * q11EdgeS005G032082E0LogH4)) = N3.frac (947195391571281975306516508623421063018841646319) (6464452512320137763231277203917195750982907449013) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6464452512320137763231277203917195750982907449013 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6464452512320137763231277203917195750982907449013 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (947195391571281975306516508623421063018841646319 : Int) * 6464452512320137763231277203917195750982907449013 = (947195391571281975306516508623421063018841646319 : Int) * 6464452512320137763231277203917195750982907449013 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G032082E0LogY ^ 2) * q11EdgeS005G032082E0LogH4)) = q11EdgeS005G032082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G032082E0LogY ^ 2) 3 2 q11EdgeS005G032082E0LogH4 q11EdgeS005G032082E0LogH3 q11EdgeS005G032082E0LogH4_exact hBridge32
theorem q11EdgeS005G032082E0LogH2_exact : hsum (q11EdgeS005G032082E0LogY ^ 2) 2 4 = q11EdgeS005G032082E0LogH2 := by
  have hBridge1 : q11EdgeS005G032082E0LogY = N3.frac (-167178999043) (932332628733) := by simp only [q11EdgeS005G032082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (932332628733 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (932332628733 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (869244130600186017185289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-167178999043 : Int) * (-167178999043 : Int) * (869244130600186017185289 : Int) = (27948817721019394915849 : Int) * 932332628733 * 932332628733 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082E0LogY * q11EdgeS005G032082E0LogY) = N3.frac (27948817721019394915849) (869244130600186017185289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082E0LogY ^ 2) = (q11EdgeS005G032082E0LogY * q11EdgeS005G032082E0LogY) := pow_two q11EdgeS005G032082E0LogY
  have hBridge8 : (q11EdgeS005G032082E0LogY ^ 2) = N3.frac (27948817721019394915849) (869244130600186017185289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082E0LogH2 = N3.frac (821650337229140455791172869938876847854744480899371144998538436809888416) (4013705288484218884380697426048707666754394762725852060069010706815121255) := by simp only [q11EdgeS005G032082E0LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G032082E0LogH3 = N3.frac (947195391571281975306516508623421063018841646319) (6464452512320137763231277203917195750982907449013) := by simp only [q11EdgeS005G032082E0LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (869244130600186017185289 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (6464452512320137763231277203917195750982907449013 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (802741057696843776876139485209741533350878952545170412013802141363024251 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (27948817721019394915849 : Int) * (947195391571281975306516508623421063018841646319 : Int) * (802741057696843776876139485209741533350878952545170412013802141363024251 : Int) = (3781855906459335783006676945827062900773105670840146596947259089372833 : Int) * 869244130600186017185289 * 6464452512320137763231277203917195750982907449013 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G032082E0LogY ^ 2) * q11EdgeS005G032082E0LogH3) = N3.frac (3781855906459335783006676945827062900773105670840146596947259089372833) (802741057696843776876139485209741533350878952545170412013802141363024251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (802741057696843776876139485209741533350878952545170412013802141363024251 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (4013705288484218884380697426048707666754394762725852060069010706815121255 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 802741057696843776876139485209741533350878952545170412013802141363024251 + (3781855906459335783006676945827062900773105670840146596947259089372833 : Int) * 5) * (4013705288484218884380697426048707666754394762725852060069010706815121255 : Int) = (821650337229140455791172869938876847854744480899371144998538436809888416 : Int) * 5 * 802741057696843776876139485209741533350878952545170412013802141363024251 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G032082E0LogY ^ 2) * q11EdgeS005G032082E0LogH3)) = N3.frac (821650337229140455791172869938876847854744480899371144998538436809888416) (4013705288484218884380697426048707666754394762725852060069010706815121255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4013705288484218884380697426048707666754394762725852060069010706815121255 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4013705288484218884380697426048707666754394762725852060069010706815121255 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (821650337229140455791172869938876847854744480899371144998538436809888416 : Int) * 4013705288484218884380697426048707666754394762725852060069010706815121255 = (821650337229140455791172869938876847854744480899371144998538436809888416 : Int) * 4013705288484218884380697426048707666754394762725852060069010706815121255 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G032082E0LogY ^ 2) * q11EdgeS005G032082E0LogH3)) = q11EdgeS005G032082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G032082E0LogY ^ 2) 2 3 q11EdgeS005G032082E0LogH3 q11EdgeS005G032082E0LogH2 q11EdgeS005G032082E0LogH3_exact hBridge32
theorem q11EdgeS005G032082E0LogH1_exact : hsum (q11EdgeS005G032082E0LogY ^ 2) 1 5 = q11EdgeS005G032082E0LogH1 := by
  have hBridge1 : q11EdgeS005G032082E0LogY = N3.frac (-167178999043) (932332628733) := by simp only [q11EdgeS005G032082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (932332628733 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (932332628733 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (869244130600186017185289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-167178999043 : Int) * (-167178999043 : Int) * (869244130600186017185289 : Int) = (27948817721019394915849 : Int) * 932332628733 * 932332628733 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082E0LogY * q11EdgeS005G032082E0LogY) = N3.frac (27948817721019394915849) (869244130600186017185289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082E0LogY ^ 2) = (q11EdgeS005G032082E0LogY * q11EdgeS005G032082E0LogY) := pow_two q11EdgeS005G032082E0LogY
  have hBridge8 : (q11EdgeS005G032082E0LogY ^ 2) = N3.frac (27948817721019394915849) (869244130600186017185289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082E0LogH1 = N3.frac (1185927410163575914025543764923537769435553695414595743158720056693329390085620825147692178977749) (3488889763973833654133944661669534966102594747084012207214739213860969829758832456265558337217695) := by simp only [q11EdgeS005G032082E0LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G032082E0LogH2 = N3.frac (821650337229140455791172869938876847854744480899371144998538436809888416) (4013705288484218884380697426048707666754394762725852060069010706815121255) := by simp only [q11EdgeS005G032082E0LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (869244130600186017185289 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4013705288484218884380697426048707666754394762725852060069010706815121255 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3488889763973833654133944661669534966102594747084012207214739213860969829758832456265558337217695 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (27948817721019394915849 : Int) * (821650337229140455791172869938876847854744480899371144998538436809888416 : Int) * (3488889763973833654133944661669534966102594747084012207214739213860969829758832456265558337217695 : Int) = (22964155505631362647562211033692780734688779719925007420473652073006113499343339725839399905184 : Int) * 869244130600186017185289 * 4013705288484218884380697426048707666754394762725852060069010706815121255 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G032082E0LogY ^ 2) * q11EdgeS005G032082E0LogH2) = N3.frac (22964155505631362647562211033692780734688779719925007420473652073006113499343339725839399905184) (3488889763973833654133944661669534966102594747084012207214739213860969829758832456265558337217695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3488889763973833654133944661669534966102594747084012207214739213860969829758832456265558337217695 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3488889763973833654133944661669534966102594747084012207214739213860969829758832456265558337217695 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3488889763973833654133944661669534966102594747084012207214739213860969829758832456265558337217695 + (22964155505631362647562211033692780734688779719925007420473652073006113499343339725839399905184 : Int) * 3) * (3488889763973833654133944661669534966102594747084012207214739213860969829758832456265558337217695 : Int) = (1185927410163575914025543764923537769435553695414595743158720056693329390085620825147692178977749 : Int) * 3 * 3488889763973833654133944661669534966102594747084012207214739213860969829758832456265558337217695 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G032082E0LogY ^ 2) * q11EdgeS005G032082E0LogH2)) = N3.frac (1185927410163575914025543764923537769435553695414595743158720056693329390085620825147692178977749) (3488889763973833654133944661669534966102594747084012207214739213860969829758832456265558337217695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3488889763973833654133944661669534966102594747084012207214739213860969829758832456265558337217695 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3488889763973833654133944661669534966102594747084012207214739213860969829758832456265558337217695 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1185927410163575914025543764923537769435553695414595743158720056693329390085620825147692178977749 : Int) * 3488889763973833654133944661669534966102594747084012207214739213860969829758832456265558337217695 = (1185927410163575914025543764923537769435553695414595743158720056693329390085620825147692178977749 : Int) * 3488889763973833654133944661669534966102594747084012207214739213860969829758832456265558337217695 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G032082E0LogY ^ 2) * q11EdgeS005G032082E0LogH2)) = q11EdgeS005G032082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G032082E0LogY ^ 2) 1 4 q11EdgeS005G032082E0LogH2 q11EdgeS005G032082E0LogH1 q11EdgeS005G032082E0LogH2_exact hBridge32
theorem q11EdgeS005G032082E0LogH0_exact : hsum (q11EdgeS005G032082E0LogY ^ 2) 0 6 = q11EdgeS005G032082E0LogH0 := by
  have hBridge1 : q11EdgeS005G032082E0LogY = N3.frac (-167178999043) (932332628733) := by simp only [q11EdgeS005G032082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (932332628733 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (932332628733 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (869244130600186017185289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-167178999043 : Int) * (-167178999043 : Int) * (869244130600186017185289 : Int) = (27948817721019394915849 : Int) * 932332628733 * 932332628733 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082E0LogY * q11EdgeS005G032082E0LogY) = N3.frac (27948817721019394915849) (869244130600186017185289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082E0LogY ^ 2) = (q11EdgeS005G032082E0LogY * q11EdgeS005G032082E0LogY) := pow_two q11EdgeS005G032082E0LogY
  have hBridge8 : (q11EdgeS005G032082E0LogY ^ 2) = N3.frac (27948817721019394915849) (869244130600186017185289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082E0LogH0 = N3.frac (3065842218662345616267328874559168243341675069577853112598011926947298757061568152997420077806453446913868120604242932756) (3032696949645323229290359839473234764041104695635045046921415040249505190948502916339525267081578370565170262715544488855) := by simp only [q11EdgeS005G032082E0LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G032082E0LogH1 = N3.frac (1185927410163575914025543764923537769435553695414595743158720056693329390085620825147692178977749) (3488889763973833654133944661669534966102594747084012207214739213860969829758832456265558337217695) := by simp only [q11EdgeS005G032082E0LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (869244130600186017185289 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3488889763973833654133944661669534966102594747084012207214739213860969829758832456265558337217695 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3032696949645323229290359839473234764041104695635045046921415040249505190948502916339525267081578370565170262715544488855 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (27948817721019394915849 : Int) * (1185927410163575914025543764923537769435553695414595743158720056693329390085620825147692178977749 : Int) * (3032696949645323229290359839473234764041104695635045046921415040249505190948502916339525267081578370565170262715544488855 : Int) = (33145269017022386976969035085933479300570373942808065676596886697793566113065236657894810724875076348697857888698443901 : Int) * 869244130600186017185289 * 3488889763973833654133944661669534966102594747084012207214739213860969829758832456265558337217695 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G032082E0LogY ^ 2) * q11EdgeS005G032082E0LogH1) = N3.frac (33145269017022386976969035085933479300570373942808065676596886697793566113065236657894810724875076348697857888698443901) (3032696949645323229290359839473234764041104695635045046921415040249505190948502916339525267081578370565170262715544488855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3032696949645323229290359839473234764041104695635045046921415040249505190948502916339525267081578370565170262715544488855 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3032696949645323229290359839473234764041104695635045046921415040249505190948502916339525267081578370565170262715544488855 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3032696949645323229290359839473234764041104695635045046921415040249505190948502916339525267081578370565170262715544488855 + (33145269017022386976969035085933479300570373942808065676596886697793566113065236657894810724875076348697857888698443901 : Int) * 1) * (3032696949645323229290359839473234764041104695635045046921415040249505190948502916339525267081578370565170262715544488855 : Int) = (3065842218662345616267328874559168243341675069577853112598011926947298757061568152997420077806453446913868120604242932756 : Int) * 1 * 3032696949645323229290359839473234764041104695635045046921415040249505190948502916339525267081578370565170262715544488855 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G032082E0LogY ^ 2) * q11EdgeS005G032082E0LogH1)) = N3.frac (3065842218662345616267328874559168243341675069577853112598011926947298757061568152997420077806453446913868120604242932756) (3032696949645323229290359839473234764041104695635045046921415040249505190948502916339525267081578370565170262715544488855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3032696949645323229290359839473234764041104695635045046921415040249505190948502916339525267081578370565170262715544488855 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3032696949645323229290359839473234764041104695635045046921415040249505190948502916339525267081578370565170262715544488855 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3065842218662345616267328874559168243341675069577853112598011926947298757061568152997420077806453446913868120604242932756 : Int) * 3032696949645323229290359839473234764041104695635045046921415040249505190948502916339525267081578370565170262715544488855 = (3065842218662345616267328874559168243341675069577853112598011926947298757061568152997420077806453446913868120604242932756 : Int) * 3032696949645323229290359839473234764041104695635045046921415040249505190948502916339525267081578370565170262715544488855 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G032082E0LogY ^ 2) * q11EdgeS005G032082E0LogH1)) = q11EdgeS005G032082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G032082E0LogY ^ 2) 0 5 q11EdgeS005G032082E0LogH1 q11EdgeS005G032082E0LogH0 q11EdgeS005G032082E0LogH1_exact hBridge32
theorem q11EdgeS005G032082E0LogP0_exact : (q11EdgeS005G032082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G032082E0LogP0 := by
  have hBridge1 : q11EdgeS005G032082E0LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G032082E0LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G032082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G032082E0LogP1_exact : (q11EdgeS005G032082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G032082E0LogP1 := by
  have hBridge1 : q11EdgeS005G032082E0LogP1 = N3.frac (27948817721019394915849) (869244130600186017185289) := by simp only [q11EdgeS005G032082E0LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082E0LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G032082E0LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082E0LogY = N3.frac (-167178999043) (932332628733) := by simp only [q11EdgeS005G032082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (932332628733 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (932332628733 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (869244130600186017185289 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-167178999043 : Int) * (-167178999043 : Int) * (869244130600186017185289 : Int) = (27948817721019394915849 : Int) * 932332628733 * 932332628733 := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082E0LogY * q11EdgeS005G032082E0LogY) = N3.frac (27948817721019394915849) (869244130600186017185289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082E0LogY ^ 2) = (q11EdgeS005G032082E0LogY * q11EdgeS005G032082E0LogY) := pow_two q11EdgeS005G032082E0LogY
  have hBridge10 : (q11EdgeS005G032082E0LogY ^ 2) = N3.frac (27948817721019394915849) (869244130600186017185289) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (869244130600186017185289 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (869244130600186017185289 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (27948817721019394915849 : Int) * (869244130600186017185289 : Int) = (27948817721019394915849 : Int) * 1 * 869244130600186017185289 := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082E0LogP0 * (q11EdgeS005G032082E0LogY ^ 2)) = N3.frac (27948817721019394915849) (869244130600186017185289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (869244130600186017185289 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (869244130600186017185289 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (27948817721019394915849 : Int) * 869244130600186017185289 = (27948817721019394915849 : Int) * 869244130600186017185289 := by decide +kernel
  have hBridge19 : (q11EdgeS005G032082E0LogP0 * (q11EdgeS005G032082E0LogY ^ 2)) = q11EdgeS005G032082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082E0LogY ^ 2) 0 q11EdgeS005G032082E0LogP0 q11EdgeS005G032082E0LogP1 q11EdgeS005G032082E0LogP0_exact hBridge19
theorem q11EdgeS005G032082E0LogP2_exact : (q11EdgeS005G032082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G032082E0LogP2 := by
  have hBridge1 : q11EdgeS005G032082E0LogP2 = N3.frac (781136412002767763776556046083018789791390801) (755585358582873245053006426431880022842158013521) := by simp only [q11EdgeS005G032082E0LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082E0LogP1 = N3.frac (27948817721019394915849) (869244130600186017185289) := by simp only [q11EdgeS005G032082E0LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082E0LogY = N3.frac (-167178999043) (932332628733) := by simp only [q11EdgeS005G032082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (932332628733 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (932332628733 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (869244130600186017185289 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-167178999043 : Int) * (-167178999043 : Int) * (869244130600186017185289 : Int) = (27948817721019394915849 : Int) * 932332628733 * 932332628733 := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082E0LogY * q11EdgeS005G032082E0LogY) = N3.frac (27948817721019394915849) (869244130600186017185289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082E0LogY ^ 2) = (q11EdgeS005G032082E0LogY * q11EdgeS005G032082E0LogY) := pow_two q11EdgeS005G032082E0LogY
  have hBridge10 : (q11EdgeS005G032082E0LogY ^ 2) = N3.frac (27948817721019394915849) (869244130600186017185289) := hBridge9.trans hBridge8
  have hInt11 : (869244130600186017185289 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (869244130600186017185289 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (755585358582873245053006426431880022842158013521 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (27948817721019394915849 : Int) * (27948817721019394915849 : Int) * (755585358582873245053006426431880022842158013521 : Int) = (781136412002767763776556046083018789791390801 : Int) * 869244130600186017185289 * 869244130600186017185289 := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082E0LogP1 * (q11EdgeS005G032082E0LogY ^ 2)) = N3.frac (781136412002767763776556046083018789791390801) (755585358582873245053006426431880022842158013521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (755585358582873245053006426431880022842158013521 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (755585358582873245053006426431880022842158013521 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (781136412002767763776556046083018789791390801 : Int) * 755585358582873245053006426431880022842158013521 = (781136412002767763776556046083018789791390801 : Int) * 755585358582873245053006426431880022842158013521 := by decide +kernel
  have hBridge19 : (q11EdgeS005G032082E0LogP1 * (q11EdgeS005G032082E0LogY ^ 2)) = q11EdgeS005G032082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082E0LogY ^ 2) 1 q11EdgeS005G032082E0LogP1 q11EdgeS005G032082E0LogP2 q11EdgeS005G032082E0LogP1_exact hBridge19
theorem q11EdgeS005G032082E0LogP3_exact : (q11EdgeS005G032082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G032082E0LogP3 := by
  have hBridge1 : q11EdgeS005G032082E0LogP3 = N3.frac (21831839194316462852263134979448304404250409427721074365850067705049) (656788138115599453807750487898879436377991870264230337102201752024292569) := by simp only [q11EdgeS005G032082E0LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082E0LogP2 = N3.frac (781136412002767763776556046083018789791390801) (755585358582873245053006426431880022842158013521) := by simp only [q11EdgeS005G032082E0LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082E0LogY = N3.frac (-167178999043) (932332628733) := by simp only [q11EdgeS005G032082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (932332628733 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (932332628733 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (869244130600186017185289 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-167178999043 : Int) * (-167178999043 : Int) * (869244130600186017185289 : Int) = (27948817721019394915849 : Int) * 932332628733 * 932332628733 := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082E0LogY * q11EdgeS005G032082E0LogY) = N3.frac (27948817721019394915849) (869244130600186017185289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082E0LogY ^ 2) = (q11EdgeS005G032082E0LogY * q11EdgeS005G032082E0LogY) := pow_two q11EdgeS005G032082E0LogY
  have hBridge10 : (q11EdgeS005G032082E0LogY ^ 2) = N3.frac (27948817721019394915849) (869244130600186017185289) := hBridge9.trans hBridge8
  have hInt11 : (755585358582873245053006426431880022842158013521 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (869244130600186017185289 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (656788138115599453807750487898879436377991870264230337102201752024292569 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (781136412002767763776556046083018789791390801 : Int) * (27948817721019394915849 : Int) * (656788138115599453807750487898879436377991870264230337102201752024292569 : Int) = (21831839194316462852263134979448304404250409427721074365850067705049 : Int) * 755585358582873245053006426431880022842158013521 * 869244130600186017185289 := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082E0LogP2 * (q11EdgeS005G032082E0LogY ^ 2)) = N3.frac (21831839194316462852263134979448304404250409427721074365850067705049) (656788138115599453807750487898879436377991870264230337102201752024292569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (656788138115599453807750487898879436377991870264230337102201752024292569 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (656788138115599453807750487898879436377991870264230337102201752024292569 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (21831839194316462852263134979448304404250409427721074365850067705049 : Int) * 656788138115599453807750487898879436377991870264230337102201752024292569 = (21831839194316462852263134979448304404250409427721074365850067705049 : Int) * 656788138115599453807750487898879436377991870264230337102201752024292569 := by decide +kernel
  have hBridge19 : (q11EdgeS005G032082E0LogP2 * (q11EdgeS005G032082E0LogY ^ 2)) = q11EdgeS005G032082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082E0LogY ^ 2) 2 q11EdgeS005G032082E0LogP2 q11EdgeS005G032082E0LogP3 q11EdgeS005G032082E0LogP2_exact hBridge19
theorem q11EdgeS005G032082E0LogP4_exact : (q11EdgeS005G032082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G032082E0LogP4 := by
  have hBridge1 : q11EdgeS005G032082E0LogP4 = N3.frac (610174094156557746131372779624714718959047518943362404650203655989092825475819377907421601) (570909234104809143403736399182287539907697322250111088453320962268158699415081674661636818817441) := by simp only [q11EdgeS005G032082E0LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082E0LogP3 = N3.frac (21831839194316462852263134979448304404250409427721074365850067705049) (656788138115599453807750487898879436377991870264230337102201752024292569) := by simp only [q11EdgeS005G032082E0LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082E0LogY = N3.frac (-167178999043) (932332628733) := by simp only [q11EdgeS005G032082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (932332628733 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (932332628733 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (869244130600186017185289 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-167178999043 : Int) * (-167178999043 : Int) * (869244130600186017185289 : Int) = (27948817721019394915849 : Int) * 932332628733 * 932332628733 := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082E0LogY * q11EdgeS005G032082E0LogY) = N3.frac (27948817721019394915849) (869244130600186017185289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082E0LogY ^ 2) = (q11EdgeS005G032082E0LogY * q11EdgeS005G032082E0LogY) := pow_two q11EdgeS005G032082E0LogY
  have hBridge10 : (q11EdgeS005G032082E0LogY ^ 2) = N3.frac (27948817721019394915849) (869244130600186017185289) := hBridge9.trans hBridge8
  have hInt11 : (656788138115599453807750487898879436377991870264230337102201752024292569 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (869244130600186017185289 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (570909234104809143403736399182287539907697322250111088453320962268158699415081674661636818817441 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (21831839194316462852263134979448304404250409427721074365850067705049 : Int) * (27948817721019394915849 : Int) * (570909234104809143403736399182287539907697322250111088453320962268158699415081674661636818817441 : Int) = (610174094156557746131372779624714718959047518943362404650203655989092825475819377907421601 : Int) * 656788138115599453807750487898879436377991870264230337102201752024292569 * 869244130600186017185289 := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082E0LogP3 * (q11EdgeS005G032082E0LogY ^ 2)) = N3.frac (610174094156557746131372779624714718959047518943362404650203655989092825475819377907421601) (570909234104809143403736399182287539907697322250111088453320962268158699415081674661636818817441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (570909234104809143403736399182287539907697322250111088453320962268158699415081674661636818817441 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (570909234104809143403736399182287539907697322250111088453320962268158699415081674661636818817441 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (610174094156557746131372779624714718959047518943362404650203655989092825475819377907421601 : Int) * 570909234104809143403736399182287539907697322250111088453320962268158699415081674661636818817441 = (610174094156557746131372779624714718959047518943362404650203655989092825475819377907421601 : Int) * 570909234104809143403736399182287539907697322250111088453320962268158699415081674661636818817441 := by decide +kernel
  have hBridge19 : (q11EdgeS005G032082E0LogP3 * (q11EdgeS005G032082E0LogY ^ 2)) = q11EdgeS005G032082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082E0LogY ^ 2) 3 q11EdgeS005G032082E0LogP3 q11EdgeS005G032082E0LogP4 q11EdgeS005G032082E0LogP3_exact hBridge19
theorem q11EdgeS005G032082E0LogP5_exact : (q11EdgeS005G032082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G032082E0LogP5 := by
  have hBridge1 : q11EdgeS005G032082E0LogP5 = N3.frac (17053644535669757958645736977349981547171832534500172781919883494002246329561161486466093899665829292663959854249) (496259500851052892065695246459256597752180768376643734950777006586282667609755022673740498249712824274300588444361825449) := by simp only [q11EdgeS005G032082E0LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082E0LogP4 = N3.frac (610174094156557746131372779624714718959047518943362404650203655989092825475819377907421601) (570909234104809143403736399182287539907697322250111088453320962268158699415081674661636818817441) := by simp only [q11EdgeS005G032082E0LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082E0LogY = N3.frac (-167178999043) (932332628733) := by simp only [q11EdgeS005G032082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (932332628733 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (932332628733 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (869244130600186017185289 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-167178999043 : Int) * (-167178999043 : Int) * (869244130600186017185289 : Int) = (27948817721019394915849 : Int) * 932332628733 * 932332628733 := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082E0LogY * q11EdgeS005G032082E0LogY) = N3.frac (27948817721019394915849) (869244130600186017185289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082E0LogY ^ 2) = (q11EdgeS005G032082E0LogY * q11EdgeS005G032082E0LogY) := pow_two q11EdgeS005G032082E0LogY
  have hBridge10 : (q11EdgeS005G032082E0LogY ^ 2) = N3.frac (27948817721019394915849) (869244130600186017185289) := hBridge9.trans hBridge8
  have hInt11 : (570909234104809143403736399182287539907697322250111088453320962268158699415081674661636818817441 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (869244130600186017185289 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (496259500851052892065695246459256597752180768376643734950777006586282667609755022673740498249712824274300588444361825449 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (610174094156557746131372779624714718959047518943362404650203655989092825475819377907421601 : Int) * (27948817721019394915849 : Int) * (496259500851052892065695246459256597752180768376643734950777006586282667609755022673740498249712824274300588444361825449 : Int) = (17053644535669757958645736977349981547171832534500172781919883494002246329561161486466093899665829292663959854249 : Int) * 570909234104809143403736399182287539907697322250111088453320962268158699415081674661636818817441 * 869244130600186017185289 := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082E0LogP4 * (q11EdgeS005G032082E0LogY ^ 2)) = N3.frac (17053644535669757958645736977349981547171832534500172781919883494002246329561161486466093899665829292663959854249) (496259500851052892065695246459256597752180768376643734950777006586282667609755022673740498249712824274300588444361825449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (496259500851052892065695246459256597752180768376643734950777006586282667609755022673740498249712824274300588444361825449 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (496259500851052892065695246459256597752180768376643734950777006586282667609755022673740498249712824274300588444361825449 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (17053644535669757958645736977349981547171832534500172781919883494002246329561161486466093899665829292663959854249 : Int) * 496259500851052892065695246459256597752180768376643734950777006586282667609755022673740498249712824274300588444361825449 = (17053644535669757958645736977349981547171832534500172781919883494002246329561161486466093899665829292663959854249 : Int) * 496259500851052892065695246459256597752180768376643734950777006586282667609755022673740498249712824274300588444361825449 := by decide +kernel
  have hBridge19 : (q11EdgeS005G032082E0LogP4 * (q11EdgeS005G032082E0LogY ^ 2)) = q11EdgeS005G032082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082E0LogY ^ 2) 4 q11EdgeS005G032082E0LogP4 q11EdgeS005G032082E0LogP5 q11EdgeS005G032082E0LogP4_exact hBridge19
theorem q11EdgeS005G032082E0LogP6_exact : (q11EdgeS005G032082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G032082E0LogP6 := by
  have hBridge1 : q11EdgeS005G032082E0LogP6 = N3.frac (476629202606492501839066832428126271975297401083411873440834059439806675798472253970065074696759035356543127480819045040937273660092401) (431370658369355744053782139552043353386029504317328919884119933413948030984018966079365339849879045218442610936011773503766496225351904908619761) := by simp only [q11EdgeS005G032082E0LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082E0LogP5 = N3.frac (17053644535669757958645736977349981547171832534500172781919883494002246329561161486466093899665829292663959854249) (496259500851052892065695246459256597752180768376643734950777006586282667609755022673740498249712824274300588444361825449) := by simp only [q11EdgeS005G032082E0LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082E0LogY = N3.frac (-167178999043) (932332628733) := by simp only [q11EdgeS005G032082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (932332628733 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (932332628733 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (869244130600186017185289 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-167178999043 : Int) * (-167178999043 : Int) * (869244130600186017185289 : Int) = (27948817721019394915849 : Int) * 932332628733 * 932332628733 := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082E0LogY * q11EdgeS005G032082E0LogY) = N3.frac (27948817721019394915849) (869244130600186017185289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082E0LogY ^ 2) = (q11EdgeS005G032082E0LogY * q11EdgeS005G032082E0LogY) := pow_two q11EdgeS005G032082E0LogY
  have hBridge10 : (q11EdgeS005G032082E0LogY ^ 2) = N3.frac (27948817721019394915849) (869244130600186017185289) := hBridge9.trans hBridge8
  have hInt11 : (496259500851052892065695246459256597752180768376643734950777006586282667609755022673740498249712824274300588444361825449 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (869244130600186017185289 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (431370658369355744053782139552043353386029504317328919884119933413948030984018966079365339849879045218442610936011773503766496225351904908619761 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (17053644535669757958645736977349981547171832534500172781919883494002246329561161486466093899665829292663959854249 : Int) * (27948817721019394915849 : Int) * (431370658369355744053782139552043353386029504317328919884119933413948030984018966079365339849879045218442610936011773503766496225351904908619761 : Int) = (476629202606492501839066832428126271975297401083411873440834059439806675798472253970065074696759035356543127480819045040937273660092401 : Int) * 496259500851052892065695246459256597752180768376643734950777006586282667609755022673740498249712824274300588444361825449 * 869244130600186017185289 := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082E0LogP5 * (q11EdgeS005G032082E0LogY ^ 2)) = N3.frac (476629202606492501839066832428126271975297401083411873440834059439806675798472253970065074696759035356543127480819045040937273660092401) (431370658369355744053782139552043353386029504317328919884119933413948030984018966079365339849879045218442610936011773503766496225351904908619761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (431370658369355744053782139552043353386029504317328919884119933413948030984018966079365339849879045218442610936011773503766496225351904908619761 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (431370658369355744053782139552043353386029504317328919884119933413948030984018966079365339849879045218442610936011773503766496225351904908619761 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (476629202606492501839066832428126271975297401083411873440834059439806675798472253970065074696759035356543127480819045040937273660092401 : Int) * 431370658369355744053782139552043353386029504317328919884119933413948030984018966079365339849879045218442610936011773503766496225351904908619761 = (476629202606492501839066832428126271975297401083411873440834059439806675798472253970065074696759035356543127480819045040937273660092401 : Int) * 431370658369355744053782139552043353386029504317328919884119933413948030984018966079365339849879045218442610936011773503766496225351904908619761 := by decide +kernel
  have hBridge19 : (q11EdgeS005G032082E0LogP5 * (q11EdgeS005G032082E0LogY ^ 2)) = q11EdgeS005G032082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082E0LogY ^ 2) 5 q11EdgeS005G032082E0LogP5 q11EdgeS005G032082E0LogP6 q11EdgeS005G032082E0LogP5_exact hBridge19
def q11EdgeS005G032082E0LogPositive : QI := ⟨((-480717234183 : Rat) / 274877906944), ((-1922868935829 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G032082E0LogPositive_exact : logPos q11EdgeS005G032082E0LogArgument q11EdgeS005G032082E0LogK = q11EdgeS005G032082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G032082E0LogArgument q11EdgeS005G032082E0LogK q11EdgeS005G032082E0LogDown q11EdgeS005G032082E0LogUp q11EdgeS005G032082E0LogY q11EdgeS005G032082E0LogH0 q11EdgeS005G032082E0LogP6 q11EdgeS005G032082E0LogPositive
    q11EdgeS005G032082E0LogDown_exact q11EdgeS005G032082E0LogUp_exact q11EdgeS005G032082E0LogY_exact q11EdgeS005G032082E0LogH0_exact q11EdgeS005G032082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082E0LogDown = N3.frac (382576814845) (549755813888) := by simp only [q11EdgeS005G032082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G032082E0LogUp = N3.frac (765153629691) (1099511627776) := by simp only [q11EdgeS005G032082E0LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G032082E0LogY = N3.frac (-167178999043) (932332628733) := by simp only [q11EdgeS005G032082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G032082E0LogH0 = N3.frac (3065842218662345616267328874559168243341675069577853112598011926947298757061568152997420077806453446913868120604242932756) (3032696949645323229290359839473234764041104695635045046921415040249505190948502916339525267081578370565170262715544488855) := by simp only [q11EdgeS005G032082E0LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G032082E0LogP6 = N3.frac (476629202606492501839066832428126271975297401083411873440834059439806675798472253970065074696759035356543127480819045040937273660092401) (431370658369355744053782139552043353386029504317328919884119933413948030984018966079365339849879045218442610936011773503766496225351904908619761) := by simp only [q11EdgeS005G032082E0LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (382576814845 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G032082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (932332628733 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-167178999043 : Int) * 1 < (0 : Int) * 932332628733 := by decide +kernel
  have hBridge16 : q11EdgeS005G032082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G032082E0LogY) = N3.frac (167178999043) (932332628733) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-167178999043) (932332628733))
  have hInt18 : (932332628733 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3032696949645323229290359839473234764041104695635045046921415040249505190948502916339525267081578370565170262715544488855 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2827482319213374738363749691271572865553284122946691419395114213347944174879546841621746370207441873387779981929303812315592971270715 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-167178999043 : Int) * (3065842218662345616267328874559168243341675069577853112598011926947298757061568152997420077806453446913868120604242932756 : Int) * (2827482319213374738363749691271572865553284122946691419395114213347944174879546841621746370207441873387779981929303812315592971270715 : Int) = (-512544433339741274522091019152093454800493887578972863925017607178825044818230991742034968769074066340837609837924937836954837352508 : Int) * 932332628733 * 3032696949645323229290359839473234764041104695635045046921415040249505190948502916339525267081578370565170262715544488855 := by decide +kernel
  have hBridge22 : (q11EdgeS005G032082E0LogY * q11EdgeS005G032082E0LogH0) = N3.frac (-512544433339741274522091019152093454800493887578972863925017607178825044818230991742034968769074066340837609837924937836954837352508) (2827482319213374738363749691271572865553284122946691419395114213347944174879546841621746370207441873387779981929303812315592971270715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2827482319213374738363749691271572865553284122946691419395114213347944174879546841621746370207441873387779981929303812315592971270715 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2827482319213374738363749691271572865553284122946691419395114213347944174879546841621746370207441873387779981929303812315592971270715 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-512544433339741274522091019152093454800493887578972863925017607178825044818230991742034968769074066340837609837924937836954837352508 : Int) * (2827482319213374738363749691271572865553284122946691419395114213347944174879546841621746370207441873387779981929303812315592971270715 : Int) = (-1025088866679482549044182038304186909600987775157945727850035214357650089636461983484069937538148132681675219675849875673909674705016 : Int) * 1 * 2827482319213374738363749691271572865553284122946691419395114213347944174879546841621746370207441873387779981929303812315592971270715 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G032082E0LogY * q11EdgeS005G032082E0LogH0)) = N3.frac (-1025088866679482549044182038304186909600987775157945727850035214357650089636461983484069937538148132681675219675849875673909674705016) (2827482319213374738363749691271572865553284122946691419395114213347944174879546841621746370207441873387779981929303812315592971270715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (932332628733 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (431370658369355744053782139552043353386029504317328919884119933413948030984018966079365339849879045218442610936011773503766496225351904908619761 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (402180939875786328105295835899441630723977364277672244480565091262071090775179735357903446010525649820602773666271830445804015302395263461442507923880192813 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (167178999043 : Int) * (476629202606492501839066832428126271975297401083411873440834059439806675798472253970065074696759035356543127480819045040937273660092401 : Int) * (402180939875786328105295835899441630723977364277672244480565091262071090775179735357903446010525649820602773666271830445804015302395263461442507923880192813 : Int) = (79682393006416663070540029718514763388841401935364100753140034340209245369417804207323562073377202287073126672904074131755026369043616614070572243 : Int) * 932332628733 * 431370658369355744053782139552043353386029504317328919884119933413948030984018966079365339849879045218442610936011773503766496225351904908619761 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G032082E0LogY) * q11EdgeS005G032082E0LogP6) = N3.frac (79682393006416663070540029718514763388841401935364100753140034340209245369417804207323562073377202287073126672904074131755026369043616614070572243) (402180939875786328105295835899441630723977364277672244480565091262071090775179735357903446010525649820602773666271830445804015302395263461442507923880192813) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (932332628733 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (932332628733 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (869244130600186017185289 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-167178999043 : Int) * (-167178999043 : Int) * (869244130600186017185289 : Int) = (27948817721019394915849 : Int) * 932332628733 * 932332628733 := by decide +kernel
  have hBridge37 : (q11EdgeS005G032082E0LogY * q11EdgeS005G032082E0LogY) = N3.frac (27948817721019394915849) (869244130600186017185289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G032082E0LogY ^ 2) = (q11EdgeS005G032082E0LogY * q11EdgeS005G032082E0LogY) := pow_two q11EdgeS005G032082E0LogY
  have hBridge39 : (q11EdgeS005G032082E0LogY ^ 2) = N3.frac (27948817721019394915849) (869244130600186017185289) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (869244130600186017185289 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (869244130600186017185289 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 869244130600186017185289 - (27948817721019394915849 : Int) * 1) * (869244130600186017185289 : Int) = (841295312879166622269440 : Int) * 1 * 869244130600186017185289 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G032082E0LogY ^ 2)) = N3.frac (841295312879166622269440) (869244130600186017185289) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (402180939875786328105295835899441630723977364277672244480565091262071090775179735357903446010525649820602773666271830445804015302395263461442507923880192813 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (869244130600186017185289 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (389249610938660908668114714770912435480162924153013273815948899431317068602380163336874946829945083122293541629973206635309467371238369427576333059730964480 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (841295312879166622269440 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (79682393006416663070540029718514763388841401935364100753140034340209245369417804207323562073377202287073126672904074131755026369043616614070572243 : Int) * 869244130600186017185289 * (389249610938660908668114714770912435480162924153013273815948899431317068602380163336874946829945083122293541629973206635309467371238369427576333059730964480 : Int) = (79682393006416663070540029718514763388841401935364100753140034340209245369417804207323562073377202287073126672904074131755026369043616614070572243 : Int) * 402180939875786328105295835899441630723977364277672244480565091262071090775179735357903446010525649820602773666271830445804015302395263461442507923880192813 * (841295312879166622269440 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G032082E0LogY) * q11EdgeS005G032082E0LogP6) / ((1 : Rat) - (q11EdgeS005G032082E0LogY ^ 2))) = N3.frac (79682393006416663070540029718514763388841401935364100753140034340209245369417804207323562073377202287073126672904074131755026369043616614070572243) (389249610938660908668114714770912435480162924153013273815948899431317068602380163336874946829945083122293541629973206635309467371238369427576333059730964480) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (389249610938660908668114714770912435480162924153013273815948899431317068602380163336874946829945083122293541629973206635309467371238369427576333059730964480 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (194624805469330454334057357385456217740081462076506636907974449715658534301190081668437473414972541561146770814986603317654733685619184713788166529865482240 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (79682393006416663070540029718514763388841401935364100753140034340209245369417804207323562073377202287073126672904074131755026369043616614070572243 : Int) * (194624805469330454334057357385456217740081462076506636907974449715658534301190081668437473414972541561146770814986603317654733685619184713788166529865482240 : Int) = (79682393006416663070540029718514763388841401935364100753140034340209245369417804207323562073377202287073126672904074131755026369043616614070572243 : Int) * 1 * 389249610938660908668114714770912435480162924153013273815948899431317068602380163336874946829945083122293541629973206635309467371238369427576333059730964480 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G032082E0LogY) * q11EdgeS005G032082E0LogP6) / ((1 : Rat) - (q11EdgeS005G032082E0LogY ^ 2)))) = N3.frac (79682393006416663070540029718514763388841401935364100753140034340209245369417804207323562073377202287073126672904074131755026369043616614070572243) (194624805469330454334057357385456217740081462076506636907974449715658534301190081668437473414972541561146770814986603317654733685619184713788166529865482240) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS005G032082E0LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS005G032082E0LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS005G032082E0LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge66 : (q11EdgeS005G032082E0LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((765153629691 : Int) * 549755813888 - (382576814845 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeS005G032082E0LogUp - q11EdgeS005G032082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (765153629690 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (382576814845 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (765153629690 : Int) = (1 : Int) * 1099511627776 * (382576814845 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G032082E0LogUp - q11EdgeS005G032082E0LogDown) / q11EdgeS005G032082E0LogDown) = N3.frac (1) (765153629690) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2827482319213374738363749691271572865553284122946691419395114213347944174879546841621746370207441873387779981929303812315592971270715 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (194624805469330454334057357385456217740081462076506636907974449715658534301190081668437473414972541561146770814986603317654733685619184713788166529865482240 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (2140872860162634997674630931240018395140896082841573005987718946872243877313090898352812207564697957172614478964852636494202070541811031851669831828520304640 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-1025088866679482549044182038304186909600987775157945727850035214357650089636461983484069937538148132681675219675849875673909674705016 : Int) * 194624805469330454334057357385456217740081462076506636907974449715658534301190081668437473414972541561146770814986603317654733685619184713788166529865482240 - (79682393006416663070540029718514763388841401935364100753140034340209245369417804207323562073377202287073126672904074131755026369043616614070572243 : Int) * 2827482319213374738363749691271572865553284122946691419395114213347944174879546841621746370207441873387779981929303812315592971270715) * (2140872860162634997674630931240018395140896082841573005987718946872243877313090898352812207564697957172614478964852636494202070541811031851669831828520304640 : Int) = (-776162213816365355457743756736183882665921242460056161605218454007769189324880580526018022080920430639533085239752140768111457714333658846567970090400654609 : Int) * 2827482319213374738363749691271572865553284122946691419395114213347944174879546841621746370207441873387779981929303812315592971270715 * 194624805469330454334057357385456217740081462076506636907974449715658534301190081668437473414972541561146770814986603317654733685619184713788166529865482240 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G032082E0LogY * q11EdgeS005G032082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS005G032082E0LogY) * q11EdgeS005G032082E0LogP6) / ((1 : Rat) - (q11EdgeS005G032082E0LogY ^ 2))))) = N3.frac (-776162213816365355457743756736183882665921242460056161605218454007769189324880580526018022080920430639533085239752140768111457714333658846567970090400654609) (2140872860162634997674630931240018395140896082841573005987718946872243877313090898352812207564697957172614478964852636494202070541811031851669831828520304640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G032082E0LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2140872860162634997674630931240018395140896082841573005987718946872243877313090898352812207564697957172614478964852636494202070541811031851669831828520304640 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (204169546142829417960608571170808639062966926845700550650379080474113834124859895549088688618154330937634895225987685822887618116551497636000617201664000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-776162213816365355457743756736183882665921242460056161605218454007769189324880580526018022080920430639533085239752140768111457714333658846567970090400654609 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 2140872860162634997674630931240018395140896082841573005987718946872243877313090898352812207564697957172614478964852636494202070541811031851669831828520304640) * (204169546142829417960608571170808639062966926845700550650379080474113834124859895549088688618154330937634895225987685822887618116551497636000617201664000000000000000000000 : Int) = (-357059687398380123871748765081978134604481511386087730689931580957904798681006417224495344414449747081944938626149200696101807077770857886640500718018062115031002406833729 : Int) * 2140872860162634997674630931240018395140896082841573005987718946872243877313090898352812207564697957172614478964852636494202070541811031851669831828520304640 * 250000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G032082E0LogY * q11EdgeS005G032082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS005G032082E0LogY) * q11EdgeS005G032082E0LogP6) / ((1 : Rat) - (q11EdgeS005G032082E0LogY ^ 2))))) + ((q11EdgeS005G032082E0LogK : Rat) * L2.hi)) = N3.frac (-357059687398380123871748765081978134604481511386087730689931580957904798681006417224495344414449747081944938626149200696101807077770857886640500718018062115031002406833729) (204169546142829417960608571170808639062966926845700550650379080474113834124859895549088688618154330937634895225987685822887618116551497636000617201664000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2827482319213374738363749691271572865553284122946691419395114213347944174879546841621746370207441873387779981929303812315592971270715 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (194624805469330454334057357385456217740081462076506636907974449715658534301190081668437473414972541561146770814986603317654733685619184713788166529865482240 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (2140872860162634997674630931240018395140896082841573005987718946872243877313090898352812207564697957172614478964852636494202070541811031851669831828520304640 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-1025088866679482549044182038304186909600987775157945727850035214357650089636461983484069937538148132681675219675849875673909674705016 : Int) * 194624805469330454334057357385456217740081462076506636907974449715658534301190081668437473414972541561146770814986603317654733685619184713788166529865482240 + (79682393006416663070540029718514763388841401935364100753140034340209245369417804207323562073377202287073126672904074131755026369043616614070572243 : Int) * 2827482319213374738363749691271572865553284122946691419395114213347944174879546841621746370207441873387779981929303812315592971270715) * (2140872860162634997674630931240018395140896082841573005987718946872243877313090898352812207564697957172614478964852636494202070541811031851669831828520304640 : Int) = (-776162212063352709316577169184303228858596447905545319027208237438688433840277182398826329519802065025234634924143353964221826815723078727608404580848065263 : Int) * 2827482319213374738363749691271572865553284122946691419395114213347944174879546841621746370207441873387779981929303812315592971270715 * 194624805469330454334057357385456217740081462076506636907974449715658534301190081668437473414972541561146770814986603317654733685619184713788166529865482240 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G032082E0LogY * q11EdgeS005G032082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G032082E0LogY) * q11EdgeS005G032082E0LogP6) / ((1 : Rat) - (q11EdgeS005G032082E0LogY ^ 2))))) = N3.frac (-776162212063352709316577169184303228858596447905545319027208237438688433840277182398826329519802065025234634924143353964221826815723078727608404580848065263) (2140872860162634997674630931240018395140896082841573005987718946872243877313090898352812207564697957172614478964852636494202070541811031851669831828520304640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2140872860162634997674630931240018395140896082841573005987718946872243877313090898352812207564697957172614478964852636494202070541811031851669831828520304640 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (765153629690 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (2140872860162634997674630931240018395140896082841573005987718946872243877313090898352812207564697957172614478964852636494202070541811031851669831828520304640 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-776162212063352709316577169184303228858596447905545319027208237438688433840277182398826329519802065025234634924143353964221826815723078727608404580848065263 : Int) * 765153629690 + (1 : Int) * 2140872860162634997674630931240018395140896082841573005987718946872243877313090898352812207564697957172614478964852636494202070541811031851669831828520304640) * (2140872860162634997674630931240018395140896082841573005987718946872243877313090898352812207564697957172614478964852636494202070541811031851669831828520304640 : Int) = (-776162212060554744598001627615699484774539525818933063224812877562097009306859513737079840538897375607966691391645603186983593786052874706306729153319623407 : Int) * 2140872860162634997674630931240018395140896082841573005987718946872243877313090898352812207564697957172614478964852636494202070541811031851669831828520304640 * 765153629690 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G032082E0LogY * q11EdgeS005G032082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G032082E0LogY) * q11EdgeS005G032082E0LogP6) / ((1 : Rat) - (q11EdgeS005G032082E0LogY ^ 2))))) + ((q11EdgeS005G032082E0LogUp - q11EdgeS005G032082E0LogDown) / q11EdgeS005G032082E0LogDown)) = N3.frac (-776162212060554744598001627615699484774539525818933063224812877562097009306859513737079840538897375607966691391645603186983593786052874706306729153319623407) (2140872860162634997674630931240018395140896082841573005987718946872243877313090898352812207564697957172614478964852636494202070541811031851669831828520304640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G032082E0LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2140872860162634997674630931240018395140896082841573005987718946872243877313090898352812207564697957172614478964852636494202070541811031851669831828520304640 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (204169546142829417960608571170808639062966926845700550650379080474113834124859895549088688618154330937634895225987685822887618116551497636000617201664000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-776162212060554744598001627615699484774539525818933063224812877562097009306859513737079840538897375607966691391645603186983593786052874706306729153319623407 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 2140872860162634997674630931240018395140896082841573005987718946872243877313090898352812207564697957172614478964852636494202070541811031851669831828520304640) * (204169546142829417960608571170808639062966926845700550650379080474113834124859895549088688618154330937634895225987685822887618116551497636000617201664000000000000000000000 : Int) = (-357059687230932975466289945230979287798267085488145842341286621640568208292708715895961917243062147439356130732087546271866168184051138055817589924888651059875883496649151 : Int) * 2140872860162634997674630931240018395140896082841573005987718946872243877313090898352812207564697957172614478964852636494202070541811031851669831828520304640 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G032082E0LogY * q11EdgeS005G032082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G032082E0LogY) * q11EdgeS005G032082E0LogP6) / ((1 : Rat) - (q11EdgeS005G032082E0LogY ^ 2))))) + ((q11EdgeS005G032082E0LogUp - q11EdgeS005G032082E0LogDown) / q11EdgeS005G032082E0LogDown)) + ((q11EdgeS005G032082E0LogK : Rat) * L2.lo)) = N3.frac (-357059687230932975466289945230979287798267085488145842341286621640568208292708715895961917243062147439356130732087546271866168184051138055817589924888651059875883496649151) (204169546142829417960608571170808639062966926845700550650379080474113834124859895549088688618154330937634895225987685822887618116551497636000617201664000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (204169546142829417960608571170808639062966926845700550650379080474113834124859895549088688618154330937634895225987685822887618116551497636000617201664000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (-1922868936732 : Int) * 204169546142829417960608571170808639062966926845700550650379080474113834124859895549088688618154330937634895225987685822887618116551497636000617201664000000000000000000000 ≤ (-357059687398380123871748765081978134604481511386087730689931580957904798681006417224495344414449747081944938626149200696101807077770857886640500718018062115031002406833729 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (-357059687398380123871748765081978134604481511386087730689931580957904798681006417224495344414449747081944938626149200696101807077770857886640500718018062115031002406833729 : Int) * 1099511627776 < ((-1922868936732 : Int)+1) * 204169546142829417960608571170808639062966926845700550650379080474113834124859895549088688618154330937634895225987685822887618116551497636000617201664000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G032082E0LogY * q11EdgeS005G032082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS005G032082E0LogY) * q11EdgeS005G032082E0LogP6) / ((1 : Rat) - (q11EdgeS005G032082E0LogY ^ 2))))) + ((q11EdgeS005G032082E0LogK : Rat) * L2.hi))) = N3.frac (-1922868936732) 1099511627776 := root129_rdn_cert (-1922868936732 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (204169546142829417960608571170808639062966926845700550650379080474113834124859895549088688618154330937634895225987685822887618116551497636000617201664000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((-1922868935829 : Int)-1) * 204169546142829417960608571170808639062966926845700550650379080474113834124859895549088688618154330937634895225987685822887618116551497636000617201664000000000000000000000 < (-357059687230932975466289945230979287798267085488145842341286621640568208292708715895961917243062147439356130732087546271866168184051138055817589924888651059875883496649151 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (-357059687230932975466289945230979287798267085488145842341286621640568208292708715895961917243062147439356130732087546271866168184051138055817589924888651059875883496649151 : Int) * 1099511627776 ≤ (-1922868935829 : Int) * 204169546142829417960608571170808639062966926845700550650379080474113834124859895549088688618154330937634895225987685822887618116551497636000617201664000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G032082E0LogY * q11EdgeS005G032082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G032082E0LogY) * q11EdgeS005G032082E0LogP6) / ((1 : Rat) - (q11EdgeS005G032082E0LogY ^ 2))))) + ((q11EdgeS005G032082E0LogUp - q11EdgeS005G032082E0LogDown) / q11EdgeS005G032082E0LogDown)) + ((q11EdgeS005G032082E0LogK : Rat) * L2.lo))) = N3.frac (-1922868935829) 1099511627776 := root129_rup_cert (-1922868935829 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G032082E0LogPositive.lo = N3.frac (-480717234183) (274877906944) := by simp only [q11EdgeS005G032082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G032082E0LogPositive.hi = N3.frac (-1922868935829) (1099511627776) := by simp only [q11EdgeS005G032082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (-1922868936732 : Int) * 274877906944 = (-480717234183 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G032082E0LogY * q11EdgeS005G032082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS005G032082E0LogY) * q11EdgeS005G032082E0LogP6) / ((1 : Rat) - (q11EdgeS005G032082E0LogY ^ 2))))) + ((q11EdgeS005G032082E0LogK : Rat) * L2.hi))) = q11EdgeS005G032082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (-1922868935829 : Int) * 1099511627776 = (-1922868935829 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G032082E0LogY * q11EdgeS005G032082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G032082E0LogY) * q11EdgeS005G032082E0LogP6) / ((1 : Rat) - (q11EdgeS005G032082E0LogY ^ 2))))) + ((q11EdgeS005G032082E0LogUp - q11EdgeS005G032082E0LogDown) / q11EdgeS005G032082E0LogDown)) + ((q11EdgeS005G032082E0LogK : Rat) * L2.lo))) = q11EdgeS005G032082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G032082E0LogValue : QI := ⟨((-480717234183 : Rat) / 274877906944), ((-1922868935829 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G032082E0LogValue_exact : logI q11EdgeS005G032082E0LogArgument = q11EdgeS005G032082E0LogValue := by
  refine q11LogI082_exact q11EdgeS005G032082E0LogArgument q11EdgeS005G032082E0LogK q11EdgeS005G032082E0LogPositive q11EdgeS005G032082E0LogValue q11EdgeS005G032082E0LogK_exact q11EdgeS005G032082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082E0LogArgument = N3.frac (6199631141921997948617763280557848424869761) (35635021590241195227939553323391644025000000) := by simp only [q11EdgeS005G032082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (35635021590241195227939553323391644025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 35635021590241195227939553323391644025000000 < (6199631141921997948617763280557848424869761 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G032082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G032082E0LogPositive.lo = N3.frac (-480717234183) (274877906944) := by simp only [q11EdgeS005G032082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G032082E0LogPositive.hi = N3.frac (-1922868935829) (1099511627776) := by simp only [q11EdgeS005G032082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G032082E0LogValue.lo = N3.frac (-480717234183) (274877906944) := by simp only [q11EdgeS005G032082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G032082E0LogValue.hi = N3.frac (-1922868935829) (1099511627776) := by simp only [q11EdgeS005G032082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-480717234183 : Int) * 274877906944 = (-480717234183 : Int) * 274877906944 := by decide +kernel
  have hBridge16 : q11EdgeS005G032082E0LogPositive.lo = q11EdgeS005G032082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-1922868935829 : Int) * 1099511627776 = (-1922868935829 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G032082E0LogPositive.hi = q11EdgeS005G032082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G032082E0AtanMagnitude : Rat := ((385300049115959136319 : Rat) / 2459913619230000000000)
def q11EdgeS005G032082E0AtanReduced : Rat := ((385300049115959136319 : Rat) / 2459913619230000000000)
def q11EdgeS005G032082E0AtanRatio : Rat := ((-918713422766163454724 : Rat) / 10224954526035959136319)
def q11EdgeS005G032082E0AtanDown : Rat := ((-12348906887 : Rat) / 137438953472)
def q11EdgeS005G032082E0AtanUp : Rat := ((-98791255095 : Rat) / 1099511627776)
def q11EdgeS005G032082E0AtanIndex : Nat := 1
theorem q11EdgeS005G032082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G032082E0AtanArgument = q11EdgeS005G032082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS005G032082E0AtanArgument = N3.frac (-385300049115959136319) (2459913619230000000000) := by simp only [q11EdgeS005G032082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (2459913619230000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-385300049115959136319 : Int) * 1 < (0 : Int) * 2459913619230000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G032082E0AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G032082E0AtanArgument) = N3.frac (385300049115959136319) (2459913619230000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-385300049115959136319) (2459913619230000000000))
  have hBridge8 : q11EdgeS005G032082E0AtanMagnitude = N3.frac (385300049115959136319) (2459913619230000000000) := by simp only [q11EdgeS005G032082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (2459913619230000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2459913619230000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (385300049115959136319 : Int) * 2459913619230000000000 = (385300049115959136319 : Int) * 2459913619230000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G032082E0AtanArgument) = q11EdgeS005G032082E0AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G032082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS005G032082E0AtanMagnitude = q11EdgeS005G032082E0AtanReduced := by
  have hBridge1 : q11EdgeS005G032082E0AtanMagnitude = N3.frac (385300049115959136319) (2459913619230000000000) := by simp only [q11EdgeS005G032082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (2459913619230000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (385300049115959136319 : Int) * 1 ≤ (1 : Int) * 2459913619230000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G032082E0AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G032082E0AtanReduced = N3.frac (385300049115959136319) (2459913619230000000000) := by simp only [q11EdgeS005G032082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (2459913619230000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (2459913619230000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (385300049115959136319 : Int) * 2459913619230000000000 = (385300049115959136319 : Int) * 2459913619230000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G032082E0AtanMagnitude = q11EdgeS005G032082E0AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G032082E0AtanIndex_exact : atIdx q11EdgeS005G032082E0AtanReduced = q11EdgeS005G032082E0AtanIndex := by
  have hBridge1 : q11EdgeS005G032082E0AtanReduced = N3.frac (385300049115959136319) (2459913619230000000000) := by simp only [q11EdgeS005G032082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (2459913619230000000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 2459913619230000000000 ≤ (385300049115959136319 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G032082E0AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (2459913619230000000000 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (385300049115959136319 : Int) * 8 < (3 : Int) * 2459913619230000000000 := by decide +kernel
  have hBridge25 : q11EdgeS005G032082E0AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G032082E0AtanIndex]
theorem q11EdgeS005G032082E0AtanRatio_exact : (q11EdgeS005G032082E0AtanReduced - (q11EdgeS005G032082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS005G032082E0AtanReduced * ((q11EdgeS005G032082E0AtanIndex : Rat) / 4)) = q11EdgeS005G032082E0AtanRatio := by
  have hBridge1 : q11EdgeS005G032082E0AtanReduced = N3.frac (385300049115959136319) (2459913619230000000000) := by simp only [q11EdgeS005G032082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G032082E0AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G032082E0AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G032082E0AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G032082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2459913619230000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2459913619230000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((385300049115959136319 : Int) * 4 - (1 : Int) * 2459913619230000000000) * (2459913619230000000000 : Int) = (-229678355691540863681 : Int) * 2459913619230000000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G032082E0AtanReduced - ((q11EdgeS005G032082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (-229678355691540863681) (2459913619230000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2459913619230000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (9839654476920000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (385300049115959136319 : Int) * (1 : Int) * (9839654476920000000000 : Int) = (385300049115959136319 : Int) * 2459913619230000000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G032082E0AtanReduced * ((q11EdgeS005G032082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (385300049115959136319) (9839654476920000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (9839654476920000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9839654476920000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 9839654476920000000000 + (385300049115959136319 : Int) * 1) * (9839654476920000000000 : Int) = (10224954526035959136319 : Int) * 1 * 9839654476920000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G032082E0AtanReduced * ((q11EdgeS005G032082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (10224954526035959136319) (9839654476920000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2459913619230000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (9839654476920000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (10224954526035959136319 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (10224954526035959136319 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-229678355691540863681 : Int) * 9839654476920000000000 * (10224954526035959136319 : Int) = (-918713422766163454724 : Int) * 2459913619230000000000 * (10224954526035959136319 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G032082E0AtanReduced - ((q11EdgeS005G032082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G032082E0AtanReduced * ((q11EdgeS005G032082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-918713422766163454724) (10224954526035959136319) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G032082E0AtanRatio = N3.frac (-918713422766163454724) (10224954526035959136319) := by simp only [q11EdgeS005G032082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (10224954526035959136319 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (10224954526035959136319 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-918713422766163454724 : Int) * 10224954526035959136319 = (-918713422766163454724 : Int) * 10224954526035959136319 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G032082E0AtanReduced - ((q11EdgeS005G032082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G032082E0AtanReduced * ((q11EdgeS005G032082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G032082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G032082E0AtanDown_exact : rdn q11EdgeS005G032082E0AtanRatio = q11EdgeS005G032082E0AtanDown := by
  have hBridge1 : q11EdgeS005G032082E0AtanRatio = N3.frac (-918713422766163454724) (10224954526035959136319) := by simp only [q11EdgeS005G032082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (10224954526035959136319 : Nat) := by decide +kernel
  have hInt3 : (-98791255096 : Int) * 10224954526035959136319 ≤ (-918713422766163454724 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-918713422766163454724 : Int) * 1099511627776 < ((-98791255096 : Int)+1) * 10224954526035959136319 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G032082E0AtanRatio) = N3.frac (-98791255096) 1099511627776 := root129_rdn_cert (-98791255096 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G032082E0AtanDown = N3.frac (-12348906887) (137438953472) := by simp only [q11EdgeS005G032082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-98791255096 : Int) * 137438953472 = (-12348906887 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G032082E0AtanRatio) = q11EdgeS005G032082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G032082E0AtanUp_exact : rup q11EdgeS005G032082E0AtanRatio = q11EdgeS005G032082E0AtanUp := by
  have hBridge1 : q11EdgeS005G032082E0AtanRatio = N3.frac (-918713422766163454724) (10224954526035959136319) := by simp only [q11EdgeS005G032082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (10224954526035959136319 : Nat) := by decide +kernel
  have hInt3 : ((-98791255095 : Int)-1) * 10224954526035959136319 < (-918713422766163454724 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-918713422766163454724 : Int) * 1099511627776 ≤ (-98791255095 : Int) * 10224954526035959136319 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G032082E0AtanRatio) = N3.frac (-98791255095) 1099511627776 := root129_rup_cert (-98791255095 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G032082E0AtanUp = N3.frac (-98791255095) (1099511627776) := by simp only [q11EdgeS005G032082E0AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-98791255095 : Int) * 1099511627776 = (-98791255095 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G032082E0AtanRatio) = q11EdgeS005G032082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G032082E0AtanH0 : Rat := ((8310688607196834137860105022416787111198874153405396666352305628271964868644750966832968650454897559393809737059957 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS005G032082E0AtanH1 : Rat := ((146340338614398558523957690892752685000974248791013371704549801496845867164759822058971601787 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS005G032082E0AtanH2 : Rat := ((4644044717334405011107819022690264320223655832069385260917106854549397 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS005G032082E0AtanH3 : Rat := ((35104042441384535705149294464333243667107689695 : Rat) / (693 * 2 ^ 148))
def q11EdgeS005G032082E0AtanH4 : Rat := ((206411665734530225125703 : Rat) / (99 * 2 ^ 74))
def q11EdgeS005G032082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G032082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G032082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G032082E0AtanP1 : Rat := ((152495501303796030769 : Rat) / (1 * 2 ^ 74))
def q11EdgeS005G032082E0AtanP2 : Rat := ((23254877917896056920152168848999194731361 : Rat) / (1 * 2 ^ 148))
def q11EdgeS005G032082E0AtanP3 : Rat := ((3546264265848135673437611148723049212968098784325769045246609 : Rat) / (1 * 2 ^ 222))
def q11EdgeS005G032082E0AtanP4 : Rat := ((540789346976249647459446325296645952518550814895606869863636135795435580956912321 : Rat) / (1 * 2 ^ 296))
def q11EdgeS005G032082E0AtanP5 : Rat := ((82467942566895682183945799570536356668462455155288808724212802369849964775580813846111346933751204849 : Rat) / (1 * 2 ^ 370))
def q11EdgeS005G032082E0AtanP6 : Rat := ((12575990243231416686886354367921769793030842994881178044369403736266565817339204790326401855486507776887799181897625998881 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS005G032082E0AtanH6_exact : hsum (-q11EdgeS005G032082E0AtanDown ^ 2) 6 0 = q11EdgeS005G032082E0AtanH6 := by
  have hBridge1 : q11EdgeS005G032082E0AtanDown = N3.frac (-12348906887) (137438953472) := by simp only [q11EdgeS005G032082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12348906887 : Int) * (-12348906887 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (152495501303796030769 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G032082E0AtanDown * q11EdgeS005G032082E0AtanDown) = N3.frac (152495501303796030769) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082E0AtanDown ^ 2) = (q11EdgeS005G032082E0AtanDown * q11EdgeS005G032082E0AtanDown) := pow_two q11EdgeS005G032082E0AtanDown
  have hBridge8 : (q11EdgeS005G032082E0AtanDown ^ 2) = N3.frac (152495501303796030769) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082E0AtanDown ^ 2)) = N3.frac (-152495501303796030769) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (152495501303796030769) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082E0AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G032082E0AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G032082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G032082E0AtanH5_exact : hsum (-q11EdgeS005G032082E0AtanDown ^ 2) 5 1 = q11EdgeS005G032082E0AtanH5 := by
  have hBridge1 : q11EdgeS005G032082E0AtanDown = N3.frac (-12348906887) (137438953472) := by simp only [q11EdgeS005G032082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12348906887 : Int) * (-12348906887 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (152495501303796030769 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G032082E0AtanDown * q11EdgeS005G032082E0AtanDown) = N3.frac (152495501303796030769) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082E0AtanDown ^ 2) = (q11EdgeS005G032082E0AtanDown * q11EdgeS005G032082E0AtanDown) := pow_two q11EdgeS005G032082E0AtanDown
  have hBridge8 : (q11EdgeS005G032082E0AtanDown ^ 2) = N3.frac (152495501303796030769) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082E0AtanDown ^ 2)) = N3.frac (-152495501303796030769) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (152495501303796030769) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082E0AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G032082E0AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G032082E0AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G032082E0AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-152495501303796030769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G032082E0AtanDown ^ 2)) * q11EdgeS005G032082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G032082E0AtanDown ^ 2)) * q11EdgeS005G032082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G032082E0AtanDown ^ 2)) * q11EdgeS005G032082E0AtanH6)) = q11EdgeS005G032082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G032082E0AtanDown ^ 2) 5 0 q11EdgeS005G032082E0AtanH6 q11EdgeS005G032082E0AtanH5 q11EdgeS005G032082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a895f22e25b45811 : q11EdgeS005G032082E0AtanH4 = N3.frac (206411665734530225125703) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G032082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082E0AtanH4_exact : hsum (-q11EdgeS005G032082E0AtanDown ^ 2) 4 2 = q11EdgeS005G032082E0AtanH4 := by
  have hBridge1 : q11EdgeS005G032082E0AtanDown = N3.frac (-12348906887) (137438953472) := by simp only [q11EdgeS005G032082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12348906887 : Int) * (-12348906887 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (152495501303796030769 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G032082E0AtanDown * q11EdgeS005G032082E0AtanDown) = N3.frac (152495501303796030769) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082E0AtanDown ^ 2) = (q11EdgeS005G032082E0AtanDown * q11EdgeS005G032082E0AtanDown) := pow_two q11EdgeS005G032082E0AtanDown
  have hBridge8 : (q11EdgeS005G032082E0AtanDown ^ 2) = N3.frac (152495501303796030769) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082E0AtanDown ^ 2)) = N3.frac (-152495501303796030769) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (152495501303796030769) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082E0AtanH4 = N3.frac (206411665734530225125703) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_a895f22e25b45811
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G032082E0AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G032082E0AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-152495501303796030769 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-152495501303796030769 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G032082E0AtanDown ^ 2)) * q11EdgeS005G032082E0AtanH5) = N3.frac (-152495501303796030769) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-152495501303796030769 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (206411665734530225125703 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G032082E0AtanDown ^ 2)) * q11EdgeS005G032082E0AtanH5)) = N3.frac (206411665734530225125703) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (206411665734530225125703 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (206411665734530225125703 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G032082E0AtanDown ^ 2)) * q11EdgeS005G032082E0AtanH5)) = q11EdgeS005G032082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G032082E0AtanDown ^ 2) 4 1 q11EdgeS005G032082E0AtanH5 q11EdgeS005G032082E0AtanH4 q11EdgeS005G032082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6e759e5d761b0f8e : q11EdgeS005G032082E0AtanH3 = N3.frac (35104042441384535705149294464333243667107689695) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G032082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082E0AtanH3_exact : hsum (-q11EdgeS005G032082E0AtanDown ^ 2) 3 3 = q11EdgeS005G032082E0AtanH3 := by
  have hBridge1 : q11EdgeS005G032082E0AtanDown = N3.frac (-12348906887) (137438953472) := by simp only [q11EdgeS005G032082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12348906887 : Int) * (-12348906887 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (152495501303796030769 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G032082E0AtanDown * q11EdgeS005G032082E0AtanDown) = N3.frac (152495501303796030769) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082E0AtanDown ^ 2) = (q11EdgeS005G032082E0AtanDown * q11EdgeS005G032082E0AtanDown) := pow_two q11EdgeS005G032082E0AtanDown
  have hBridge8 : (q11EdgeS005G032082E0AtanDown ^ 2) = N3.frac (152495501303796030769) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082E0AtanDown ^ 2)) = N3.frac (-152495501303796030769) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (152495501303796030769) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082E0AtanH3 = N3.frac (35104042441384535705149294464333243667107689695) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_6e759e5d761b0f8e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G032082E0AtanH4 = N3.frac (206411665734530225125703) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_a895f22e25b45811
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-152495501303796030769 : Int) * (206411665734530225125703 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-31476850441138764434754754220251565480755607 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G032082E0AtanDown ^ 2)) * q11EdgeS005G032082E0AtanH4) = N3.frac (-31476850441138764434754754220251565480755607) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-31476850441138764434754754220251565480755607 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35104042441384535705149294464333243667107689695 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G032082E0AtanDown ^ 2)) * q11EdgeS005G032082E0AtanH4)) = N3.frac (35104042441384535705149294464333243667107689695) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35104042441384535705149294464333243667107689695 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35104042441384535705149294464333243667107689695 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G032082E0AtanDown ^ 2)) * q11EdgeS005G032082E0AtanH4)) = q11EdgeS005G032082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G032082E0AtanDown ^ 2) 3 2 q11EdgeS005G032082E0AtanH4 q11EdgeS005G032082E0AtanH3 q11EdgeS005G032082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_714977c7422e29a7 : q11EdgeS005G032082E0AtanH2 = N3.frac (4644044717334405011107819022690264320223655832069385260917106854549397) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G032082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082E0AtanH2_exact : hsum (-q11EdgeS005G032082E0AtanDown ^ 2) 2 4 = q11EdgeS005G032082E0AtanH2 := by
  have hBridge1 : q11EdgeS005G032082E0AtanDown = N3.frac (-12348906887) (137438953472) := by simp only [q11EdgeS005G032082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12348906887 : Int) * (-12348906887 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (152495501303796030769 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G032082E0AtanDown * q11EdgeS005G032082E0AtanDown) = N3.frac (152495501303796030769) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082E0AtanDown ^ 2) = (q11EdgeS005G032082E0AtanDown * q11EdgeS005G032082E0AtanDown) := pow_two q11EdgeS005G032082E0AtanDown
  have hBridge8 : (q11EdgeS005G032082E0AtanDown ^ 2) = N3.frac (152495501303796030769) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082E0AtanDown ^ 2)) = N3.frac (-152495501303796030769) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (152495501303796030769) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082E0AtanH2 = N3.frac (4644044717334405011107819022690264320223655832069385260917106854549397) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_714977c7422e29a7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G032082E0AtanH3 = N3.frac (35104042441384535705149294464333243667107689695) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_6e759e5d761b0f8e
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-152495501303796030769 : Int) * (35104042441384535705149294464333243667107689695 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-5353208549888666663648268227177338796795887827153784286818724225455 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G032082E0AtanDown ^ 2)) * q11EdgeS005G032082E0AtanH3) = N3.frac (-5353208549888666663648268227177338796795887827153784286818724225455) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-5353208549888666663648268227177338796795887827153784286818724225455 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4644044717334405011107819022690264320223655832069385260917106854549397 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G032082E0AtanDown ^ 2)) * q11EdgeS005G032082E0AtanH3)) = N3.frac (4644044717334405011107819022690264320223655832069385260917106854549397) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4644044717334405011107819022690264320223655832069385260917106854549397 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4644044717334405011107819022690264320223655832069385260917106854549397 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G032082E0AtanDown ^ 2)) * q11EdgeS005G032082E0AtanH3)) = q11EdgeS005G032082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G032082E0AtanDown ^ 2) 2 3 q11EdgeS005G032082E0AtanH3 q11EdgeS005G032082E0AtanH2 q11EdgeS005G032082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e3f330ca5cb0d46c : q11EdgeS005G032082E0AtanH1 = N3.frac (146340338614398558523957690892752685000974248791013371704549801496845867164759822058971601787) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G032082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082E0AtanH1_exact : hsum (-q11EdgeS005G032082E0AtanDown ^ 2) 1 5 = q11EdgeS005G032082E0AtanH1 := by
  have hBridge1 : q11EdgeS005G032082E0AtanDown = N3.frac (-12348906887) (137438953472) := by simp only [q11EdgeS005G032082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12348906887 : Int) * (-12348906887 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (152495501303796030769 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G032082E0AtanDown * q11EdgeS005G032082E0AtanDown) = N3.frac (152495501303796030769) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082E0AtanDown ^ 2) = (q11EdgeS005G032082E0AtanDown * q11EdgeS005G032082E0AtanDown) := pow_two q11EdgeS005G032082E0AtanDown
  have hBridge8 : (q11EdgeS005G032082E0AtanDown ^ 2) = N3.frac (152495501303796030769) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082E0AtanDown ^ 2)) = N3.frac (-152495501303796030769) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (152495501303796030769) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082E0AtanH1 = N3.frac (146340338614398558523957690892752685000974248791013371704549801496845867164759822058971601787) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_e3f330ca5cb0d46c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G032082E0AtanH2 = N3.frac (4644044717334405011107819022690264320223655832069385260917106854549397) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_714977c7422e29a7
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-152495501303796030769 : Int) * (4644044717334405011107819022690264320223655832069385260917106854549397 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-708195927247155828545732239299300999928625876746401388246587190923532911906046418642396293 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G032082E0AtanDown ^ 2)) * q11EdgeS005G032082E0AtanH2) = N3.frac (-708195927247155828545732239299300999928625876746401388246587190923532911906046418642396293) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-708195927247155828545732239299300999928625876746401388246587190923532911906046418642396293 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (146340338614398558523957690892752685000974248791013371704549801496845867164759822058971601787 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G032082E0AtanDown ^ 2)) * q11EdgeS005G032082E0AtanH2)) = N3.frac (146340338614398558523957690892752685000974248791013371704549801496845867164759822058971601787) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (146340338614398558523957690892752685000974248791013371704549801496845867164759822058971601787 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (146340338614398558523957690892752685000974248791013371704549801496845867164759822058971601787 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G032082E0AtanDown ^ 2)) * q11EdgeS005G032082E0AtanH2)) = q11EdgeS005G032082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G032082E0AtanDown ^ 2) 1 4 q11EdgeS005G032082E0AtanH2 q11EdgeS005G032082E0AtanH1 q11EdgeS005G032082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2afc89b1c31be1c3 : q11EdgeS005G032082E0AtanH0 = N3.frac (8310688607196834137860105022416787111198874153405396666352305628271964868644750966832968650454897559393809737059957) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G032082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082E0AtanH0_exact : hsum (-q11EdgeS005G032082E0AtanDown ^ 2) 0 6 = q11EdgeS005G032082E0AtanH0 := by
  have hBridge1 : q11EdgeS005G032082E0AtanDown = N3.frac (-12348906887) (137438953472) := by simp only [q11EdgeS005G032082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12348906887 : Int) * (-12348906887 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (152495501303796030769 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G032082E0AtanDown * q11EdgeS005G032082E0AtanDown) = N3.frac (152495501303796030769) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082E0AtanDown ^ 2) = (q11EdgeS005G032082E0AtanDown * q11EdgeS005G032082E0AtanDown) := pow_two q11EdgeS005G032082E0AtanDown
  have hBridge8 : (q11EdgeS005G032082E0AtanDown ^ 2) = N3.frac (152495501303796030769) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082E0AtanDown ^ 2)) = N3.frac (-152495501303796030769) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (152495501303796030769) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082E0AtanH0 = N3.frac (8310688607196834137860105022416787111198874153405396666352305628271964868644750966832968650454897559393809737059957) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_2afc89b1c31be1c3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G032082E0AtanH1 = N3.frac (146340338614398558523957690892752685000974248791013371704549801496845867164759822058971601787) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_e3f330ca5cb0d46c
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-152495501303796030769 : Int) * (146340338614398558523957690892752685000974248791013371704549801496845867164759822058971601787 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-22316243297969968008234451887266955854427639329147566096475905279757905905898127927189587654003361955980667384203 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G032082E0AtanDown ^ 2)) * q11EdgeS005G032082E0AtanH1) = N3.frac (-22316243297969968008234451887266955854427639329147566096475905279757905905898127927189587654003361955980667384203) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-22316243297969968008234451887266955854427639329147566096475905279757905905898127927189587654003361955980667384203 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8310688607196834137860105022416787111198874153405396666352305628271964868644750966832968650454897559393809737059957 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G032082E0AtanDown ^ 2)) * q11EdgeS005G032082E0AtanH1)) = N3.frac (8310688607196834137860105022416787111198874153405396666352305628271964868644750966832968650454897559393809737059957) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8310688607196834137860105022416787111198874153405396666352305628271964868644750966832968650454897559393809737059957 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8310688607196834137860105022416787111198874153405396666352305628271964868644750966832968650454897559393809737059957 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G032082E0AtanDown ^ 2)) * q11EdgeS005G032082E0AtanH1)) = q11EdgeS005G032082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G032082E0AtanDown ^ 2) 0 5 q11EdgeS005G032082E0AtanH1 q11EdgeS005G032082E0AtanH0 q11EdgeS005G032082E0AtanH1_exact hBridge33
theorem q11EdgeS005G032082E0AtanP0_exact : (q11EdgeS005G032082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G032082E0AtanP0 := by
  have hBridge1 : q11EdgeS005G032082E0AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G032082E0AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G032082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b1eb283a56a7192b : q11EdgeS005G032082E0AtanP1 = N3.frac (152495501303796030769) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G032082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082E0AtanP1_exact : (q11EdgeS005G032082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G032082E0AtanP1 := by
  have hBridge1 : q11EdgeS005G032082E0AtanP1 = N3.frac (152495501303796030769) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_b1eb283a56a7192b
  have hBridge2 : q11EdgeS005G032082E0AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G032082E0AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082E0AtanDown = N3.frac (-12348906887) (137438953472) := by simp only [q11EdgeS005G032082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12348906887 : Int) * (-12348906887 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (152495501303796030769 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G032082E0AtanDown * q11EdgeS005G032082E0AtanDown) = N3.frac (152495501303796030769) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082E0AtanDown ^ 2) = (q11EdgeS005G032082E0AtanDown * q11EdgeS005G032082E0AtanDown) := pow_two q11EdgeS005G032082E0AtanDown
  have hBridge10 : (q11EdgeS005G032082E0AtanDown ^ 2) = N3.frac (152495501303796030769) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (152495501303796030769 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (152495501303796030769 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G032082E0AtanP0 * (q11EdgeS005G032082E0AtanDown ^ 2)) = N3.frac (152495501303796030769) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (152495501303796030769 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (152495501303796030769 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082E0AtanP0 * (q11EdgeS005G032082E0AtanDown ^ 2)) = q11EdgeS005G032082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082E0AtanDown ^ 2) 0 q11EdgeS005G032082E0AtanP0 q11EdgeS005G032082E0AtanP1 q11EdgeS005G032082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_89cc323d72e37313 : q11EdgeS005G032082E0AtanP2 = N3.frac (23254877917896056920152168848999194731361) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G032082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082E0AtanP2_exact : (q11EdgeS005G032082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G032082E0AtanP2 := by
  have hBridge1 : q11EdgeS005G032082E0AtanP2 = N3.frac (23254877917896056920152168848999194731361) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_89cc323d72e37313
  have hBridge2 : q11EdgeS005G032082E0AtanP1 = N3.frac (152495501303796030769) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_b1eb283a56a7192b
  have hBridge3 : q11EdgeS005G032082E0AtanDown = N3.frac (-12348906887) (137438953472) := by simp only [q11EdgeS005G032082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12348906887 : Int) * (-12348906887 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (152495501303796030769 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G032082E0AtanDown * q11EdgeS005G032082E0AtanDown) = N3.frac (152495501303796030769) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082E0AtanDown ^ 2) = (q11EdgeS005G032082E0AtanDown * q11EdgeS005G032082E0AtanDown) := pow_two q11EdgeS005G032082E0AtanDown
  have hBridge10 : (q11EdgeS005G032082E0AtanDown ^ 2) = N3.frac (152495501303796030769) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (152495501303796030769 : Int) * (152495501303796030769 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (23254877917896056920152168848999194731361 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G032082E0AtanP1 * (q11EdgeS005G032082E0AtanDown ^ 2)) = N3.frac (23254877917896056920152168848999194731361) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23254877917896056920152168848999194731361 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (23254877917896056920152168848999194731361 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082E0AtanP1 * (q11EdgeS005G032082E0AtanDown ^ 2)) = q11EdgeS005G032082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082E0AtanDown ^ 2) 1 q11EdgeS005G032082E0AtanP1 q11EdgeS005G032082E0AtanP2 q11EdgeS005G032082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_023868e358dc9e26 : q11EdgeS005G032082E0AtanP3 = N3.frac (3546264265848135673437611148723049212968098784325769045246609) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G032082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082E0AtanP3_exact : (q11EdgeS005G032082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G032082E0AtanP3 := by
  have hBridge1 : q11EdgeS005G032082E0AtanP3 = N3.frac (3546264265848135673437611148723049212968098784325769045246609) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_023868e358dc9e26
  have hBridge2 : q11EdgeS005G032082E0AtanP2 = N3.frac (23254877917896056920152168848999194731361) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_89cc323d72e37313
  have hBridge3 : q11EdgeS005G032082E0AtanDown = N3.frac (-12348906887) (137438953472) := by simp only [q11EdgeS005G032082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12348906887 : Int) * (-12348906887 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (152495501303796030769 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G032082E0AtanDown * q11EdgeS005G032082E0AtanDown) = N3.frac (152495501303796030769) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082E0AtanDown ^ 2) = (q11EdgeS005G032082E0AtanDown * q11EdgeS005G032082E0AtanDown) := pow_two q11EdgeS005G032082E0AtanDown
  have hBridge10 : (q11EdgeS005G032082E0AtanDown ^ 2) = N3.frac (152495501303796030769) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23254877917896056920152168848999194731361 : Int) * (152495501303796030769 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (3546264265848135673437611148723049212968098784325769045246609 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G032082E0AtanP2 * (q11EdgeS005G032082E0AtanDown ^ 2)) = N3.frac (3546264265848135673437611148723049212968098784325769045246609) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3546264265848135673437611148723049212968098784325769045246609 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (3546264265848135673437611148723049212968098784325769045246609 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082E0AtanP2 * (q11EdgeS005G032082E0AtanDown ^ 2)) = q11EdgeS005G032082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082E0AtanDown ^ 2) 2 q11EdgeS005G032082E0AtanP2 q11EdgeS005G032082E0AtanP3 q11EdgeS005G032082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e6b86162cbbb4170 : q11EdgeS005G032082E0AtanP4 = N3.frac (540789346976249647459446325296645952518550814895606869863636135795435580956912321) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G032082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082E0AtanP4_exact : (q11EdgeS005G032082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G032082E0AtanP4 := by
  have hBridge1 : q11EdgeS005G032082E0AtanP4 = N3.frac (540789346976249647459446325296645952518550814895606869863636135795435580956912321) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_e6b86162cbbb4170
  have hBridge2 : q11EdgeS005G032082E0AtanP3 = N3.frac (3546264265848135673437611148723049212968098784325769045246609) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_023868e358dc9e26
  have hBridge3 : q11EdgeS005G032082E0AtanDown = N3.frac (-12348906887) (137438953472) := by simp only [q11EdgeS005G032082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12348906887 : Int) * (-12348906887 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (152495501303796030769 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G032082E0AtanDown * q11EdgeS005G032082E0AtanDown) = N3.frac (152495501303796030769) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082E0AtanDown ^ 2) = (q11EdgeS005G032082E0AtanDown * q11EdgeS005G032082E0AtanDown) := pow_two q11EdgeS005G032082E0AtanDown
  have hBridge10 : (q11EdgeS005G032082E0AtanDown ^ 2) = N3.frac (152495501303796030769) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3546264265848135673437611148723049212968098784325769045246609 : Int) * (152495501303796030769 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (540789346976249647459446325296645952518550814895606869863636135795435580956912321 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G032082E0AtanP3 * (q11EdgeS005G032082E0AtanDown ^ 2)) = N3.frac (540789346976249647459446325296645952518550814895606869863636135795435580956912321) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (540789346976249647459446325296645952518550814895606869863636135795435580956912321 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (540789346976249647459446325296645952518550814895606869863636135795435580956912321 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082E0AtanP3 * (q11EdgeS005G032082E0AtanDown ^ 2)) = q11EdgeS005G032082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082E0AtanDown ^ 2) 3 q11EdgeS005G032082E0AtanP3 q11EdgeS005G032082E0AtanP4 q11EdgeS005G032082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_338c49733e7906d4 : q11EdgeS005G032082E0AtanP5 = N3.frac (82467942566895682183945799570536356668462455155288808724212802369849964775580813846111346933751204849) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G032082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082E0AtanP5_exact : (q11EdgeS005G032082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G032082E0AtanP5 := by
  have hBridge1 : q11EdgeS005G032082E0AtanP5 = N3.frac (82467942566895682183945799570536356668462455155288808724212802369849964775580813846111346933751204849) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_338c49733e7906d4
  have hBridge2 : q11EdgeS005G032082E0AtanP4 = N3.frac (540789346976249647459446325296645952518550814895606869863636135795435580956912321) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_e6b86162cbbb4170
  have hBridge3 : q11EdgeS005G032082E0AtanDown = N3.frac (-12348906887) (137438953472) := by simp only [q11EdgeS005G032082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12348906887 : Int) * (-12348906887 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (152495501303796030769 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G032082E0AtanDown * q11EdgeS005G032082E0AtanDown) = N3.frac (152495501303796030769) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082E0AtanDown ^ 2) = (q11EdgeS005G032082E0AtanDown * q11EdgeS005G032082E0AtanDown) := pow_two q11EdgeS005G032082E0AtanDown
  have hBridge10 : (q11EdgeS005G032082E0AtanDown ^ 2) = N3.frac (152495501303796030769) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (540789346976249647459446325296645952518550814895606869863636135795435580956912321 : Int) * (152495501303796030769 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (82467942566895682183945799570536356668462455155288808724212802369849964775580813846111346933751204849 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G032082E0AtanP4 * (q11EdgeS005G032082E0AtanDown ^ 2)) = N3.frac (82467942566895682183945799570536356668462455155288808724212802369849964775580813846111346933751204849) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (82467942566895682183945799570536356668462455155288808724212802369849964775580813846111346933751204849 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (82467942566895682183945799570536356668462455155288808724212802369849964775580813846111346933751204849 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082E0AtanP4 * (q11EdgeS005G032082E0AtanDown ^ 2)) = q11EdgeS005G032082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082E0AtanDown ^ 2) 4 q11EdgeS005G032082E0AtanP4 q11EdgeS005G032082E0AtanP5 q11EdgeS005G032082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d1e218fe3f40ab1b : q11EdgeS005G032082E0AtanP6 = N3.frac (12575990243231416686886354367921769793030842994881178044369403736266565817339204790326401855486507776887799181897625998881) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS005G032082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082E0AtanP6_exact : (q11EdgeS005G032082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G032082E0AtanP6 := by
  have hBridge1 : q11EdgeS005G032082E0AtanP6 = N3.frac (12575990243231416686886354367921769793030842994881178044369403736266565817339204790326401855486507776887799181897625998881) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_d1e218fe3f40ab1b
  have hBridge2 : q11EdgeS005G032082E0AtanP5 = N3.frac (82467942566895682183945799570536356668462455155288808724212802369849964775580813846111346933751204849) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_338c49733e7906d4
  have hBridge3 : q11EdgeS005G032082E0AtanDown = N3.frac (-12348906887) (137438953472) := by simp only [q11EdgeS005G032082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12348906887 : Int) * (-12348906887 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (152495501303796030769 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G032082E0AtanDown * q11EdgeS005G032082E0AtanDown) = N3.frac (152495501303796030769) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082E0AtanDown ^ 2) = (q11EdgeS005G032082E0AtanDown * q11EdgeS005G032082E0AtanDown) := pow_two q11EdgeS005G032082E0AtanDown
  have hBridge10 : (q11EdgeS005G032082E0AtanDown ^ 2) = N3.frac (152495501303796030769) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (82467942566895682183945799570536356668462455155288808724212802369849964775580813846111346933751204849 : Int) * (152495501303796030769 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (12575990243231416686886354367921769793030842994881178044369403736266565817339204790326401855486507776887799181897625998881 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G032082E0AtanP5 * (q11EdgeS005G032082E0AtanDown ^ 2)) = N3.frac (12575990243231416686886354367921769793030842994881178044369403736266565817339204790326401855486507776887799181897625998881) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12575990243231416686886354367921769793030842994881178044369403736266565817339204790326401855486507776887799181897625998881 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (12575990243231416686886354367921769793030842994881178044369403736266565817339204790326401855486507776887799181897625998881 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082E0AtanP5 * (q11EdgeS005G032082E0AtanDown ^ 2)) = q11EdgeS005G032082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082E0AtanDown ^ 2) 5 q11EdgeS005G032082E0AtanP5 q11EdgeS005G032082E0AtanP6 q11EdgeS005G032082E0AtanP5_exact hBridge19
def q11EdgeS005G032082E0AtanSeries : QI := ⟨((-25201625725231396206418135184820788974898223568525696652550998201655590000858123485919474177417049445730414214089598840384717318400945090996137482783 : Rat) / (45045 * 2 ^ 481)), ((-25201625724974535211022549100305233535701786710716006406751772386907190300717430443209193571832217010315271704950298200405498954951181208734801995233 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS005G032082E0AtanShifted : QI := ⟨((4167152749850153031276332009899742707594134565809520535837801763989865728597193456957839080714334762187260784172344792433720042206699981009723669532448075131475473 : Rat) / (4295825958251953125 * 2 ^ 481)), ((4167152749874649204749505412524968816092400122781435108626899380957426897468357392017918663451816623764144029906490970044384026495794803662029015430875481752119791 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS005G032082E0AtanPositive : QI := ⟨((4167152749850153031276332009899742707594134565809520535837801763989865728597193456957839080714334762187260784172344792433720042206699981009723669532448075131475473 : Rat) / (4295825958251953125 * 2 ^ 481)), ((4167152749874649204749505412524968816092400122781435108626899380957426897468357392017918663451816623764144029906490970044384026495794803662029015430875481752119791 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS005G032082E0AtanValue : QI := ⟨((-170830201961 : Rat) / 1099511627776), ((-170830201959 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_d6dc51ce9765828f : q11EdgeS005G032082E0AtanSeries.lo = N3.frac (-25201625725231396206418135184820788974898223568525696652550998201655590000858123485919474177417049445730414214089598840384717318400945090996137482783) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G032082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5d498bec1c687f08 : q11EdgeS005G032082E0AtanSeries.hi = N3.frac (-25201625724974535211022549100305233535701786710716006406751772386907190300717430443209193571832217010315271704950298200405498954951181208734801995233) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G032082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082E0AtanSeries_exact : atser q11EdgeS005G032082E0AtanRatio = q11EdgeS005G032082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G032082E0AtanRatio q11EdgeS005G032082E0AtanDown q11EdgeS005G032082E0AtanUp q11EdgeS005G032082E0AtanH0 q11EdgeS005G032082E0AtanP6 q11EdgeS005G032082E0AtanSeries
    q11EdgeS005G032082E0AtanDown_exact q11EdgeS005G032082E0AtanUp_exact q11EdgeS005G032082E0AtanH0_exact q11EdgeS005G032082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082E0AtanDown = N3.frac (-12348906887) (137438953472) := by simp only [q11EdgeS005G032082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G032082E0AtanUp = N3.frac (-98791255095) (1099511627776) := by simp only [q11EdgeS005G032082E0AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G032082E0AtanH0 = N3.frac (8310688607196834137860105022416787111198874153405396666352305628271964868644750966832968650454897559393809737059957) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_2afc89b1c31be1c3
  have hBridge7 : q11EdgeS005G032082E0AtanP6 = N3.frac (12575990243231416686886354367921769793030842994881178044369403736266565817339204790326401855486507776887799181897625998881) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_d1e218fe3f40ab1b
  have hInt8 : 0 < (137438953472 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-12348906887 : Int) * 1 < (0 : Int) * 137438953472 := by decide +kernel
  have hBridge11 : q11EdgeS005G032082E0AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-12348906887 : Int) * (8310688607196834137860105022416787111198874153405396666352305628271964868644750966832968650454897559393809737059957 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (-102627919777125422849617358353865951741896611859634197396084828141296528875429215570723555146257580154077708607147362129223859 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G032082E0AtanDown * q11EdgeS005G032082E0AtanH0) = N3.frac (-102627919777125422849617358353865951741896611859634197396084828141296528875429215570723555146257580154077708607147362129223859) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G032082E0AtanDown) = N3.frac (12348906887) (137438953472) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-12348906887) (137438953472))
  have hInt18 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (12348906887 : Int) * (12575990243231416686886354367921769793030842994881178044369403736266565817339204790326401855486507776887799181897625998881 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (155299732525485246659457624040351674874387141662903885298786521370865726289578890050365094851146914621588802743608559426531835193447 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G032082E0AtanDown) * q11EdgeS005G032082E0AtanP6) = N3.frac (155299732525485246659457624040351674874387141662903885298786521370865726289578890050365094851146914621588802743608559426531835193447) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (155299732525485246659457624040351674874387141662903885298786521370865726289578890050365094851146914621588802743608559426531835193447 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (155299732525485246659457624040351674874387141662903885298786521370865726289578890050365094851146914621588802743608559426531835193447 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G032082E0AtanDown) * q11EdgeS005G032082E0AtanP6) / (13 : Rat)) = N3.frac (155299732525485246659457624040351674874387141662903885298786521370865726289578890050365094851146914621588802743608559426531835193447) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-102627919777125422849617358353865951741896611859634197396084828141296528875429215570723555146257580154077708607147362129223859 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (155299732525485246659457624040351674874387141662903885298786521370865726289578890050365094851146914621588802743608559426531835193447 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (-25201625725231396206418135184820788974898223568525696652550998201655590000858123485919474177417049445730414214089598840384717318400945090996137482783 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G032082E0AtanDown * q11EdgeS005G032082E0AtanH0) - (((-q11EdgeS005G032082E0AtanDown) * q11EdgeS005G032082E0AtanP6) / (13 : Rat))) = N3.frac (-25201625725231396206418135184820788974898223568525696652550998201655590000858123485919474177417049445730414214089598840384717318400945090996137482783) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-102627919777125422849617358353865951741896611859634197396084828141296528875429215570723555146257580154077708607147362129223859 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (155299732525485246659457624040351674874387141662903885298786521370865726289578890050365094851146914621588802743608559426531835193447 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (-25201625725230319979271733572061438933563623931418817149659274277730469410265023386436287395709000415623095765971271229981704111084119225378246895073 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G032082E0AtanDown * q11EdgeS005G032082E0AtanH0) + (((-q11EdgeS005G032082E0AtanDown) * q11EdgeS005G032082E0AtanP6) / (13 : Rat))) = N3.frac (-25201625725230319979271733572061438933563623931418817149659274277730469410265023386436287395709000415623095765971271229981704111084119225378246895073) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-98791255095 : Int) * 137438953472 - (-12348906887 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := by decide +kernel
  have hBridge44 : (q11EdgeS005G032082E0AtanUp - q11EdgeS005G032082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-25201625725230319979271733572061438933563623931418817149659274277730469410265023386436287395709000415623095765971271229981704111084119225378246895073 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (-25201625724974535211022549100305233535701786710716006406751772386907190300717430443209193571832217010315271704950298200405498954951181208734801995233 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G032082E0AtanDown * q11EdgeS005G032082E0AtanH0) + (((-q11EdgeS005G032082E0AtanDown) * q11EdgeS005G032082E0AtanP6) / (13 : Rat))) + (q11EdgeS005G032082E0AtanUp - q11EdgeS005G032082E0AtanDown)) = N3.frac (-25201625724974535211022549100305233535701786710716006406751772386907190300717430443209193571832217010315271704950298200405498954951181208734801995233) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G032082E0AtanSeries.lo = N3.frac (-25201625725231396206418135184820788974898223568525696652550998201655590000858123485919474177417049445730414214089598840384717318400945090996137482783) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d6dc51ce9765828f
  have hBridge53 : q11EdgeS005G032082E0AtanSeries.hi = N3.frac (-25201625724974535211022549100305233535701786710716006406751772386907190300717430443209193571832217010315271704950298200405498954951181208734801995233) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5d498bec1c687f08
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-25201625725231396206418135184820788974898223568525696652550998201655590000858123485919474177417049445730414214089598840384717318400945090996137482783 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (-25201625725231396206418135184820788974898223568525696652550998201655590000858123485919474177417049445730414214089598840384717318400945090996137482783 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G032082E0AtanDown * q11EdgeS005G032082E0AtanH0) - (((-q11EdgeS005G032082E0AtanDown) * q11EdgeS005G032082E0AtanP6) / (13 : Rat))) = q11EdgeS005G032082E0AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-25201625724974535211022549100305233535701786710716006406751772386907190300717430443209193571832217010315271704950298200405498954951181208734801995233 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (-25201625724974535211022549100305233535701786710716006406751772386907190300717430443209193571832217010315271704950298200405498954951181208734801995233 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G032082E0AtanDown * q11EdgeS005G032082E0AtanH0) + (((-q11EdgeS005G032082E0AtanDown) * q11EdgeS005G032082E0AtanP6) / (13 : Rat))) + (q11EdgeS005G032082E0AtanUp - q11EdgeS005G032082E0AtanDown)) = q11EdgeS005G032082E0AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_2d59374537c1e172 : q11EdgeS005G032082E0AtanShifted.lo = N3.frac (4167152749850153031276332009899742707594134565809520535837801763989865728597193456957839080714334762187260784172344792433720042206699981009723669532448075131475473) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G032082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a194c2fcab75a0c3 : q11EdgeS005G032082E0AtanShifted.hi = N3.frac (4167152749874649204749505412524968816092400122781435108626899380957426897468357392017918663451816623764144029906490970044384026495794803662029015430875481752119791) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G032082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082E0AtanShifted_exact : atanS q11EdgeS005G032082E0AtanReduced = q11EdgeS005G032082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G032082E0AtanReduced q11EdgeS005G032082E0AtanRatio q11EdgeS005G032082E0AtanIndex q11EdgeS005G032082E0AtanSeries q11EdgeS005G032082E0AtanShifted
    q11EdgeS005G032082E0AtanIndex_exact q11EdgeS005G032082E0AtanRatio_exact q11EdgeS005G032082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G032082E0AtanSeries.lo = N3.frac (-25201625725231396206418135184820788974898223568525696652550998201655590000858123485919474177417049445730414214089598840384717318400945090996137482783) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d6dc51ce9765828f
  have hBridge9 : q11EdgeS005G032082E0AtanSeries.hi = N3.frac (-25201625724974535211022549100305233535701786710716006406751772386907190300717430443209193571832217010315271704950298200405498954951181208734801995233) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5d498bec1c687f08
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (-25201625725231396206418135184820788974898223568525696652550998201655590000858123485919474177417049445730414214089598840384717318400945090996137482783 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (4167152749850153031276332009899742707594134565809520535837801763989865728597193456957839080714334762187260784172344792433720042206699981009723669532448075131475473 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G032082E0AtanSeries.lo) = N3.frac (4167152749850153031276332009899742707594134565809520535837801763989865728597193456957839080714334762187260784172344792433720042206699981009723669532448075131475473) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (-25201625724974535211022549100305233535701786710716006406751772386907190300717430443209193571832217010315271704950298200405498954951181208734801995233 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (4167152749874649204749505412524968816092400122781435108626899380957426897468357392017918663451816623764144029906490970044384026495794803662029015430875481752119791 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G032082E0AtanSeries.hi) = N3.frac (4167152749874649204749505412524968816092400122781435108626899380957426897468357392017918663451816623764144029906490970044384026495794803662029015430875481752119791) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G032082E0AtanShifted.lo = N3.frac (4167152749850153031276332009899742707594134565809520535837801763989865728597193456957839080714334762187260784172344792433720042206699981009723669532448075131475473) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_2d59374537c1e172
  have hBridge21 : q11EdgeS005G032082E0AtanShifted.hi = N3.frac (4167152749874649204749505412524968816092400122781435108626899380957426897468357392017918663451816623764144029906490970044384026495794803662029015430875481752119791) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a194c2fcab75a0c3
  have hInt22 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (4167152749850153031276332009899742707594134565809520535837801763989865728597193456957839080714334762187260784172344792433720042206699981009723669532448075131475473 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (4167152749850153031276332009899742707594134565809520535837801763989865728597193456957839080714334762187260784172344792433720042206699981009723669532448075131475473 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G032082E0AtanSeries.lo) = q11EdgeS005G032082E0AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (4167152749874649204749505412524968816092400122781435108626899380957426897468357392017918663451816623764144029906490970044384026495794803662029015430875481752119791 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (4167152749874649204749505412524968816092400122781435108626899380957426897468357392017918663451816623764144029906490970044384026495794803662029015430875481752119791 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G032082E0AtanSeries.hi) = q11EdgeS005G032082E0AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G032082E0AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_a433805aff0752c5 : q11EdgeS005G032082E0AtanPositive.lo = N3.frac (4167152749850153031276332009899742707594134565809520535837801763989865728597193456957839080714334762187260784172344792433720042206699981009723669532448075131475473) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G032082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4110e716bb796439 : q11EdgeS005G032082E0AtanPositive.hi = N3.frac (4167152749874649204749505412524968816092400122781435108626899380957426897468357392017918663451816623764144029906490970044384026495794803662029015430875481752119791) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G032082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082E0AtanPositive_exact : atanP q11EdgeS005G032082E0AtanMagnitude = q11EdgeS005G032082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G032082E0AtanMagnitude q11EdgeS005G032082E0AtanReduced q11EdgeS005G032082E0AtanShifted q11EdgeS005G032082E0AtanPositive
    q11EdgeS005G032082E0AtanReduced_exact q11EdgeS005G032082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082E0AtanMagnitude = N3.frac (385300049115959136319) (2459913619230000000000) := by simp only [q11EdgeS005G032082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (2459913619230000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (385300049115959136319 : Int) * 1 ≤ (1 : Int) * 2459913619230000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G032082E0AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G032082E0AtanShifted.lo = N3.frac (4167152749850153031276332009899742707594134565809520535837801763989865728597193456957839080714334762187260784172344792433720042206699981009723669532448075131475473) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_2d59374537c1e172
  have hBridge10 : q11EdgeS005G032082E0AtanShifted.hi = N3.frac (4167152749874649204749505412524968816092400122781435108626899380957426897468357392017918663451816623764144029906490970044384026495794803662029015430875481752119791) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a194c2fcab75a0c3
  have hBridge11 : q11EdgeS005G032082E0AtanPositive.lo = N3.frac (4167152749850153031276332009899742707594134565809520535837801763989865728597193456957839080714334762187260784172344792433720042206699981009723669532448075131475473) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a433805aff0752c5
  have hBridge12 : q11EdgeS005G032082E0AtanPositive.hi = N3.frac (4167152749874649204749505412524968816092400122781435108626899380957426897468357392017918663451816623764144029906490970044384026495794803662029015430875481752119791) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_4110e716bb796439
  have hInt13 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (4167152749850153031276332009899742707594134565809520535837801763989865728597193456957839080714334762187260784172344792433720042206699981009723669532448075131475473 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (4167152749850153031276332009899742707594134565809520535837801763989865728597193456957839080714334762187260784172344792433720042206699981009723669532448075131475473 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G032082E0AtanShifted.lo = q11EdgeS005G032082E0AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (4167152749874649204749505412524968816092400122781435108626899380957426897468357392017918663451816623764144029906490970044384026495794803662029015430875481752119791 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (4167152749874649204749505412524968816092400122781435108626899380957426897468357392017918663451816623764144029906490970044384026495794803662029015430875481752119791 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G032082E0AtanShifted.hi = q11EdgeS005G032082E0AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G032082E0AtanValue_exact : atanI q11EdgeS005G032082E0AtanArgument = q11EdgeS005G032082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G032082E0AtanArgument q11EdgeS005G032082E0AtanMagnitude q11EdgeS005G032082E0AtanPositive q11EdgeS005G032082E0AtanValue
    q11EdgeS005G032082E0AtanMagnitude_exact q11EdgeS005G032082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082E0AtanArgument = N3.frac (-385300049115959136319) (2459913619230000000000) := by simp only [q11EdgeS005G032082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (2459913619230000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-385300049115959136319 : Int) * 1 < (0 : Int) * 2459913619230000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G032082E0AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G032082E0AtanPositive.lo = N3.frac (4167152749850153031276332009899742707594134565809520535837801763989865728597193456957839080714334762187260784172344792433720042206699981009723669532448075131475473) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a433805aff0752c5
  have hBridge10 : q11EdgeS005G032082E0AtanPositive.hi = N3.frac (4167152749874649204749505412524968816092400122781435108626899380957426897468357392017918663451816623764144029906490970044384026495794803662029015430875481752119791) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_4110e716bb796439
  have hBridge11 : (-q11EdgeS005G032082E0AtanPositive.hi) = N3.frac (-4167152749874649204749505412524968816092400122781435108626899380957426897468357392017918663451816623764144029906490970044384026495794803662029015430875481752119791) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (4167152749874649204749505412524968816092400122781435108626899380957426897468357392017918663451816623764144029906490970044384026495794803662029015430875481752119791) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-170830201961 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) ≤ (-4167152749874649204749505412524968816092400122781435108626899380957426897468357392017918663451816623764144029906490970044384026495794803662029015430875481752119791 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3162718964389731085654999605082226404080782849558067692898580536234272415113523055808535526574611099011389388933184652671843932093464433974901049958584059045085184 rfl
  have hInt14 : (-4167152749874649204749505412524968816092400122781435108626899380957426897468357392017918663451816623764144029906490970044384026495794803662029015430875481752119791 : Int) * 1099511627776 < ((-170830201961 : Int)+1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 23658257950775954579968483521755156149486264905939602574292491021063409388615790290733668073831081161901392157156705127053317441898223495487882950041415940954914815 rfl
  have hBridge15 : (rdn (-q11EdgeS005G032082E0AtanPositive.hi)) = N3.frac (-170830201961) 1099511627776 := root129_rdn_cert (-170830201961 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G032082E0AtanPositive.lo) = N3.frac (-4167152749850153031276332009899742707594134565809520535837801763989865728597193456957839080714334762187260784172344792433720042206699981009723669532448075131475473) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (4167152749850153031276332009899742707594134565809520535837801763989865728597193456957839080714334762187260784172344792433720042206699981009723669532448075131475473) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-170830201959 : Int)-1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) < (-4167152749850153031276332009899742707594134565809520535837801763989865728597193456957839080714334762187260784172344792433720042206699981009723669532448075131475473 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3275569618996204808802506713226793269418792536616754603873246753319269277037868081057883635842526527951879733072858614827021178152065052278760061993457469150461951 rfl
  have hInt19 : (-4167152749850153031276332009899742707594134565809520535837801763989865728597193456957839080714334762187260784172344792433720042206699981009723669532448075131475473 : Int) * 1099511627776 ≤ (-170830201959 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 23545407296169480856820976413610589284148255218880915663317824803978412526691445265484319964563165732960901813017031164898140195839622877184023938006542530849538048 rfl
  have hBridge20 : (rup (-q11EdgeS005G032082E0AtanPositive.lo)) = N3.frac (-170830201959) 1099511627776 := root129_rup_cert (-170830201959 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G032082E0AtanValue.lo = N3.frac (-170830201961) (1099511627776) := by simp only [q11EdgeS005G032082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G032082E0AtanValue.hi = N3.frac (-170830201959) (1099511627776) := by simp only [q11EdgeS005G032082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-170830201961 : Int) * 1099511627776 = (-170830201961 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G032082E0AtanPositive.hi)) = q11EdgeS005G032082E0AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-170830201959 : Int) * 1099511627776 = (-170830201959 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G032082E0AtanPositive.lo)) = q11EdgeS005G032082E0AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G032082E0 : EV := ⟨⟨((62627458309 : Rat) / 1099511627776), ((15656864585 : Rat) / 274877906944)⟩, ⟨((-480717234183 : Rat) / 549755813888), ((-1922868935829 : Rat) / 2199023255552)⟩, ⟨((-170830201961 : Rat) / 1099511627776), ((-170830201959 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G032082E0AtU_exact : edge q11EdgeS005G032082E0U q11EdgeS005G032082Y = q11EdgeS005G032082E0 := by
  refine q11Edge082_exact q11EdgeS005G032082E0U q11EdgeS005G032082Y q11EdgeS005G032082E0LogArgument q11EdgeS005G032082E0AtanArgument q11EdgeS005G032082E0LogValue q11EdgeS005G032082E0AtanValue q11EdgeS005G032082E0
    q11EdgeS005G032082E0LogArgument_exact q11EdgeS005G032082E0AtanArgument_exact q11EdgeS005G032082E0LogValue_exact q11EdgeS005G032082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082E0U = N3.frac (-385300049115959136319) (5969507650572297845000) := by simp only [q11EdgeS005G032082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (5969507650572297845000 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-385300049115959136319 : Int) * 1 < (0 : Int) * 5969507650572297845000 := by decide +kernel
  have hBridge19 : q11EdgeS005G032082E0U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (5213543799626461 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 5213543799626461 ≤ (2148396174000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G032082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G032082E0LogValue.lo = N3.frac (-480717234183) (274877906944) := by simp only [q11EdgeS005G032082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G032082E0LogValue.hi = N3.frac (-1922868935829) (1099511627776) := by simp only [q11EdgeS005G032082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-480717234183 : Int) * (549755813888 : Int) = (-480717234183 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082E0LogValue.lo) = N3.frac (-480717234183) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-1922868935829 : Int) * (2199023255552 : Int) = (-1922868935829 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082E0LogValue.hi) = N3.frac (-1922868935829) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G032082E0AtanValue.lo = N3.frac (-170830201961) (1099511627776) := by simp only [q11EdgeS005G032082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G032082E0AtanValue.hi = N3.frac (-170830201959) (1099511627776) := by simp only [q11EdgeS005G032082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-1922868935829 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4121892191381 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082E0LogValue.hi) - (1 : Rat)) = N3.frac (-4121892191381) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (13127086147804065243057293885440000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-385300049115959136319 : Int) * (-4121892191381 : Int) * (13127086147804065243057293885440000 : Int) = (1588165263789787736181571015866539 : Int) * 5969507650572297845000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G032082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082E0LogValue.hi) - (1 : Rat))) = N3.frac (1588165263789787736181571015866539) (13127086147804065243057293885440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (5213543799626461 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (44784000231318454022438912 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (2148396174000000 : Int) * (-170830201961 : Int) * (44784000231318454022438912 : Int) = (-2867273064817653884484375 : Int) * 5213543799626461 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G032082Y * q11EdgeS005G032082E0AtanValue.lo) = N3.frac (-2867273064817653884484375) (44784000231318454022438912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (13127086147804065243057293885440000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (44784000231318454022438912 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (13127086147804065243057293885440000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((1588165263789787736181571015866539 : Int) * 44784000231318454022438912 + (-2867273064817653884484375 : Int) * 13127086147804065243057293885440000) * (13127086147804065243057293885440000 : Int) = (747710183030437029561511015866539 : Int) * 13127086147804065243057293885440000 * 44784000231318454022438912 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G032082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G032082Y * q11EdgeS005G032082E0AtanValue.lo)) = N3.frac (747710183030437029561511015866539) (13127086147804065243057293885440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-480717234183 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-1030473048071 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082E0LogValue.lo) - (1 : Rat)) = N3.frac (-1030473048071) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (3281771536951016310764323471360000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-385300049115959136319 : Int) * (-1030473048071 : Int) * (3281771536951016310764323471360000 : Int) = (397041316034428420133320528990649 : Int) * 5969507650572297845000 * 549755813888 := by decide +kernel
  have hBridge67 : (q11EdgeS005G032082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082E0LogValue.lo) - (1 : Rat))) = N3.frac (397041316034428420133320528990649) (3281771536951016310764323471360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (5213543799626461 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (44784000231318454022438912 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (2148396174000000 : Int) * (-170830201959 : Int) * (44784000231318454022438912 : Int) = (-2867273064784085194265625 : Int) * 5213543799626461 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G032082Y * q11EdgeS005G032082E0AtanValue.hi) = N3.frac (-2867273064784085194265625) (44784000231318454022438912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (3281771536951016310764323471360000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (44784000231318454022438912 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (3281771536951016310764323471360000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((397041316034428420133320528990649 : Int) * 44784000231318454022438912 + (-2867273064784085194265625 : Int) * 3281771536951016310764323471360000) * (3281771536951016310764323471360000 : Int) = (186927545847050657097535528990649 : Int) * 3281771536951016310764323471360000 * 44784000231318454022438912 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G032082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G032082Y * q11EdgeS005G032082E0AtanValue.hi)) = N3.frac (186927545847050657097535528990649) (3281771536951016310764323471360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (13127086147804065243057293885440000 : Nat) := by decide +kernel
  have hInt79 : (62627458309 : Int) * 13127086147804065243057293885440000 ≤ (747710183030437029561511015866539 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (747710183030437029561511015866539 : Int) * 1099511627776 < ((62627458309 : Int)+1) * 13127086147804065243057293885440000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G032082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G032082Y * q11EdgeS005G032082E0AtanValue.lo))) = N3.frac (62627458309) 1099511627776 := root129_rdn_cert (62627458309 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (3281771536951016310764323471360000 : Nat) := by decide +kernel
  have hInt83 : ((62627458340 : Int)-1) * 3281771536951016310764323471360000 < (186927545847050657097535528990649 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (186927545847050657097535528990649 : Int) * 1099511627776 ≤ (62627458340 : Int) * 3281771536951016310764323471360000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G032082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G032082Y * q11EdgeS005G032082E0AtanValue.hi))) = N3.frac (62627458340) 1099511627776 := root129_rup_cert (62627458340 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G032082E0.g.lo = N3.frac (62627458309) (1099511627776) := by simp only [q11EdgeS005G032082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (62627458309 : Int) * 1099511627776 = (62627458309 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G032082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G032082Y * q11EdgeS005G032082E0AtanValue.lo))) = q11EdgeS005G032082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G032082E0.g.hi = N3.frac (15656864585) (274877906944) := by simp only [q11EdgeS005G032082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (62627458340 : Int) * 274877906944 = (15656864585 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G032082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G032082Y * q11EdgeS005G032082E0AtanValue.hi))) = q11EdgeS005G032082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G032082E0.l.lo = N3.frac (-480717234183) (549755813888) := by simp only [q11EdgeS005G032082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-480717234183 : Int) * 549755813888 = (-480717234183 : Int) * 549755813888 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082E0LogValue.lo) = q11EdgeS005G032082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G032082E0.l.hi = N3.frac (-1922868935829) (2199023255552) := by simp only [q11EdgeS005G032082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-1922868935829 : Int) * 2199023255552 = (-1922868935829 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082E0LogValue.hi) = q11EdgeS005G032082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G032082E0.a.lo = N3.frac (-170830201961) (1099511627776) := by simp only [q11EdgeS005G032082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-170830201961 : Int) * 1099511627776 = (-170830201961 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G032082E0AtanValue.lo = q11EdgeS005G032082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G032082E0.a.hi = N3.frac (-170830201959) (1099511627776) := by simp only [q11EdgeS005G032082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-170830201959 : Int) * 1099511627776 = (-170830201959 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G032082E0AtanValue.hi = q11EdgeS005G032082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G032082E0_exact : edge (q11EdgeS005G032082X) q11EdgeS005G032082Y = q11EdgeS005G032082E0 := by
  rw [q11EdgeS005G032082E0U_exact]
  exact q11EdgeS005G032082E0AtU_exact

end Li2Lean.P0.Q11Data
end
