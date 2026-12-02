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

def q11EdgeS005G032082E2U : Rat := ((-12324315350260554826319 : Rat) / 5969507650572297845000)
def q11EdgeS005G032082E2LogArgument : Rat := ((157939923866741179616900460210818124255089761 : Rat) / 35635021590241195227939553323391644025000000)
def q11EdgeS005G032082E2AtanArgument : Rat := ((-12324315350260554826319 : Rat) / 2459913619230000000000)
theorem q11EdgeS005G032082E2U_exact : q11EdgeS005G032082X - 2 = q11EdgeS005G032082E2U := by
  have hBridge1 : q11EdgeS005G032082X = N3.frac (-385300049115959136319) (5969507650572297845000) := by simp only [q11EdgeS005G032082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-385300049115959136319 : Int) * 1 - (2 : Int) * 5969507650572297845000) * (5969507650572297845000 : Int) = (-12324315350260554826319 : Int) * 5969507650572297845000 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G032082X - (2 : Rat)) = N3.frac (-12324315350260554826319) (5969507650572297845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G032082E2U = N3.frac (-12324315350260554826319) (5969507650572297845000) := by simp only [q11EdgeS005G032082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-12324315350260554826319 : Int) * 5969507650572297845000 = (-12324315350260554826319 : Int) * 5969507650572297845000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G032082X - (2 : Rat)) = q11EdgeS005G032082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G032082E2LogArgument_exact : q11EdgeS005G032082E2U ^ 2 + q11EdgeS005G032082Y ^ 2 = q11EdgeS005G032082E2LogArgument := by
  have hBridge1 : q11EdgeS005G032082E2U = N3.frac (-12324315350260554826319) (5969507650572297845000) := by simp only [q11EdgeS005G032082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (35635021590241195227939553323391644025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-12324315350260554826319 : Int) * (-12324315350260554826319 : Int) * (35635021590241195227939553323391644025000000 : Int) = (151888748852667942191107560210818124255089761 : Int) * 5969507650572297845000 * 5969507650572297845000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082E2U * q11EdgeS005G032082E2U) = N3.frac (151888748852667942191107560210818124255089761) (35635021590241195227939553323391644025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082E2U ^ 2) = (q11EdgeS005G032082E2U * q11EdgeS005G032082E2U) := pow_two q11EdgeS005G032082E2U
  have hBridge8 : (q11EdgeS005G032082E2U ^ 2) = N3.frac (151888748852667942191107560210818124255089761) (35635021590241195227939553323391644025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((151888748852667942191107560210818124255089761 : Int) * 27181038950623516125123131384521 + (4615606120457838276000000000000 : Int) * 35635021590241195227939553323391644025000000) * (35635021590241195227939553323391644025000000 : Int) = (157939923866741179616900460210818124255089761 : Int) * 35635021590241195227939553323391644025000000 * 27181038950623516125123131384521 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G032082E2U ^ 2) + (q11EdgeS005G032082Y ^ 2)) = N3.frac (157939923866741179616900460210818124255089761) (35635021590241195227939553323391644025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G032082E2LogArgument = N3.frac (157939923866741179616900460210818124255089761) (35635021590241195227939553323391644025000000) := by simp only [q11EdgeS005G032082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (35635021590241195227939553323391644025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (35635021590241195227939553323391644025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (157939923866741179616900460210818124255089761 : Int) * 35635021590241195227939553323391644025000000 = (157939923866741179616900460210818124255089761 : Int) * 35635021590241195227939553323391644025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G032082E2U ^ 2) + (q11EdgeS005G032082Y ^ 2)) = q11EdgeS005G032082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G032082E2AtanArgument_exact : q11EdgeS005G032082E2U / q11EdgeS005G032082Y = q11EdgeS005G032082E2AtanArgument := by
  have hBridge1 : q11EdgeS005G032082E2U = N3.frac (-12324315350260554826319) (5969507650572297845000) := by simp only [q11EdgeS005G032082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082Y = N3.frac (2148396174000000) (5213543799626461) := by simp only [q11EdgeS005G032082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5213543799626461 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2459913619230000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2148396174000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12324315350260554826319 : Int) * 5213543799626461 * (2459913619230000000000 : Int) = (-12324315350260554826319 : Int) * 5969507650572297845000 * (2148396174000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082E2U / q11EdgeS005G032082Y) = N3.frac (-12324315350260554826319) (2459913619230000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G032082E2AtanArgument = N3.frac (-12324315350260554826319) (2459913619230000000000) := by simp only [q11EdgeS005G032082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (2459913619230000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2459913619230000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-12324315350260554826319 : Int) * 2459913619230000000000 = (-12324315350260554826319 : Int) * 2459913619230000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G032082E2U / q11EdgeS005G032082Y) = q11EdgeS005G032082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G032082E2LogK : Int := 2
def q11EdgeS005G032082E2LogDown : Rat := ((304575343005 : Rat) / 274877906944)
def q11EdgeS005G032082E2LogUp : Rat := ((1218301372021 : Rat) / 1099511627776)
def q11EdgeS005G032082E2LogY : Rat := ((29697436061 : Rat) / 579453249949)
theorem q11EdgeS005G032082E2LogK_exact : logRed q11EdgeS005G032082E2LogArgument = q11EdgeS005G032082E2LogK := by
  have hBridge1 : q11EdgeS005G032082E2LogArgument = N3.frac (157939923866741179616900460210818124255089761) (35635021590241195227939553323391644025000000) := by simp only [q11EdgeS005G032082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (35635021590241195227939553323391644025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-4653603099127699576279532604002605155248159 : Int) * 157939923866741179616900460210818124255089761 + (20625488252364067348699888109144650234194111 : Int) * 35635021590241195227939553323391644025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G032082E2LogArgument.num = (157939923866741179616900460210818124255089761 : Int) ∧ q11EdgeS005G032082E2LogArgument.den = (35635021590241195227939553323391644025000000 : Nat) := N3.canonical hInt2 (-4653603099127699576279532604002605155248159) (20625488252364067348699888109144650234194111) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 157939923866741179616900460210818124255089761 := by decide +kernel
  have hInt6 : (157939923866741179616900460210818124255089761 : Nat) < 2 ^ (146 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 157939923866741179616900460210818124255089761 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 35635021590241195227939553323391644025000000 := by decide +kernel
  have hInt9 : (35635021590241195227939553323391644025000000 : Nat) < 2 ^ (144 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 35635021590241195227939553323391644025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (35635021590241195227939553323391644025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (142540086360964780911758213293566576100000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (157939923866741179616900460210818124255089761 : Int) * 1 * (142540086360964780911758213293566576100000000 : Int) = (157939923866741179616900460210818124255089761 : Int) * 35635021590241195227939553323391644025000000 * (4 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G032082E2LogArgument / pow2z (2 : Int)) = N3.frac (157939923866741179616900460210818124255089761) (142540086360964780911758213293566576100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (142540086360964780911758213293566576100000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (157939923866741179616900460210818124255089761 : Int) * 3 ≤ (4 : Int) * 142540086360964780911758213293566576100000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G032082E2LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (142540086360964780911758213293566576100000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 142540086360964780911758213293566576100000000 ≤ (157939923866741179616900460210818124255089761 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G032082E2LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G032082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G032082E2LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 157939923866741179616900460210818124255089761 : Int) - (Nat.log2 35635021590241195227939553323391644025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G032082E2LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS005G032082E2LogDown_exact : rdn (q11EdgeS005G032082E2LogArgument / pow2z q11EdgeS005G032082E2LogK) = q11EdgeS005G032082E2LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G032082E2LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G032082E2LogK]
  have hBridge8 : pow2z q11EdgeS005G032082E2LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082E2LogArgument = N3.frac (157939923866741179616900460210818124255089761) (35635021590241195227939553323391644025000000) := by simp only [q11EdgeS005G032082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (35635021590241195227939553323391644025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (142540086360964780911758213293566576100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (157939923866741179616900460210818124255089761 : Int) * 1 * (142540086360964780911758213293566576100000000 : Int) = (157939923866741179616900460210818124255089761 : Int) * 35635021590241195227939553323391644025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082E2LogArgument / pow2z q11EdgeS005G032082E2LogK) = N3.frac (157939923866741179616900460210818124255089761) (142540086360964780911758213293566576100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (142540086360964780911758213293566576100000000 : Nat) := by decide +kernel
  have hInt17 : (1218301372020 : Int) * 142540086360964780911758213293566576100000000 ≤ (157939923866741179616900460210818124255089761 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (157939923866741179616900460210818124255089761 : Int) * 1099511627776 < ((1218301372020 : Int)+1) * 142540086360964780911758213293566576100000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G032082E2LogArgument / pow2z q11EdgeS005G032082E2LogK)) = N3.frac (1218301372020) 1099511627776 := root129_rdn_cert (1218301372020 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G032082E2LogDown = N3.frac (304575343005) (274877906944) := by simp only [q11EdgeS005G032082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1218301372020 : Int) * 274877906944 = (304575343005 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G032082E2LogArgument / pow2z q11EdgeS005G032082E2LogK)) = q11EdgeS005G032082E2LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G032082E2LogUp_exact : rup (q11EdgeS005G032082E2LogArgument / pow2z q11EdgeS005G032082E2LogK) = q11EdgeS005G032082E2LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G032082E2LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G032082E2LogK]
  have hBridge8 : pow2z q11EdgeS005G032082E2LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082E2LogArgument = N3.frac (157939923866741179616900460210818124255089761) (35635021590241195227939553323391644025000000) := by simp only [q11EdgeS005G032082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (35635021590241195227939553323391644025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (142540086360964780911758213293566576100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (157939923866741179616900460210818124255089761 : Int) * 1 * (142540086360964780911758213293566576100000000 : Int) = (157939923866741179616900460210818124255089761 : Int) * 35635021590241195227939553323391644025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082E2LogArgument / pow2z q11EdgeS005G032082E2LogK) = N3.frac (157939923866741179616900460210818124255089761) (142540086360964780911758213293566576100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (142540086360964780911758213293566576100000000 : Nat) := by decide +kernel
  have hInt17 : ((1218301372021 : Int)-1) * 142540086360964780911758213293566576100000000 < (157939923866741179616900460210818124255089761 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (157939923866741179616900460210818124255089761 : Int) * 1099511627776 ≤ (1218301372021 : Int) * 142540086360964780911758213293566576100000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G032082E2LogArgument / pow2z q11EdgeS005G032082E2LogK)) = N3.frac (1218301372021) 1099511627776 := root129_rup_cert (1218301372021 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G032082E2LogUp = N3.frac (1218301372021) (1099511627776) := by simp only [q11EdgeS005G032082E2LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1218301372021 : Int) * 1099511627776 = (1218301372021 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G032082E2LogArgument / pow2z q11EdgeS005G032082E2LogK)) = q11EdgeS005G032082E2LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G032082E2LogY_exact : logCoordinate q11EdgeS005G032082E2LogDown = q11EdgeS005G032082E2LogY := by
  have hBridge1 : q11EdgeS005G032082E2LogDown = N3.frac (304575343005) (274877906944) := by simp only [q11EdgeS005G032082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((304575343005 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (29697436061 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G032082E2LogDown - (1 : Rat)) = N3.frac (29697436061) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((304575343005 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (579453249949 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G032082E2LogDown + (1 : Rat)) = N3.frac (579453249949) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (579453249949 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (579453249949 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (29697436061 : Int) * 274877906944 * (579453249949 : Int) = (29697436061 : Int) * 274877906944 * (579453249949 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G032082E2LogDown - (1 : Rat)) / (q11EdgeS005G032082E2LogDown + (1 : Rat))) = N3.frac (29697436061) (579453249949) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G032082E2LogDown = ((q11EdgeS005G032082E2LogDown - (1 : Rat)) / (q11EdgeS005G032082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G032082E2LogDown = N3.frac (29697436061) (579453249949) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G032082E2LogY = N3.frac (29697436061) (579453249949) := by simp only [q11EdgeS005G032082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (579453249949 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (579453249949 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (29697436061 : Int) * 579453249949 = (29697436061 : Int) * 579453249949 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G032082E2LogDown = q11EdgeS005G032082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G032082E2LogH0 : Rat := ((2114316057495115474337185812636010711697817875298441660865688143731253710564869682906192118982890527579702946064404990804 : Rat) / 2112463574337202919943185768239172985045274074074134166352759080051767890036388121149146413464273774575456243699205935495)
def q11EdgeS005G032082E2LogH1 : Rat := ((2100469386731550629103578318721738749663649707593268442809578146693071577988939717693615403971429 : Rat) / 6291474243975684576142299715713845780926643361373151879809476166911251826834243728060118192348495)
def q11EdgeS005G032082E2LogH2 : Rat := ((3754579687480904444768428223239752417912711721801709109631958385453210784 : Rat) / 18737671334772570295270909359085169292045351957347671458185703945884961495)
def q11EdgeS005G032082E2LogH3 : Rat := ((1597713865210930827979582847079930155757211055657 : Rat) / 11161146447866301275128634483719029388111632754899)
def q11EdgeS005G032082E2LogH4 : Rat := ((3701364197018415602290100 : Rat) / 33240840818769368581757499)
def q11EdgeS005G032082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G032082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G032082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G032082E2LogP1 : Rat := ((881937708597183195721 : Rat) / 335766068876458268502601)
def q11EdgeS005G032082E2LogP2 : Rat := ((777814121845650022137216064187546192709841 : Rat) / 112738853008750517930592267512313428162743765201)
def q11EdgeS005G032082E2LogP3 : Rat := ((685983604335082833254554156072782454920420177436197361265790361 : Rat) / 37853881484389030899537190624414483418273438297672063551890311001787801)
def q11EdgeS005G032082E2LogP4 : Rat := ((604994808142519698999702468646905661475735119182829359331837326571604817454818245281 : Rat) / 12710048977728655709378383264068375315003319921965963393554497306891417831988371167798218570401)
def q11EdgeS005G032082E2LogP5 : Rat := ((533567734806406293601810673750231167628865658305298253495541870101818298568404870422894157194125207642601 : Rat) / 4267603180479197818067041956038733303121765806210372053237897131417712909164420446765952350432876312273648977170113001)
def q11EdgeS005G032082E2LogP6 : Rat := ((470573505416551475301260723933870934070936749772789145857209621224139009885843187828759203562903342208266223165519158000510321 : Rat) / 1432916343434170701385540793734598340121201115883151853627844337788235045156935995944570334835424656698405497270134201456987099795418232415601)
theorem q11EdgeS005G032082E2LogH6_exact : hsum (q11EdgeS005G032082E2LogY ^ 2) 6 0 = q11EdgeS005G032082E2LogH6 := by
  have hBridge1 : q11EdgeS005G032082E2LogY = N3.frac (29697436061) (579453249949) := by simp only [q11EdgeS005G032082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (579453249949 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (579453249949 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (335766068876458268502601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (29697436061 : Int) * (29697436061 : Int) * (335766068876458268502601 : Int) = (881937708597183195721 : Int) * 579453249949 * 579453249949 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082E2LogY * q11EdgeS005G032082E2LogY) = N3.frac (881937708597183195721) (335766068876458268502601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082E2LogY ^ 2) = (q11EdgeS005G032082E2LogY * q11EdgeS005G032082E2LogY) := pow_two q11EdgeS005G032082E2LogY
  have hBridge8 : (q11EdgeS005G032082E2LogY ^ 2) = N3.frac (881937708597183195721) (335766068876458268502601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082E2LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G032082E2LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G032082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G032082E2LogH5_exact : hsum (q11EdgeS005G032082E2LogY ^ 2) 5 1 = q11EdgeS005G032082E2LogH5 := by
  have hBridge1 : q11EdgeS005G032082E2LogY = N3.frac (29697436061) (579453249949) := by simp only [q11EdgeS005G032082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (579453249949 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (579453249949 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (335766068876458268502601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (29697436061 : Int) * (29697436061 : Int) * (335766068876458268502601 : Int) = (881937708597183195721 : Int) * 579453249949 * 579453249949 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082E2LogY * q11EdgeS005G032082E2LogY) = N3.frac (881937708597183195721) (335766068876458268502601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082E2LogY ^ 2) = (q11EdgeS005G032082E2LogY * q11EdgeS005G032082E2LogY) := pow_two q11EdgeS005G032082E2LogY
  have hBridge8 : (q11EdgeS005G032082E2LogY ^ 2) = N3.frac (881937708597183195721) (335766068876458268502601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082E2LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G032082E2LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G032082E2LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G032082E2LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (335766068876458268502601 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (881937708597183195721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 335766068876458268502601 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G032082E2LogY ^ 2) * q11EdgeS005G032082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G032082E2LogY ^ 2) * q11EdgeS005G032082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G032082E2LogY ^ 2) * q11EdgeS005G032082E2LogH6)) = q11EdgeS005G032082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G032082E2LogY ^ 2) 5 0 q11EdgeS005G032082E2LogH6 q11EdgeS005G032082E2LogH5 q11EdgeS005G032082E2LogH6_exact hBridge32
theorem q11EdgeS005G032082E2LogH4_exact : hsum (q11EdgeS005G032082E2LogY ^ 2) 4 2 = q11EdgeS005G032082E2LogH4 := by
  have hBridge1 : q11EdgeS005G032082E2LogY = N3.frac (29697436061) (579453249949) := by simp only [q11EdgeS005G032082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (579453249949 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (579453249949 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (335766068876458268502601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (29697436061 : Int) * (29697436061 : Int) * (335766068876458268502601 : Int) = (881937708597183195721 : Int) * 579453249949 * 579453249949 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082E2LogY * q11EdgeS005G032082E2LogY) = N3.frac (881937708597183195721) (335766068876458268502601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082E2LogY ^ 2) = (q11EdgeS005G032082E2LogY * q11EdgeS005G032082E2LogY) := pow_two q11EdgeS005G032082E2LogY
  have hBridge8 : (q11EdgeS005G032082E2LogY ^ 2) = N3.frac (881937708597183195721) (335766068876458268502601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082E2LogH4 = N3.frac (3701364197018415602290100) (33240840818769368581757499) := by simp only [q11EdgeS005G032082E2LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G032082E2LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G032082E2LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (335766068876458268502601 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3693426757641040953528611 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (881937708597183195721 : Int) * (1 : Int) * (3693426757641040953528611 : Int) = (881937708597183195721 : Int) * 335766068876458268502601 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G032082E2LogY ^ 2) * q11EdgeS005G032082E2LogH5) = N3.frac (881937708597183195721) (3693426757641040953528611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3693426757641040953528611 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (33240840818769368581757499 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3693426757641040953528611 + (881937708597183195721 : Int) * 9) * (33240840818769368581757499 : Int) = (3701364197018415602290100 : Int) * 9 * 3693426757641040953528611 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G032082E2LogY ^ 2) * q11EdgeS005G032082E2LogH5)) = N3.frac (3701364197018415602290100) (33240840818769368581757499) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (33240840818769368581757499 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (33240840818769368581757499 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3701364197018415602290100 : Int) * 33240840818769368581757499 = (3701364197018415602290100 : Int) * 33240840818769368581757499 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G032082E2LogY ^ 2) * q11EdgeS005G032082E2LogH5)) = q11EdgeS005G032082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G032082E2LogY ^ 2) 4 1 q11EdgeS005G032082E2LogH5 q11EdgeS005G032082E2LogH4 q11EdgeS005G032082E2LogH5_exact hBridge32
theorem q11EdgeS005G032082E2LogH3_exact : hsum (q11EdgeS005G032082E2LogY ^ 2) 3 3 = q11EdgeS005G032082E2LogH3 := by
  have hBridge1 : q11EdgeS005G032082E2LogY = N3.frac (29697436061) (579453249949) := by simp only [q11EdgeS005G032082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (579453249949 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (579453249949 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (335766068876458268502601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (29697436061 : Int) * (29697436061 : Int) * (335766068876458268502601 : Int) = (881937708597183195721 : Int) * 579453249949 * 579453249949 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082E2LogY * q11EdgeS005G032082E2LogY) = N3.frac (881937708597183195721) (335766068876458268502601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082E2LogY ^ 2) = (q11EdgeS005G032082E2LogY * q11EdgeS005G032082E2LogY) := pow_two q11EdgeS005G032082E2LogY
  have hBridge8 : (q11EdgeS005G032082E2LogY ^ 2) = N3.frac (881937708597183195721) (335766068876458268502601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082E2LogH3 = N3.frac (1597713865210930827979582847079930155757211055657) (11161146447866301275128634483719029388111632754899) := by simp only [q11EdgeS005G032082E2LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G032082E2LogH4 = N3.frac (3701364197018415602290100) (33240840818769368581757499) := by simp only [q11EdgeS005G032082E2LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (335766068876458268502601 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (33240840818769368581757499 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11161146447866301275128634483719029388111632754899 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (881937708597183195721 : Int) * (3701364197018415602290100 : Int) * (11161146447866301275128634483719029388111632754899 : Int) = (3264372658602074389777920834354528884120662100 : Int) * 335766068876458268502601 * 33240840818769368581757499 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G032082E2LogY ^ 2) * q11EdgeS005G032082E2LogH4) = N3.frac (3264372658602074389777920834354528884120662100) (11161146447866301275128634483719029388111632754899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (11161146447866301275128634483719029388111632754899 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11161146447866301275128634483719029388111632754899 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 11161146447866301275128634483719029388111632754899 + (3264372658602074389777920834354528884120662100 : Int) * 7) * (11161146447866301275128634483719029388111632754899 : Int) = (1597713865210930827979582847079930155757211055657 : Int) * 7 * 11161146447866301275128634483719029388111632754899 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G032082E2LogY ^ 2) * q11EdgeS005G032082E2LogH4)) = N3.frac (1597713865210930827979582847079930155757211055657) (11161146447866301275128634483719029388111632754899) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11161146447866301275128634483719029388111632754899 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11161146447866301275128634483719029388111632754899 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1597713865210930827979582847079930155757211055657 : Int) * 11161146447866301275128634483719029388111632754899 = (1597713865210930827979582847079930155757211055657 : Int) * 11161146447866301275128634483719029388111632754899 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G032082E2LogY ^ 2) * q11EdgeS005G032082E2LogH4)) = q11EdgeS005G032082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G032082E2LogY ^ 2) 3 2 q11EdgeS005G032082E2LogH4 q11EdgeS005G032082E2LogH3 q11EdgeS005G032082E2LogH4_exact hBridge32
theorem q11EdgeS005G032082E2LogH2_exact : hsum (q11EdgeS005G032082E2LogY ^ 2) 2 4 = q11EdgeS005G032082E2LogH2 := by
  have hBridge1 : q11EdgeS005G032082E2LogY = N3.frac (29697436061) (579453249949) := by simp only [q11EdgeS005G032082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (579453249949 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (579453249949 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (335766068876458268502601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (29697436061 : Int) * (29697436061 : Int) * (335766068876458268502601 : Int) = (881937708597183195721 : Int) * 579453249949 * 579453249949 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082E2LogY * q11EdgeS005G032082E2LogY) = N3.frac (881937708597183195721) (335766068876458268502601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082E2LogY ^ 2) = (q11EdgeS005G032082E2LogY * q11EdgeS005G032082E2LogY) := pow_two q11EdgeS005G032082E2LogY
  have hBridge8 : (q11EdgeS005G032082E2LogY ^ 2) = N3.frac (881937708597183195721) (335766068876458268502601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082E2LogH2 = N3.frac (3754579687480904444768428223239752417912711721801709109631958385453210784) (18737671334772570295270909359085169292045351957347671458185703945884961495) := by simp only [q11EdgeS005G032082E2LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G032082E2LogH3 = N3.frac (1597713865210930827979582847079930155757211055657) (11161146447866301275128634483719029388111632754899) := by simp only [q11EdgeS005G032082E2LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (335766068876458268502601 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11161146447866301275128634483719029388111632754899 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3747534266954514059054181871817033858409070391469534291637140789176992299 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (881937708597183195721 : Int) * (1597713865210930827979582847079930155757211055657 : Int) * (3747534266954514059054181871817033858409070391469534291637140789176992299 : Int) = (1409084105278077142849270284543711900728266066434963598963519255243697 : Int) * 335766068876458268502601 * 11161146447866301275128634483719029388111632754899 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G032082E2LogY ^ 2) * q11EdgeS005G032082E2LogH3) = N3.frac (1409084105278077142849270284543711900728266066434963598963519255243697) (3747534266954514059054181871817033858409070391469534291637140789176992299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3747534266954514059054181871817033858409070391469534291637140789176992299 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (18737671334772570295270909359085169292045351957347671458185703945884961495 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3747534266954514059054181871817033858409070391469534291637140789176992299 + (1409084105278077142849270284543711900728266066434963598963519255243697 : Int) * 5) * (18737671334772570295270909359085169292045351957347671458185703945884961495 : Int) = (3754579687480904444768428223239752417912711721801709109631958385453210784 : Int) * 5 * 3747534266954514059054181871817033858409070391469534291637140789176992299 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G032082E2LogY ^ 2) * q11EdgeS005G032082E2LogH3)) = N3.frac (3754579687480904444768428223239752417912711721801709109631958385453210784) (18737671334772570295270909359085169292045351957347671458185703945884961495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18737671334772570295270909359085169292045351957347671458185703945884961495 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (18737671334772570295270909359085169292045351957347671458185703945884961495 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3754579687480904444768428223239752417912711721801709109631958385453210784 : Int) * 18737671334772570295270909359085169292045351957347671458185703945884961495 = (3754579687480904444768428223239752417912711721801709109631958385453210784 : Int) * 18737671334772570295270909359085169292045351957347671458185703945884961495 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G032082E2LogY ^ 2) * q11EdgeS005G032082E2LogH3)) = q11EdgeS005G032082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G032082E2LogY ^ 2) 2 3 q11EdgeS005G032082E2LogH3 q11EdgeS005G032082E2LogH2 q11EdgeS005G032082E2LogH3_exact hBridge32
theorem q11EdgeS005G032082E2LogH1_exact : hsum (q11EdgeS005G032082E2LogY ^ 2) 1 5 = q11EdgeS005G032082E2LogH1 := by
  have hBridge1 : q11EdgeS005G032082E2LogY = N3.frac (29697436061) (579453249949) := by simp only [q11EdgeS005G032082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (579453249949 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (579453249949 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (335766068876458268502601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (29697436061 : Int) * (29697436061 : Int) * (335766068876458268502601 : Int) = (881937708597183195721 : Int) * 579453249949 * 579453249949 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082E2LogY * q11EdgeS005G032082E2LogY) = N3.frac (881937708597183195721) (335766068876458268502601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082E2LogY ^ 2) = (q11EdgeS005G032082E2LogY * q11EdgeS005G032082E2LogY) := pow_two q11EdgeS005G032082E2LogY
  have hBridge8 : (q11EdgeS005G032082E2LogY ^ 2) = N3.frac (881937708597183195721) (335766068876458268502601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082E2LogH1 = N3.frac (2100469386731550629103578318721738749663649707593268442809578146693071577988939717693615403971429) (6291474243975684576142299715713845780926643361373151879809476166911251826834243728060118192348495) := by simp only [q11EdgeS005G032082E2LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G032082E2LogH2 = N3.frac (3754579687480904444768428223239752417912711721801709109631958385453210784) (18737671334772570295270909359085169292045351957347671458185703945884961495) := by simp only [q11EdgeS005G032082E2LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (335766068876458268502601 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (18737671334772570295270909359085169292045351957347671458185703945884961495 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (6291474243975684576142299715713845780926643361373151879809476166911251826834243728060118192348495 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (881937708597183195721 : Int) * (3754579687480904444768428223239752417912711721801709109631958385453210784 : Int) * (6291474243975684576142299715713845780926643361373151879809476166911251826834243728060118192348495 : Int) = (3311305406322437056145080150456822688101920468884482873086091055987635710858475006909339855264 : Int) * 335766068876458268502601 * 18737671334772570295270909359085169292045351957347671458185703945884961495 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G032082E2LogY ^ 2) * q11EdgeS005G032082E2LogH2) = N3.frac (3311305406322437056145080150456822688101920468884482873086091055987635710858475006909339855264) (6291474243975684576142299715713845780926643361373151879809476166911251826834243728060118192348495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (6291474243975684576142299715713845780926643361373151879809476166911251826834243728060118192348495 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (6291474243975684576142299715713845780926643361373151879809476166911251826834243728060118192348495 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 6291474243975684576142299715713845780926643361373151879809476166911251826834243728060118192348495 + (3311305406322437056145080150456822688101920468884482873086091055987635710858475006909339855264 : Int) * 3) * (6291474243975684576142299715713845780926643361373151879809476166911251826834243728060118192348495 : Int) = (2100469386731550629103578318721738749663649707593268442809578146693071577988939717693615403971429 : Int) * 3 * 6291474243975684576142299715713845780926643361373151879809476166911251826834243728060118192348495 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G032082E2LogY ^ 2) * q11EdgeS005G032082E2LogH2)) = N3.frac (2100469386731550629103578318721738749663649707593268442809578146693071577988939717693615403971429) (6291474243975684576142299715713845780926643361373151879809476166911251826834243728060118192348495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6291474243975684576142299715713845780926643361373151879809476166911251826834243728060118192348495 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6291474243975684576142299715713845780926643361373151879809476166911251826834243728060118192348495 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2100469386731550629103578318721738749663649707593268442809578146693071577988939717693615403971429 : Int) * 6291474243975684576142299715713845780926643361373151879809476166911251826834243728060118192348495 = (2100469386731550629103578318721738749663649707593268442809578146693071577988939717693615403971429 : Int) * 6291474243975684576142299715713845780926643361373151879809476166911251826834243728060118192348495 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G032082E2LogY ^ 2) * q11EdgeS005G032082E2LogH2)) = q11EdgeS005G032082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G032082E2LogY ^ 2) 1 4 q11EdgeS005G032082E2LogH2 q11EdgeS005G032082E2LogH1 q11EdgeS005G032082E2LogH2_exact hBridge32
theorem q11EdgeS005G032082E2LogH0_exact : hsum (q11EdgeS005G032082E2LogY ^ 2) 0 6 = q11EdgeS005G032082E2LogH0 := by
  have hBridge1 : q11EdgeS005G032082E2LogY = N3.frac (29697436061) (579453249949) := by simp only [q11EdgeS005G032082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (579453249949 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (579453249949 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (335766068876458268502601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (29697436061 : Int) * (29697436061 : Int) * (335766068876458268502601 : Int) = (881937708597183195721 : Int) * 579453249949 * 579453249949 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082E2LogY * q11EdgeS005G032082E2LogY) = N3.frac (881937708597183195721) (335766068876458268502601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082E2LogY ^ 2) = (q11EdgeS005G032082E2LogY * q11EdgeS005G032082E2LogY) := pow_two q11EdgeS005G032082E2LogY
  have hBridge8 : (q11EdgeS005G032082E2LogY ^ 2) = N3.frac (881937708597183195721) (335766068876458268502601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082E2LogH0 = N3.frac (2114316057495115474337185812636010711697817875298441660865688143731253710564869682906192118982890527579702946064404990804) (2112463574337202919943185768239172985045274074074134166352759080051767890036388121149146413464273774575456243699205935495) := by simp only [q11EdgeS005G032082E2LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G032082E2LogH1 = N3.frac (2100469386731550629103578318721738749663649707593268442809578146693071577988939717693615403971429) (6291474243975684576142299715713845780926643361373151879809476166911251826834243728060118192348495) := by simp only [q11EdgeS005G032082E2LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (335766068876458268502601 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (6291474243975684576142299715713845780926643361373151879809476166911251826834243728060118192348495 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2112463574337202919943185768239172985045274074074134166352759080051767890036388121149146413464273774575456243699205935495 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (881937708597183195721 : Int) * (2100469386731550629103578318721738749663649707593268442809578146693071577988939717693615403971429 : Int) * (2112463574337202919943185768239172985045274074074134166352759080051767890036388121149146413464273774575456243699205935495 : Int) = (1852483157912554394000044396837726652543801224307494512929063679485820528481561757045705518616753004246702365199055309 : Int) * 335766068876458268502601 * 6291474243975684576142299715713845780926643361373151879809476166911251826834243728060118192348495 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G032082E2LogY ^ 2) * q11EdgeS005G032082E2LogH1) = N3.frac (1852483157912554394000044396837726652543801224307494512929063679485820528481561757045705518616753004246702365199055309) (2112463574337202919943185768239172985045274074074134166352759080051767890036388121149146413464273774575456243699205935495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2112463574337202919943185768239172985045274074074134166352759080051767890036388121149146413464273774575456243699205935495 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2112463574337202919943185768239172985045274074074134166352759080051767890036388121149146413464273774575456243699205935495 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2112463574337202919943185768239172985045274074074134166352759080051767890036388121149146413464273774575456243699205935495 + (1852483157912554394000044396837726652543801224307494512929063679485820528481561757045705518616753004246702365199055309 : Int) * 1) * (2112463574337202919943185768239172985045274074074134166352759080051767890036388121149146413464273774575456243699205935495 : Int) = (2114316057495115474337185812636010711697817875298441660865688143731253710564869682906192118982890527579702946064404990804 : Int) * 1 * 2112463574337202919943185768239172985045274074074134166352759080051767890036388121149146413464273774575456243699205935495 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G032082E2LogY ^ 2) * q11EdgeS005G032082E2LogH1)) = N3.frac (2114316057495115474337185812636010711697817875298441660865688143731253710564869682906192118982890527579702946064404990804) (2112463574337202919943185768239172985045274074074134166352759080051767890036388121149146413464273774575456243699205935495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2112463574337202919943185768239172985045274074074134166352759080051767890036388121149146413464273774575456243699205935495 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2112463574337202919943185768239172985045274074074134166352759080051767890036388121149146413464273774575456243699205935495 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2114316057495115474337185812636010711697817875298441660865688143731253710564869682906192118982890527579702946064404990804 : Int) * 2112463574337202919943185768239172985045274074074134166352759080051767890036388121149146413464273774575456243699205935495 = (2114316057495115474337185812636010711697817875298441660865688143731253710564869682906192118982890527579702946064404990804 : Int) * 2112463574337202919943185768239172985045274074074134166352759080051767890036388121149146413464273774575456243699205935495 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G032082E2LogY ^ 2) * q11EdgeS005G032082E2LogH1)) = q11EdgeS005G032082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G032082E2LogY ^ 2) 0 5 q11EdgeS005G032082E2LogH1 q11EdgeS005G032082E2LogH0 q11EdgeS005G032082E2LogH1_exact hBridge32
theorem q11EdgeS005G032082E2LogP0_exact : (q11EdgeS005G032082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G032082E2LogP0 := by
  have hBridge1 : q11EdgeS005G032082E2LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G032082E2LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G032082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G032082E2LogP1_exact : (q11EdgeS005G032082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G032082E2LogP1 := by
  have hBridge1 : q11EdgeS005G032082E2LogP1 = N3.frac (881937708597183195721) (335766068876458268502601) := by simp only [q11EdgeS005G032082E2LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082E2LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G032082E2LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082E2LogY = N3.frac (29697436061) (579453249949) := by simp only [q11EdgeS005G032082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (579453249949 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (579453249949 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (335766068876458268502601 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (29697436061 : Int) * (29697436061 : Int) * (335766068876458268502601 : Int) = (881937708597183195721 : Int) * 579453249949 * 579453249949 := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082E2LogY * q11EdgeS005G032082E2LogY) = N3.frac (881937708597183195721) (335766068876458268502601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082E2LogY ^ 2) = (q11EdgeS005G032082E2LogY * q11EdgeS005G032082E2LogY) := pow_two q11EdgeS005G032082E2LogY
  have hBridge10 : (q11EdgeS005G032082E2LogY ^ 2) = N3.frac (881937708597183195721) (335766068876458268502601) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (335766068876458268502601 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (335766068876458268502601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (881937708597183195721 : Int) * (335766068876458268502601 : Int) = (881937708597183195721 : Int) * 1 * 335766068876458268502601 := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082E2LogP0 * (q11EdgeS005G032082E2LogY ^ 2)) = N3.frac (881937708597183195721) (335766068876458268502601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (335766068876458268502601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (335766068876458268502601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (881937708597183195721 : Int) * 335766068876458268502601 = (881937708597183195721 : Int) * 335766068876458268502601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G032082E2LogP0 * (q11EdgeS005G032082E2LogY ^ 2)) = q11EdgeS005G032082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082E2LogY ^ 2) 0 q11EdgeS005G032082E2LogP0 q11EdgeS005G032082E2LogP1 q11EdgeS005G032082E2LogP0_exact hBridge19
theorem q11EdgeS005G032082E2LogP2_exact : (q11EdgeS005G032082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G032082E2LogP2 := by
  have hBridge1 : q11EdgeS005G032082E2LogP2 = N3.frac (777814121845650022137216064187546192709841) (112738853008750517930592267512313428162743765201) := by simp only [q11EdgeS005G032082E2LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082E2LogP1 = N3.frac (881937708597183195721) (335766068876458268502601) := by simp only [q11EdgeS005G032082E2LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082E2LogY = N3.frac (29697436061) (579453249949) := by simp only [q11EdgeS005G032082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (579453249949 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (579453249949 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (335766068876458268502601 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (29697436061 : Int) * (29697436061 : Int) * (335766068876458268502601 : Int) = (881937708597183195721 : Int) * 579453249949 * 579453249949 := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082E2LogY * q11EdgeS005G032082E2LogY) = N3.frac (881937708597183195721) (335766068876458268502601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082E2LogY ^ 2) = (q11EdgeS005G032082E2LogY * q11EdgeS005G032082E2LogY) := pow_two q11EdgeS005G032082E2LogY
  have hBridge10 : (q11EdgeS005G032082E2LogY ^ 2) = N3.frac (881937708597183195721) (335766068876458268502601) := hBridge9.trans hBridge8
  have hInt11 : (335766068876458268502601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (335766068876458268502601 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (112738853008750517930592267512313428162743765201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (881937708597183195721 : Int) * (881937708597183195721 : Int) * (112738853008750517930592267512313428162743765201 : Int) = (777814121845650022137216064187546192709841 : Int) * 335766068876458268502601 * 335766068876458268502601 := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082E2LogP1 * (q11EdgeS005G032082E2LogY ^ 2)) = N3.frac (777814121845650022137216064187546192709841) (112738853008750517930592267512313428162743765201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (112738853008750517930592267512313428162743765201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (112738853008750517930592267512313428162743765201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (777814121845650022137216064187546192709841 : Int) * 112738853008750517930592267512313428162743765201 = (777814121845650022137216064187546192709841 : Int) * 112738853008750517930592267512313428162743765201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G032082E2LogP1 * (q11EdgeS005G032082E2LogY ^ 2)) = q11EdgeS005G032082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082E2LogY ^ 2) 1 q11EdgeS005G032082E2LogP1 q11EdgeS005G032082E2LogP2 q11EdgeS005G032082E2LogP1_exact hBridge19
theorem q11EdgeS005G032082E2LogP3_exact : (q11EdgeS005G032082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G032082E2LogP3 := by
  have hBridge1 : q11EdgeS005G032082E2LogP3 = N3.frac (685983604335082833254554156072782454920420177436197361265790361) (37853881484389030899537190624414483418273438297672063551890311001787801) := by simp only [q11EdgeS005G032082E2LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082E2LogP2 = N3.frac (777814121845650022137216064187546192709841) (112738853008750517930592267512313428162743765201) := by simp only [q11EdgeS005G032082E2LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082E2LogY = N3.frac (29697436061) (579453249949) := by simp only [q11EdgeS005G032082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (579453249949 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (579453249949 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (335766068876458268502601 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (29697436061 : Int) * (29697436061 : Int) * (335766068876458268502601 : Int) = (881937708597183195721 : Int) * 579453249949 * 579453249949 := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082E2LogY * q11EdgeS005G032082E2LogY) = N3.frac (881937708597183195721) (335766068876458268502601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082E2LogY ^ 2) = (q11EdgeS005G032082E2LogY * q11EdgeS005G032082E2LogY) := pow_two q11EdgeS005G032082E2LogY
  have hBridge10 : (q11EdgeS005G032082E2LogY ^ 2) = N3.frac (881937708597183195721) (335766068876458268502601) := hBridge9.trans hBridge8
  have hInt11 : (112738853008750517930592267512313428162743765201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (335766068876458268502601 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (37853881484389030899537190624414483418273438297672063551890311001787801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (777814121845650022137216064187546192709841 : Int) * (881937708597183195721 : Int) * (37853881484389030899537190624414483418273438297672063551890311001787801 : Int) = (685983604335082833254554156072782454920420177436197361265790361 : Int) * 112738853008750517930592267512313428162743765201 * 335766068876458268502601 := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082E2LogP2 * (q11EdgeS005G032082E2LogY ^ 2)) = N3.frac (685983604335082833254554156072782454920420177436197361265790361) (37853881484389030899537190624414483418273438297672063551890311001787801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (37853881484389030899537190624414483418273438297672063551890311001787801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (37853881484389030899537190624414483418273438297672063551890311001787801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (685983604335082833254554156072782454920420177436197361265790361 : Int) * 37853881484389030899537190624414483418273438297672063551890311001787801 = (685983604335082833254554156072782454920420177436197361265790361 : Int) * 37853881484389030899537190624414483418273438297672063551890311001787801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G032082E2LogP2 * (q11EdgeS005G032082E2LogY ^ 2)) = q11EdgeS005G032082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082E2LogY ^ 2) 2 q11EdgeS005G032082E2LogP2 q11EdgeS005G032082E2LogP3 q11EdgeS005G032082E2LogP2_exact hBridge19
theorem q11EdgeS005G032082E2LogP4_exact : (q11EdgeS005G032082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G032082E2LogP4 := by
  have hBridge1 : q11EdgeS005G032082E2LogP4 = N3.frac (604994808142519698999702468646905661475735119182829359331837326571604817454818245281) (12710048977728655709378383264068375315003319921965963393554497306891417831988371167798218570401) := by simp only [q11EdgeS005G032082E2LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082E2LogP3 = N3.frac (685983604335082833254554156072782454920420177436197361265790361) (37853881484389030899537190624414483418273438297672063551890311001787801) := by simp only [q11EdgeS005G032082E2LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082E2LogY = N3.frac (29697436061) (579453249949) := by simp only [q11EdgeS005G032082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (579453249949 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (579453249949 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (335766068876458268502601 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (29697436061 : Int) * (29697436061 : Int) * (335766068876458268502601 : Int) = (881937708597183195721 : Int) * 579453249949 * 579453249949 := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082E2LogY * q11EdgeS005G032082E2LogY) = N3.frac (881937708597183195721) (335766068876458268502601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082E2LogY ^ 2) = (q11EdgeS005G032082E2LogY * q11EdgeS005G032082E2LogY) := pow_two q11EdgeS005G032082E2LogY
  have hBridge10 : (q11EdgeS005G032082E2LogY ^ 2) = N3.frac (881937708597183195721) (335766068876458268502601) := hBridge9.trans hBridge8
  have hInt11 : (37853881484389030899537190624414483418273438297672063551890311001787801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (335766068876458268502601 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (12710048977728655709378383264068375315003319921965963393554497306891417831988371167798218570401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (685983604335082833254554156072782454920420177436197361265790361 : Int) * (881937708597183195721 : Int) * (12710048977728655709378383264068375315003319921965963393554497306891417831988371167798218570401 : Int) = (604994808142519698999702468646905661475735119182829359331837326571604817454818245281 : Int) * 37853881484389030899537190624414483418273438297672063551890311001787801 * 335766068876458268502601 := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082E2LogP3 * (q11EdgeS005G032082E2LogY ^ 2)) = N3.frac (604994808142519698999702468646905661475735119182829359331837326571604817454818245281) (12710048977728655709378383264068375315003319921965963393554497306891417831988371167798218570401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12710048977728655709378383264068375315003319921965963393554497306891417831988371167798218570401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (12710048977728655709378383264068375315003319921965963393554497306891417831988371167798218570401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (604994808142519698999702468646905661475735119182829359331837326571604817454818245281 : Int) * 12710048977728655709378383264068375315003319921965963393554497306891417831988371167798218570401 = (604994808142519698999702468646905661475735119182829359331837326571604817454818245281 : Int) * 12710048977728655709378383264068375315003319921965963393554497306891417831988371167798218570401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G032082E2LogP3 * (q11EdgeS005G032082E2LogY ^ 2)) = q11EdgeS005G032082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082E2LogY ^ 2) 3 q11EdgeS005G032082E2LogP3 q11EdgeS005G032082E2LogP4 q11EdgeS005G032082E2LogP3_exact hBridge19
theorem q11EdgeS005G032082E2LogP5_exact : (q11EdgeS005G032082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G032082E2LogP5 := by
  have hBridge1 : q11EdgeS005G032082E2LogP5 = N3.frac (533567734806406293601810673750231167628865658305298253495541870101818298568404870422894157194125207642601) (4267603180479197818067041956038733303121765806210372053237897131417712909164420446765952350432876312273648977170113001) := by simp only [q11EdgeS005G032082E2LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082E2LogP4 = N3.frac (604994808142519698999702468646905661475735119182829359331837326571604817454818245281) (12710048977728655709378383264068375315003319921965963393554497306891417831988371167798218570401) := by simp only [q11EdgeS005G032082E2LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082E2LogY = N3.frac (29697436061) (579453249949) := by simp only [q11EdgeS005G032082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (579453249949 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (579453249949 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (335766068876458268502601 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (29697436061 : Int) * (29697436061 : Int) * (335766068876458268502601 : Int) = (881937708597183195721 : Int) * 579453249949 * 579453249949 := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082E2LogY * q11EdgeS005G032082E2LogY) = N3.frac (881937708597183195721) (335766068876458268502601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082E2LogY ^ 2) = (q11EdgeS005G032082E2LogY * q11EdgeS005G032082E2LogY) := pow_two q11EdgeS005G032082E2LogY
  have hBridge10 : (q11EdgeS005G032082E2LogY ^ 2) = N3.frac (881937708597183195721) (335766068876458268502601) := hBridge9.trans hBridge8
  have hInt11 : (12710048977728655709378383264068375315003319921965963393554497306891417831988371167798218570401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (335766068876458268502601 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4267603180479197818067041956038733303121765806210372053237897131417712909164420446765952350432876312273648977170113001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (604994808142519698999702468646905661475735119182829359331837326571604817454818245281 : Int) * (881937708597183195721 : Int) * (4267603180479197818067041956038733303121765806210372053237897131417712909164420446765952350432876312273648977170113001 : Int) = (533567734806406293601810673750231167628865658305298253495541870101818298568404870422894157194125207642601 : Int) * 12710048977728655709378383264068375315003319921965963393554497306891417831988371167798218570401 * 335766068876458268502601 := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082E2LogP4 * (q11EdgeS005G032082E2LogY ^ 2)) = N3.frac (533567734806406293601810673750231167628865658305298253495541870101818298568404870422894157194125207642601) (4267603180479197818067041956038733303121765806210372053237897131417712909164420446765952350432876312273648977170113001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4267603180479197818067041956038733303121765806210372053237897131417712909164420446765952350432876312273648977170113001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4267603180479197818067041956038733303121765806210372053237897131417712909164420446765952350432876312273648977170113001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (533567734806406293601810673750231167628865658305298253495541870101818298568404870422894157194125207642601 : Int) * 4267603180479197818067041956038733303121765806210372053237897131417712909164420446765952350432876312273648977170113001 = (533567734806406293601810673750231167628865658305298253495541870101818298568404870422894157194125207642601 : Int) * 4267603180479197818067041956038733303121765806210372053237897131417712909164420446765952350432876312273648977170113001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G032082E2LogP4 * (q11EdgeS005G032082E2LogY ^ 2)) = q11EdgeS005G032082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082E2LogY ^ 2) 4 q11EdgeS005G032082E2LogP4 q11EdgeS005G032082E2LogP5 q11EdgeS005G032082E2LogP4_exact hBridge19
theorem q11EdgeS005G032082E2LogP6_exact : (q11EdgeS005G032082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G032082E2LogP6 := by
  have hBridge1 : q11EdgeS005G032082E2LogP6 = N3.frac (470573505416551475301260723933870934070936749772789145857209621224139009885843187828759203562903342208266223165519158000510321) (1432916343434170701385540793734598340121201115883151853627844337788235045156935995944570334835424656698405497270134201456987099795418232415601) := by simp only [q11EdgeS005G032082E2LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082E2LogP5 = N3.frac (533567734806406293601810673750231167628865658305298253495541870101818298568404870422894157194125207642601) (4267603180479197818067041956038733303121765806210372053237897131417712909164420446765952350432876312273648977170113001) := by simp only [q11EdgeS005G032082E2LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082E2LogY = N3.frac (29697436061) (579453249949) := by simp only [q11EdgeS005G032082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (579453249949 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (579453249949 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (335766068876458268502601 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (29697436061 : Int) * (29697436061 : Int) * (335766068876458268502601 : Int) = (881937708597183195721 : Int) * 579453249949 * 579453249949 := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082E2LogY * q11EdgeS005G032082E2LogY) = N3.frac (881937708597183195721) (335766068876458268502601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082E2LogY ^ 2) = (q11EdgeS005G032082E2LogY * q11EdgeS005G032082E2LogY) := pow_two q11EdgeS005G032082E2LogY
  have hBridge10 : (q11EdgeS005G032082E2LogY ^ 2) = N3.frac (881937708597183195721) (335766068876458268502601) := hBridge9.trans hBridge8
  have hInt11 : (4267603180479197818067041956038733303121765806210372053237897131417712909164420446765952350432876312273648977170113001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (335766068876458268502601 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1432916343434170701385540793734598340121201115883151853627844337788235045156935995944570334835424656698405497270134201456987099795418232415601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (533567734806406293601810673750231167628865658305298253495541870101818298568404870422894157194125207642601 : Int) * (881937708597183195721 : Int) * (1432916343434170701385540793734598340121201115883151853627844337788235045156935995944570334835424656698405497270134201456987099795418232415601 : Int) = (470573505416551475301260723933870934070936749772789145857209621224139009885843187828759203562903342208266223165519158000510321 : Int) * 4267603180479197818067041956038733303121765806210372053237897131417712909164420446765952350432876312273648977170113001 * 335766068876458268502601 := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082E2LogP5 * (q11EdgeS005G032082E2LogY ^ 2)) = N3.frac (470573505416551475301260723933870934070936749772789145857209621224139009885843187828759203562903342208266223165519158000510321) (1432916343434170701385540793734598340121201115883151853627844337788235045156935995944570334835424656698405497270134201456987099795418232415601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1432916343434170701385540793734598340121201115883151853627844337788235045156935995944570334835424656698405497270134201456987099795418232415601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1432916343434170701385540793734598340121201115883151853627844337788235045156935995944570334835424656698405497270134201456987099795418232415601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (470573505416551475301260723933870934070936749772789145857209621224139009885843187828759203562903342208266223165519158000510321 : Int) * 1432916343434170701385540793734598340121201115883151853627844337788235045156935995944570334835424656698405497270134201456987099795418232415601 = (470573505416551475301260723933870934070936749772789145857209621224139009885843187828759203562903342208266223165519158000510321 : Int) * 1432916343434170701385540793734598340121201115883151853627844337788235045156935995944570334835424656698405497270134201456987099795418232415601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G032082E2LogP5 * (q11EdgeS005G032082E2LogY ^ 2)) = q11EdgeS005G032082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082E2LogY ^ 2) 5 q11EdgeS005G032082E2LogP5 q11EdgeS005G032082E2LogP6 q11EdgeS005G032082E2LogP5_exact hBridge19
def q11EdgeS005G032082E2LogPositive : QI := ⟨((818523638621 : Rat) / 549755813888), ((409261819311 : Rat) / 274877906944)⟩
theorem q11EdgeS005G032082E2LogPositive_exact : logPos q11EdgeS005G032082E2LogArgument q11EdgeS005G032082E2LogK = q11EdgeS005G032082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G032082E2LogArgument q11EdgeS005G032082E2LogK q11EdgeS005G032082E2LogDown q11EdgeS005G032082E2LogUp q11EdgeS005G032082E2LogY q11EdgeS005G032082E2LogH0 q11EdgeS005G032082E2LogP6 q11EdgeS005G032082E2LogPositive
    q11EdgeS005G032082E2LogDown_exact q11EdgeS005G032082E2LogUp_exact q11EdgeS005G032082E2LogY_exact q11EdgeS005G032082E2LogH0_exact q11EdgeS005G032082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082E2LogDown = N3.frac (304575343005) (274877906944) := by simp only [q11EdgeS005G032082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G032082E2LogUp = N3.frac (1218301372021) (1099511627776) := by simp only [q11EdgeS005G032082E2LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G032082E2LogY = N3.frac (29697436061) (579453249949) := by simp only [q11EdgeS005G032082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G032082E2LogH0 = N3.frac (2114316057495115474337185812636010711697817875298441660865688143731253710564869682906192118982890527579702946064404990804) (2112463574337202919943185768239172985045274074074134166352759080051767890036388121149146413464273774575456243699205935495) := by simp only [q11EdgeS005G032082E2LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G032082E2LogP6 = N3.frac (470573505416551475301260723933870934070936749772789145857209621224139009885843187828759203562903342208266223165519158000510321) (1432916343434170701385540793734598340121201115883151853627844337788235045156935995944570334835424656698405497270134201456987099795418232415601) := by simp only [q11EdgeS005G032082E2LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 274877906944 < (304575343005 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G032082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (579453249949 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 579453249949 ≤ (29697436061 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G032082E2LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (579453249949 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2112463574337202919943185768239172985045274074074134166352759080051767890036388121149146413464273774575456243699205935495 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1224073883548573185579371459842833089316487637125688805851366052919016359044587552669410829829110730480837528140948633313208606039755 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (29697436061 : Int) * (2114316057495115474337185812636010711697817875298441660865688143731253710564869682906192118982890527579702946064404990804 : Int) * (1224073883548573185579371459842833089316487637125688805851366052919016359044587552669410829829110730480837528140948633313208606039755 : Int) = (62789765930206791618940262025434253976757051104898342516497419557224685036869217600903985114476495795760785322120998802411082983044 : Int) * 579453249949 * 2112463574337202919943185768239172985045274074074134166352759080051767890036388121149146413464273774575456243699205935495 := by decide +kernel
  have hBridge21 : (q11EdgeS005G032082E2LogY * q11EdgeS005G032082E2LogH0) = N3.frac (62789765930206791618940262025434253976757051104898342516497419557224685036869217600903985114476495795760785322120998802411082983044) (1224073883548573185579371459842833089316487637125688805851366052919016359044587552669410829829110730480837528140948633313208606039755) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1224073883548573185579371459842833089316487637125688805851366052919016359044587552669410829829110730480837528140948633313208606039755 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1224073883548573185579371459842833089316487637125688805851366052919016359044587552669410829829110730480837528140948633313208606039755 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (62789765930206791618940262025434253976757051104898342516497419557224685036869217600903985114476495795760785322120998802411082983044 : Int) * (1224073883548573185579371459842833089316487637125688805851366052919016359044587552669410829829110730480837528140948633313208606039755 : Int) = (125579531860413583237880524050868507953514102209796685032994839114449370073738435201807970228952991591521570644241997604822165966088 : Int) * 1 * 1224073883548573185579371459842833089316487637125688805851366052919016359044587552669410829829110730480837528140948633313208606039755 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G032082E2LogY * q11EdgeS005G032082E2LogH0)) = N3.frac (125579531860413583237880524050868507953514102209796685032994839114449370073738435201807970228952991591521570644241997604822165966088) (1224073883548573185579371459842833089316487637125688805851366052919016359044587552669410829829110730480837528140948633313208606039755) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (579453249949 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1432916343434170701385540793734598340121201115883151853627844337788235045156935995944570334835424656698405497270134201456987099795418232415601 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (830308032107967640457488410166430065147370865155937704918137947490470547452883335589064364580801945377418677719426710609629065910223087792909020300054349 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (29697436061 : Int) * (470573505416551475301260723933870934070936749772789145857209621224139009885843187828759203562903342208266223165519158000510321 : Int) * (830308032107967640457488410166430065147370865155937704918137947490470547452883335589064364580801945377418677719426710609629065910223087792909020300054349 : Int) = (13974826589108674608874411061716704456797990564752561936729285762177896795860674979616989864774605396753188708123962214590711863268085581 : Int) * 579453249949 * 1432916343434170701385540793734598340121201115883151853627844337788235045156935995944570334835424656698405497270134201456987099795418232415601 := by decide +kernel
  have hBridge31 : (q11EdgeS005G032082E2LogY * q11EdgeS005G032082E2LogP6) = N3.frac (13974826589108674608874411061716704456797990564752561936729285762177896795860674979616989864774605396753188708123962214590711863268085581) (830308032107967640457488410166430065147370865155937704918137947490470547452883335589064364580801945377418677719426710609629065910223087792909020300054349) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (579453249949 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (579453249949 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (335766068876458268502601 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (29697436061 : Int) * (29697436061 : Int) * (335766068876458268502601 : Int) = (881937708597183195721 : Int) * 579453249949 * 579453249949 := by decide +kernel
  have hBridge36 : (q11EdgeS005G032082E2LogY * q11EdgeS005G032082E2LogY) = N3.frac (881937708597183195721) (335766068876458268502601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G032082E2LogY ^ 2) = (q11EdgeS005G032082E2LogY * q11EdgeS005G032082E2LogY) := pow_two q11EdgeS005G032082E2LogY
  have hBridge38 : (q11EdgeS005G032082E2LogY ^ 2) = N3.frac (881937708597183195721) (335766068876458268502601) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (335766068876458268502601 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (335766068876458268502601 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 335766068876458268502601 - (881937708597183195721 : Int) * 1) * (335766068876458268502601 : Int) = (334884131167861085306880 : Int) * 1 * 335766068876458268502601 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G032082E2LogY ^ 2)) = N3.frac (334884131167861085306880) (335766068876458268502601) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (830308032107967640457488410166430065147370865155937704918137947490470547452883335589064364580801945377418677719426710609629065910223087792909020300054349 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (335766068876458268502601 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (828127109045320198244283800752150185356862124796395505313960739794708771491416990527018477295950710805867020253097148959896173754467399313602594859909120 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (334884131167861085306880 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (13974826589108674608874411061716704456797990564752561936729285762177896795860674979616989864774605396753188708123962214590711863268085581 : Int) * 335766068876458268502601 * (828127109045320198244283800752150185356862124796395505313960739794708771491416990527018477295950710805867020253097148959896173754467399313602594859909120 : Int) = (13974826589108674608874411061716704456797990564752561936729285762177896795860674979616989864774605396753188708123962214590711863268085581 : Int) * 830308032107967640457488410166430065147370865155937704918137947490470547452883335589064364580801945377418677719426710609629065910223087792909020300054349 * (334884131167861085306880 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G032082E2LogY * q11EdgeS005G032082E2LogP6) / ((1 : Rat) - (q11EdgeS005G032082E2LogY ^ 2))) = N3.frac (13974826589108674608874411061716704456797990564752561936729285762177896795860674979616989864774605396753188708123962214590711863268085581) (828127109045320198244283800752150185356862124796395505313960739794708771491416990527018477295950710805867020253097148959896173754467399313602594859909120) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (828127109045320198244283800752150185356862124796395505313960739794708771491416990527018477295950710805867020253097148959896173754467399313602594859909120 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (414063554522660099122141900376075092678431062398197752656980369897354385745708495263509238647975355402933510126548574479948086877233699656801297429954560 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (13974826589108674608874411061716704456797990564752561936729285762177896795860674979616989864774605396753188708123962214590711863268085581 : Int) * (414063554522660099122141900376075092678431062398197752656980369897354385745708495263509238647975355402933510126548574479948086877233699656801297429954560 : Int) = (13974826589108674608874411061716704456797990564752561936729285762177896795860674979616989864774605396753188708123962214590711863268085581 : Int) * 1 * 828127109045320198244283800752150185356862124796395505313960739794708771491416990527018477295950710805867020253097148959896173754467399313602594859909120 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G032082E2LogY * q11EdgeS005G032082E2LogP6) / ((1 : Rat) - (q11EdgeS005G032082E2LogY ^ 2)))) = N3.frac (13974826589108674608874411061716704456797990564752561936729285762177896795860674979616989864774605396753188708123962214590711863268085581) (414063554522660099122141900376075092678431062398197752656980369897354385745708495263509238647975355402933510126548574479948086877233699656801297429954560) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS005G032082E2LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS005G032082E2LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS005G032082E2LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G032082E2LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1218301372021 : Int) * 274877906944 - (304575343005 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge70 : (q11EdgeS005G032082E2LogUp - q11EdgeS005G032082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1218301372020 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (304575343005 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 274877906944 * (1218301372020 : Int) = (1 : Int) * 1099511627776 * (304575343005 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G032082E2LogUp - q11EdgeS005G032082E2LogDown) / q11EdgeS005G032082E2LogDown) = N3.frac (1) (1218301372020) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1224073883548573185579371459842833089316487637125688805851366052919016359044587552669410829829110730480837528140948633313208606039755 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (414063554522660099122141900376075092678431062398197752656980369897354385745708495263509238647975355402933510126548574479948086877233699656801297429954560 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (2732819459849556654206136542482095611677645011828105167536070441322538945921676068739160975076637345659361166835220591567657373389742417734888563037700096 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((125579531860413583237880524050868507953514102209796685032994839114449370073738435201807970228952991591521570644241997604822165966088 : Int) * 414063554522660099122141900376075092678431062398197752656980369897354385745708495263509238647975355402933510126548574479948086877233699656801297429954560 - (13974826589108674608874411061716704456797990564752561936729285762177896795860674979616989864774605396753188708123962214590711863268085581 : Int) * 1224073883548573185579371459842833089316487637125688805851366052919016359044587552669410829829110730480837528140948633313208606039755) * (2732819459849556654206136542482095611677645011828105167536070441322538945921676068739160975076637345659361166835220591567657373389742417734888563037700096 : Int) = (280363949463608791990362678195893303914669103822493765363042005229833671164838426022172868428900630981117463416683536298605878241242647605391243611655735 : Int) * 1224073883548573185579371459842833089316487637125688805851366052919016359044587552669410829829110730480837528140948633313208606039755 * 414063554522660099122141900376075092678431062398197752656980369897354385745708495263509238647975355402933510126548574479948086877233699656801297429954560 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G032082E2LogY * q11EdgeS005G032082E2LogH0)) - ((2 : Rat) * ((q11EdgeS005G032082E2LogY * q11EdgeS005G032082E2LogP6) / ((1 : Rat) - (q11EdgeS005G032082E2LogY ^ 2))))) = N3.frac (280363949463608791990362678195893303914669103822493765363042005229833671164838426022172868428900630981117463416683536298605878241242647605391243611655735) (2732819459849556654206136542482095611677645011828105167536070441322538945921676068739160975076637345659361166835220591567657373389742417734888563037700096) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G032082E2LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (2732819459849556654206136542482095611677645011828105167536070441322538945921676068739160975076637345659361166835220591567657373389742417734888563037700096 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1303109865116861655333584090462730222548315530695011695640597553883809540711248430604534614122694657163315375726328178199604689307090004794544488448000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((280363949463608791990362678195893303914669103822493765363042005229833671164838426022172868428900630981117463416683536298605878241242647605391243611655735 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 2732819459849556654206136542482095611677645011828105167536070441322538945921676068739160975076637345659361166835220591567657373389742417734888563037700096) * (1303109865116861655333584090462730222548315530695011695640597553883809540711248430604534614122694657163315375726328178199604689307090004794544488448000000000000000000000 : Int) = (1940181806856038334974917250846946550810200551380521239197302580024520648157938283635395008289590290805138863472760216062982730379800806631637990114358680185593385401507 : Int) * 2732819459849556654206136542482095611677645011828105167536070441322538945921676068739160975076637345659361166835220591567657373389742417734888563037700096 * 500000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G032082E2LogY * q11EdgeS005G032082E2LogH0)) - ((2 : Rat) * ((q11EdgeS005G032082E2LogY * q11EdgeS005G032082E2LogP6) / ((1 : Rat) - (q11EdgeS005G032082E2LogY ^ 2))))) + ((q11EdgeS005G032082E2LogK : Rat) * L2.lo)) = N3.frac (1940181806856038334974917250846946550810200551380521239197302580024520648157938283635395008289590290805138863472760216062982730379800806631637990114358680185593385401507) (1303109865116861655333584090462730222548315530695011695640597553883809540711248430604534614122694657163315375726328178199604689307090004794544488448000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1224073883548573185579371459842833089316487637125688805851366052919016359044587552669410829829110730480837528140948633313208606039755 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (414063554522660099122141900376075092678431062398197752656980369897354385745708495263509238647975355402933510126548574479948086877233699656801297429954560 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (13664097299247783271030682712410478058388225059140525837680352206612694729608380343695804875383186728296805834176102957838286866948712088674442815188500480 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((125579531860413583237880524050868507953514102209796685032994839114449370073738435201807970228952991591521570644241997604822165966088 : Int) * 414063554522660099122141900376075092678431062398197752656980369897354385745708495263509238647975355402933510126548574479948086877233699656801297429954560 + (13974826589108674608874411061716704456797990564752561936729285762177896795860674979616989864774605396753188708123962214590711863268085581 : Int) * 1224073883548573185579371459842833089316487637125688805851366052919016359044587552669410829829110730480837528140948633313208606039755) * (13664097299247783271030682712410478058388225059140525837680352206612694729608380343695804875383186728296805834176102957838286866948712088674442815188500480 : Int) = (1401819747318044882290368272151990705284475592414962975482587299818256179957052433852052868949051809626918392207373867203484127387719401013939193751927021 : Int) * 1224073883548573185579371459842833089316487637125688805851366052919016359044587552669410829829110730480837528140948633313208606039755 * 414063554522660099122141900376075092678431062398197752656980369897354385745708495263509238647975355402933510126548574479948086877233699656801297429954560 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G032082E2LogY * q11EdgeS005G032082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G032082E2LogY * q11EdgeS005G032082E2LogP6) / ((1 : Rat) - (q11EdgeS005G032082E2LogY ^ 2))))) = N3.frac (1401819747318044882290368272151990705284475592414962975482587299818256179957052433852052868949051809626918392207373867203484127387719401013939193751927021) (13664097299247783271030682712410478058388225059140525837680352206612694729608380343695804875383186728296805834176102957838286866948712088674442815188500480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (13664097299247783271030682712410478058388225059140525837680352206612694729608380343695804875383186728296805834176102957838286866948712088674442815188500480 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1218301372020 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (2732819459849556654206136542482095611677645011828105167536070441322538945921676068739160975076637345659361166835220591567657373389742417734888563037700096 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((1401819747318044882290368272151990705284475592414962975482587299818256179957052433852052868949051809626918392207373867203484127387719401013939193751927021 : Int) * 1218301372020 + (1 : Int) * 13664097299247783271030682712410478058388225059140525837680352206612694729608380343695804875383186728296805834176102957838286866948712088674442815188500480) * (2732819459849556654206136542482095611677645011828105167536070441322538945921676068739160975076637345659361166835220591567657373389742417734888563037700096 : Int) = (280363949465852115571771290381129208462659703194929005291735870145029331195340846492473719323473848651230825900110663590266896542502227760234876958749129 : Int) * 13664097299247783271030682712410478058388225059140525837680352206612694729608380343695804875383186728296805834176102957838286866948712088674442815188500480 * 1218301372020 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G032082E2LogY * q11EdgeS005G032082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G032082E2LogY * q11EdgeS005G032082E2LogP6) / ((1 : Rat) - (q11EdgeS005G032082E2LogY ^ 2))))) + ((q11EdgeS005G032082E2LogUp - q11EdgeS005G032082E2LogDown) / q11EdgeS005G032082E2LogDown)) = N3.frac (280363949465852115571771290381129208462659703194929005291735870145029331195340846492473719323473848651230825900110663590266896542502227760234876958749129) (2732819459849556654206136542482095611677645011828105167536070441322538945921676068739160975076637345659361166835220591567657373389742417734888563037700096) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G032082E2LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (2732819459849556654206136542482095611677645011828105167536070441322538945921676068739160975076637345659361166835220591567657373389742417734888563037700096 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1303109865116861655333584090462730222548315530695011695640597553883809540711248430604534614122694657163315375726328178199604689307090004794544488448000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((280363949465852115571771290381129208462659703194929005291735870145029331195340846492473719323473848651230825900110663590266896542502227760234876958749129 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 2732819459849556654206136542482095611677645011828105167536070441322538945921676068739160975076637345659361166835220591567657373389742417734888563037700096) * (1303109865116861655333584090462730222548315530695011695640597553883809540711248430604534614122694657163315375726328178199604689307090004794544488448000000000000000000000 : Int) = (1940181806857108035019012409950785956755216874688225893486571624394624422402997564676037712674592698741040354844668595609615373428530713351789389771547514774345072034653 : Int) * 2732819459849556654206136542482095611677645011828105167536070441322538945921676068739160975076637345659361166835220591567657373389742417734888563037700096 * 250000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G032082E2LogY * q11EdgeS005G032082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G032082E2LogY * q11EdgeS005G032082E2LogP6) / ((1 : Rat) - (q11EdgeS005G032082E2LogY ^ 2))))) + ((q11EdgeS005G032082E2LogUp - q11EdgeS005G032082E2LogDown) / q11EdgeS005G032082E2LogDown)) + ((q11EdgeS005G032082E2LogK : Rat) * L2.hi)) = N3.frac (1940181806857108035019012409950785956755216874688225893486571624394624422402997564676037712674592698741040354844668595609615373428530713351789389771547514774345072034653) (1303109865116861655333584090462730222548315530695011695640597553883809540711248430604534614122694657163315375726328178199604689307090004794544488448000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1303109865116861655333584090462730222548315530695011695640597553883809540711248430604534614122694657163315375726328178199604689307090004794544488448000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (1637047277242 : Int) * 1303109865116861655333584090462730222548315530695011695640597553883809540711248430604534614122694657163315375726328178199604689307090004794544488448000000000000000000000 ≤ (1940181806856038334974917250846946550810200551380521239197302580024520648157938283635395008289590290805138863472760216062982730379800806631637990114358680185593385401507 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (1940181806856038334974917250846946550810200551380521239197302580024520648157938283635395008289590290805138863472760216062982730379800806631637990114358680185593385401507 : Int) * 1099511627776 < ((1637047277242 : Int)+1) * 1303109865116861655333584090462730222548315530695011695640597553883809540711248430604534614122694657163315375726328178199604689307090004794544488448000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G032082E2LogY * q11EdgeS005G032082E2LogH0)) - ((2 : Rat) * ((q11EdgeS005G032082E2LogY * q11EdgeS005G032082E2LogP6) / ((1 : Rat) - (q11EdgeS005G032082E2LogY ^ 2))))) + ((q11EdgeS005G032082E2LogK : Rat) * L2.lo))) = N3.frac (1637047277242) 1099511627776 := root129_rdn_cert (1637047277242 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1303109865116861655333584090462730222548315530695011695640597553883809540711248430604534614122694657163315375726328178199604689307090004794544488448000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((1637047277244 : Int)-1) * 1303109865116861655333584090462730222548315530695011695640597553883809540711248430604534614122694657163315375726328178199604689307090004794544488448000000000000000000000 < (1940181806857108035019012409950785956755216874688225893486571624394624422402997564676037712674592698741040354844668595609615373428530713351789389771547514774345072034653 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (1940181806857108035019012409950785956755216874688225893486571624394624422402997564676037712674592698741040354844668595609615373428530713351789389771547514774345072034653 : Int) * 1099511627776 ≤ (1637047277244 : Int) * 1303109865116861655333584090462730222548315530695011695640597553883809540711248430604534614122694657163315375726328178199604689307090004794544488448000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G032082E2LogY * q11EdgeS005G032082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G032082E2LogY * q11EdgeS005G032082E2LogP6) / ((1 : Rat) - (q11EdgeS005G032082E2LogY ^ 2))))) + ((q11EdgeS005G032082E2LogUp - q11EdgeS005G032082E2LogDown) / q11EdgeS005G032082E2LogDown)) + ((q11EdgeS005G032082E2LogK : Rat) * L2.hi))) = N3.frac (1637047277244) 1099511627776 := root129_rup_cert (1637047277244 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G032082E2LogPositive.lo = N3.frac (818523638621) (549755813888) := by simp only [q11EdgeS005G032082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G032082E2LogPositive.hi = N3.frac (409261819311) (274877906944) := by simp only [q11EdgeS005G032082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1637047277242 : Int) * 549755813888 = (818523638621 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G032082E2LogY * q11EdgeS005G032082E2LogH0)) - ((2 : Rat) * ((q11EdgeS005G032082E2LogY * q11EdgeS005G032082E2LogP6) / ((1 : Rat) - (q11EdgeS005G032082E2LogY ^ 2))))) + ((q11EdgeS005G032082E2LogK : Rat) * L2.lo))) = q11EdgeS005G032082E2LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1637047277244 : Int) * 274877906944 = (409261819311 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G032082E2LogY * q11EdgeS005G032082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G032082E2LogY * q11EdgeS005G032082E2LogP6) / ((1 : Rat) - (q11EdgeS005G032082E2LogY ^ 2))))) + ((q11EdgeS005G032082E2LogUp - q11EdgeS005G032082E2LogDown) / q11EdgeS005G032082E2LogDown)) + ((q11EdgeS005G032082E2LogK : Rat) * L2.hi))) = q11EdgeS005G032082E2LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G032082E2LogValue : QI := ⟨((818523638621 : Rat) / 549755813888), ((409261819311 : Rat) / 274877906944)⟩
theorem q11EdgeS005G032082E2LogValue_exact : logI q11EdgeS005G032082E2LogArgument = q11EdgeS005G032082E2LogValue := by
  refine q11LogI082_exact q11EdgeS005G032082E2LogArgument q11EdgeS005G032082E2LogK q11EdgeS005G032082E2LogPositive q11EdgeS005G032082E2LogValue q11EdgeS005G032082E2LogK_exact q11EdgeS005G032082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082E2LogArgument = N3.frac (157939923866741179616900460210818124255089761) (35635021590241195227939553323391644025000000) := by simp only [q11EdgeS005G032082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (35635021590241195227939553323391644025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 35635021590241195227939553323391644025000000 < (157939923866741179616900460210818124255089761 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G032082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G032082E2LogPositive.lo = N3.frac (818523638621) (549755813888) := by simp only [q11EdgeS005G032082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G032082E2LogPositive.hi = N3.frac (409261819311) (274877906944) := by simp only [q11EdgeS005G032082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G032082E2LogValue.lo = N3.frac (818523638621) (549755813888) := by simp only [q11EdgeS005G032082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G032082E2LogValue.hi = N3.frac (409261819311) (274877906944) := by simp only [q11EdgeS005G032082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (818523638621 : Int) * 549755813888 = (818523638621 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G032082E2LogPositive.lo = q11EdgeS005G032082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (409261819311 : Int) * 274877906944 = (409261819311 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeS005G032082E2LogPositive.hi = q11EdgeS005G032082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G032082E2AtanMagnitude : Rat := ((12324315350260554826319 : Rat) / 2459913619230000000000)
def q11EdgeS005G032082E2AtanReduced : Rat := ((2459913619230000000000 : Rat) / 12324315350260554826319)
def q11EdgeS005G032082E2AtanRatio : Rat := ((-2484660873340554826319 : Rat) / 51757175020272219305276)
def q11EdgeS005G032082E2AtanDown : Rat := ((-13195820291 : Rat) / 274877906944)
def q11EdgeS005G032082E2AtanUp : Rat := ((-52783281163 : Rat) / 1099511627776)
def q11EdgeS005G032082E2AtanIndex : Nat := 1
theorem q11EdgeS005G032082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G032082E2AtanArgument = q11EdgeS005G032082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS005G032082E2AtanArgument = N3.frac (-12324315350260554826319) (2459913619230000000000) := by simp only [q11EdgeS005G032082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (2459913619230000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-12324315350260554826319 : Int) * 1 < (0 : Int) * 2459913619230000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G032082E2AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G032082E2AtanArgument) = N3.frac (12324315350260554826319) (2459913619230000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-12324315350260554826319) (2459913619230000000000))
  have hBridge8 : q11EdgeS005G032082E2AtanMagnitude = N3.frac (12324315350260554826319) (2459913619230000000000) := by simp only [q11EdgeS005G032082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (2459913619230000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2459913619230000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (12324315350260554826319 : Int) * 2459913619230000000000 = (12324315350260554826319 : Int) * 2459913619230000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G032082E2AtanArgument) = q11EdgeS005G032082E2AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G032082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS005G032082E2AtanMagnitude = q11EdgeS005G032082E2AtanReduced := by
  have hBridge1 : q11EdgeS005G032082E2AtanMagnitude = N3.frac (12324315350260554826319) (2459913619230000000000) := by simp only [q11EdgeS005G032082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (2459913619230000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 2459913619230000000000 < (12324315350260554826319 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G032082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2459913619230000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (12324315350260554826319 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (12324315350260554826319 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 2459913619230000000000 * (12324315350260554826319 : Int) = (2459913619230000000000 : Int) * 1 * (12324315350260554826319 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G032082E2AtanMagnitude) = N3.frac (2459913619230000000000) (12324315350260554826319) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G032082E2AtanReduced = N3.frac (2459913619230000000000) (12324315350260554826319) := by simp only [q11EdgeS005G032082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (12324315350260554826319 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (12324315350260554826319 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2459913619230000000000 : Int) * 12324315350260554826319 = (2459913619230000000000 : Int) * 12324315350260554826319 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G032082E2AtanMagnitude) = q11EdgeS005G032082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G032082E2AtanIndex_exact : atIdx q11EdgeS005G032082E2AtanReduced = q11EdgeS005G032082E2AtanIndex := by
  have hBridge1 : q11EdgeS005G032082E2AtanReduced = N3.frac (2459913619230000000000) (12324315350260554826319) := by simp only [q11EdgeS005G032082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (12324315350260554826319 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 12324315350260554826319 ≤ (2459913619230000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G032082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (12324315350260554826319 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (2459913619230000000000 : Int) * 8 < (3 : Int) * 12324315350260554826319 := by decide +kernel
  have hBridge25 : q11EdgeS005G032082E2AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G032082E2AtanIndex]
theorem q11EdgeS005G032082E2AtanRatio_exact : (q11EdgeS005G032082E2AtanReduced - (q11EdgeS005G032082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS005G032082E2AtanReduced * ((q11EdgeS005G032082E2AtanIndex : Rat) / 4)) = q11EdgeS005G032082E2AtanRatio := by
  have hBridge1 : q11EdgeS005G032082E2AtanReduced = N3.frac (2459913619230000000000) (12324315350260554826319) := by simp only [q11EdgeS005G032082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G032082E2AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G032082E2AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G032082E2AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G032082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (12324315350260554826319 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (49297261401042219305276 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((2459913619230000000000 : Int) * 4 - (1 : Int) * 12324315350260554826319) * (49297261401042219305276 : Int) = (-2484660873340554826319 : Int) * 12324315350260554826319 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G032082E2AtanReduced - ((q11EdgeS005G032082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (-2484660873340554826319) (49297261401042219305276) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (12324315350260554826319 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (12324315350260554826319 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2459913619230000000000 : Int) * (1 : Int) * (12324315350260554826319 : Int) = (614978404807500000000 : Int) * 12324315350260554826319 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G032082E2AtanReduced * ((q11EdgeS005G032082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (614978404807500000000) (12324315350260554826319) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (12324315350260554826319 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (12324315350260554826319 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 12324315350260554826319 + (614978404807500000000 : Int) * 1) * (12324315350260554826319 : Int) = (12939293755068054826319 : Int) * 1 * 12324315350260554826319 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G032082E2AtanReduced * ((q11EdgeS005G032082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (12939293755068054826319) (12324315350260554826319) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (49297261401042219305276 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (12324315350260554826319 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (51757175020272219305276 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (12939293755068054826319 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-2484660873340554826319 : Int) * 12324315350260554826319 * (51757175020272219305276 : Int) = (-2484660873340554826319 : Int) * 49297261401042219305276 * (12939293755068054826319 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G032082E2AtanReduced - ((q11EdgeS005G032082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G032082E2AtanReduced * ((q11EdgeS005G032082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-2484660873340554826319) (51757175020272219305276) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G032082E2AtanRatio = N3.frac (-2484660873340554826319) (51757175020272219305276) := by simp only [q11EdgeS005G032082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (51757175020272219305276 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (51757175020272219305276 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-2484660873340554826319 : Int) * 51757175020272219305276 = (-2484660873340554826319 : Int) * 51757175020272219305276 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G032082E2AtanReduced - ((q11EdgeS005G032082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G032082E2AtanReduced * ((q11EdgeS005G032082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G032082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G032082E2AtanDown_exact : rdn q11EdgeS005G032082E2AtanRatio = q11EdgeS005G032082E2AtanDown := by
  have hBridge1 : q11EdgeS005G032082E2AtanRatio = N3.frac (-2484660873340554826319) (51757175020272219305276) := by simp only [q11EdgeS005G032082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (51757175020272219305276 : Nat) := by decide +kernel
  have hInt3 : (-52783281164 : Int) * 51757175020272219305276 ≤ (-2484660873340554826319 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-2484660873340554826319 : Int) * 1099511627776 < ((-52783281164 : Int)+1) * 51757175020272219305276 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G032082E2AtanRatio) = N3.frac (-52783281164) 1099511627776 := root129_rdn_cert (-52783281164 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G032082E2AtanDown = N3.frac (-13195820291) (274877906944) := by simp only [q11EdgeS005G032082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-52783281164 : Int) * 274877906944 = (-13195820291 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G032082E2AtanRatio) = q11EdgeS005G032082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G032082E2AtanUp_exact : rup q11EdgeS005G032082E2AtanRatio = q11EdgeS005G032082E2AtanUp := by
  have hBridge1 : q11EdgeS005G032082E2AtanRatio = N3.frac (-2484660873340554826319) (51757175020272219305276) := by simp only [q11EdgeS005G032082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (51757175020272219305276 : Nat) := by decide +kernel
  have hInt3 : ((-52783281163 : Int)-1) * 51757175020272219305276 < (-2484660873340554826319 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-2484660873340554826319 : Int) * 1099511627776 ≤ (-52783281163 : Int) * 51757175020272219305276 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G032082E2AtanRatio) = N3.frac (-52783281163) 1099511627776 := root129_rup_cert (-52783281163 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G032082E2AtanUp = N3.frac (-52783281163) (1099511627776) := by simp only [q11EdgeS005G032082E2AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-52783281163 : Int) * 1099511627776 = (-52783281163 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G032082E2AtanRatio) = q11EdgeS005G032082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G032082E2AtanH0 : Rat := ((8526451004575592850854515801625028308322727665168963724324793612701503245847178836490976244547330718849938737835944973 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS005G032082E2AtanH1 : Rat := ((37592457463345097896035421113138467493884510307775654863701106312511894660414586760453697614107 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS005G032082E2AtanH2 : Rat := ((298440687192540521924535105521711299277616088666680932187954740923207933 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS005G032082E2AtanH3 : Rat := ((564178917852742946297885948407372194913729861615 : Rat) / (693 * 2 ^ 152))
def q11EdgeS005G032082E2AtanH4 : Rat := ((829569333926686251688367 : Rat) / (99 * 2 ^ 76))
def q11EdgeS005G032082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G032082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G032082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G032082E2AtanP1 : Rat := ((174129673152367324681 : Rat) / (1 * 2 ^ 76))
def q11EdgeS005G032082E2AtanP2 : Rat := ((30321143072150273868390520256445271751761 : Rat) / (1 * 2 ^ 152))
def q11EdgeS005G032082E2AtanP3 : Rat := ((5279810732759694046736660915882819575346584208060845920513241 : Rat) / (1 * 2 ^ 228))
def q11EdgeS005G032082E2AtanP4 : Rat := ((919371717201806548110926308363903481249219969803174603376268815274548309606601121 : Rat) / (1 * 2 ^ 304))
def q11EdgeS005G032082E2AtanP5 : Rat := ((160089896621881258169230536918273034223635912474942762664803705221019851761772526286612137384265567401 : Rat) / (1 * 2 ^ 380))
def q11EdgeS005G032082E2AtanP6 : Rat := ((27876401373764457386570598807693244036645994877678161796940179995163850438328870522004160137331077397039359641916856324081 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS005G032082E2AtanH6_exact : hsum (-q11EdgeS005G032082E2AtanDown ^ 2) 6 0 = q11EdgeS005G032082E2AtanH6 := by
  have hBridge1 : q11EdgeS005G032082E2AtanDown = N3.frac (-13195820291) (274877906944) := by simp only [q11EdgeS005G032082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-13195820291 : Int) * (-13195820291 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (174129673152367324681 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G032082E2AtanDown * q11EdgeS005G032082E2AtanDown) = N3.frac (174129673152367324681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082E2AtanDown ^ 2) = (q11EdgeS005G032082E2AtanDown * q11EdgeS005G032082E2AtanDown) := pow_two q11EdgeS005G032082E2AtanDown
  have hBridge8 : (q11EdgeS005G032082E2AtanDown ^ 2) = N3.frac (174129673152367324681) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082E2AtanDown ^ 2)) = N3.frac (-174129673152367324681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (174129673152367324681) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082E2AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G032082E2AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G032082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G032082E2AtanH5_exact : hsum (-q11EdgeS005G032082E2AtanDown ^ 2) 5 1 = q11EdgeS005G032082E2AtanH5 := by
  have hBridge1 : q11EdgeS005G032082E2AtanDown = N3.frac (-13195820291) (274877906944) := by simp only [q11EdgeS005G032082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-13195820291 : Int) * (-13195820291 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (174129673152367324681 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G032082E2AtanDown * q11EdgeS005G032082E2AtanDown) = N3.frac (174129673152367324681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082E2AtanDown ^ 2) = (q11EdgeS005G032082E2AtanDown * q11EdgeS005G032082E2AtanDown) := pow_two q11EdgeS005G032082E2AtanDown
  have hBridge8 : (q11EdgeS005G032082E2AtanDown ^ 2) = N3.frac (174129673152367324681) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082E2AtanDown ^ 2)) = N3.frac (-174129673152367324681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (174129673152367324681) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082E2AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G032082E2AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G032082E2AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G032082E2AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-174129673152367324681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G032082E2AtanDown ^ 2)) * q11EdgeS005G032082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G032082E2AtanDown ^ 2)) * q11EdgeS005G032082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G032082E2AtanDown ^ 2)) * q11EdgeS005G032082E2AtanH6)) = q11EdgeS005G032082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G032082E2AtanDown ^ 2) 5 0 q11EdgeS005G032082E2AtanH6 q11EdgeS005G032082E2AtanH5 q11EdgeS005G032082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9df49d5938ac0e7b : q11EdgeS005G032082E2AtanH4 = N3.frac (829569333926686251688367) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G032082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082E2AtanH4_exact : hsum (-q11EdgeS005G032082E2AtanDown ^ 2) 4 2 = q11EdgeS005G032082E2AtanH4 := by
  have hBridge1 : q11EdgeS005G032082E2AtanDown = N3.frac (-13195820291) (274877906944) := by simp only [q11EdgeS005G032082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-13195820291 : Int) * (-13195820291 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (174129673152367324681 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G032082E2AtanDown * q11EdgeS005G032082E2AtanDown) = N3.frac (174129673152367324681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082E2AtanDown ^ 2) = (q11EdgeS005G032082E2AtanDown * q11EdgeS005G032082E2AtanDown) := pow_two q11EdgeS005G032082E2AtanDown
  have hBridge8 : (q11EdgeS005G032082E2AtanDown ^ 2) = N3.frac (174129673152367324681) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082E2AtanDown ^ 2)) = N3.frac (-174129673152367324681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (174129673152367324681) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082E2AtanH4 = N3.frac (829569333926686251688367) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_9df49d5938ac0e7b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G032082E2AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G032082E2AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-174129673152367324681 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-174129673152367324681 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G032082E2AtanDown ^ 2)) * q11EdgeS005G032082E2AtanH5) = N3.frac (-174129673152367324681) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-174129673152367324681 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (829569333926686251688367 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G032082E2AtanDown ^ 2)) * q11EdgeS005G032082E2AtanH5)) = N3.frac (829569333926686251688367) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (829569333926686251688367 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (829569333926686251688367 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G032082E2AtanDown ^ 2)) * q11EdgeS005G032082E2AtanH5)) = q11EdgeS005G032082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G032082E2AtanDown ^ 2) 4 1 q11EdgeS005G032082E2AtanH5 q11EdgeS005G032082E2AtanH4 q11EdgeS005G032082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_08a85d853ea424c4 : q11EdgeS005G032082E2AtanH3 = N3.frac (564178917852742946297885948407372194913729861615) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G032082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082E2AtanH3_exact : hsum (-q11EdgeS005G032082E2AtanDown ^ 2) 3 3 = q11EdgeS005G032082E2AtanH3 := by
  have hBridge1 : q11EdgeS005G032082E2AtanDown = N3.frac (-13195820291) (274877906944) := by simp only [q11EdgeS005G032082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-13195820291 : Int) * (-13195820291 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (174129673152367324681 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G032082E2AtanDown * q11EdgeS005G032082E2AtanDown) = N3.frac (174129673152367324681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082E2AtanDown ^ 2) = (q11EdgeS005G032082E2AtanDown * q11EdgeS005G032082E2AtanDown) := pow_two q11EdgeS005G032082E2AtanDown
  have hBridge8 : (q11EdgeS005G032082E2AtanDown ^ 2) = N3.frac (174129673152367324681) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082E2AtanDown ^ 2)) = N3.frac (-174129673152367324681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (174129673152367324681) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082E2AtanH3 = N3.frac (564178917852742946297885948407372194913729861615) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_08a85d853ea424c4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G032082E2AtanH4 = N3.frac (829569333926686251688367) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_9df49d5938ac0e7b
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-174129673152367324681 : Int) * (829569333926686251688367 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-144452636973880943027899356375411299119685927 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G032082E2AtanDown ^ 2)) * q11EdgeS005G032082E2AtanH4) = N3.frac (-144452636973880943027899356375411299119685927) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-144452636973880943027899356375411299119685927 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (564178917852742946297885948407372194913729861615 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G032082E2AtanDown ^ 2)) * q11EdgeS005G032082E2AtanH4)) = N3.frac (564178917852742946297885948407372194913729861615) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (564178917852742946297885948407372194913729861615 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (564178917852742946297885948407372194913729861615 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G032082E2AtanDown ^ 2)) * q11EdgeS005G032082E2AtanH4)) = q11EdgeS005G032082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G032082E2AtanDown ^ 2) 3 2 q11EdgeS005G032082E2AtanH4 q11EdgeS005G032082E2AtanH3 q11EdgeS005G032082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_106f560d3ad225ba : q11EdgeS005G032082E2AtanH2 = N3.frac (298440687192540521924535105521711299277616088666680932187954740923207933) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G032082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082E2AtanH2_exact : hsum (-q11EdgeS005G032082E2AtanDown ^ 2) 2 4 = q11EdgeS005G032082E2AtanH2 := by
  have hBridge1 : q11EdgeS005G032082E2AtanDown = N3.frac (-13195820291) (274877906944) := by simp only [q11EdgeS005G032082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-13195820291 : Int) * (-13195820291 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (174129673152367324681 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G032082E2AtanDown * q11EdgeS005G032082E2AtanDown) = N3.frac (174129673152367324681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082E2AtanDown ^ 2) = (q11EdgeS005G032082E2AtanDown * q11EdgeS005G032082E2AtanDown) := pow_two q11EdgeS005G032082E2AtanDown
  have hBridge8 : (q11EdgeS005G032082E2AtanDown ^ 2) = N3.frac (174129673152367324681) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082E2AtanDown ^ 2)) = N3.frac (-174129673152367324681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (174129673152367324681) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082E2AtanH2 = N3.frac (298440687192540521924535105521711299277616088666680932187954740923207933) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_106f560d3ad225ba
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G032082E2AtanH3 = N3.frac (564178917852742946297885948407372194913729861615) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_08a85d853ea424c4
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-174129673152367324681 : Int) * (564178917852742946297885948407372194913729861615 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-98240290565154423746551552632473126334513738089787096504417904019815 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G032082E2AtanDown ^ 2)) * q11EdgeS005G032082E2AtanH3) = N3.frac (-98240290565154423746551552632473126334513738089787096504417904019815) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-98240290565154423746551552632473126334513738089787096504417904019815 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298440687192540521924535105521711299277616088666680932187954740923207933 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G032082E2AtanDown ^ 2)) * q11EdgeS005G032082E2AtanH3)) = N3.frac (298440687192540521924535105521711299277616088666680932187954740923207933) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298440687192540521924535105521711299277616088666680932187954740923207933 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298440687192540521924535105521711299277616088666680932187954740923207933 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G032082E2AtanDown ^ 2)) * q11EdgeS005G032082E2AtanH3)) = q11EdgeS005G032082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G032082E2AtanDown ^ 2) 2 3 q11EdgeS005G032082E2AtanH3 q11EdgeS005G032082E2AtanH2 q11EdgeS005G032082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_04cf30b596c8ee6f : q11EdgeS005G032082E2AtanH1 = N3.frac (37592457463345097896035421113138467493884510307775654863701106312511894660414586760453697614107) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G032082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082E2AtanH1_exact : hsum (-q11EdgeS005G032082E2AtanDown ^ 2) 1 5 = q11EdgeS005G032082E2AtanH1 := by
  have hBridge1 : q11EdgeS005G032082E2AtanDown = N3.frac (-13195820291) (274877906944) := by simp only [q11EdgeS005G032082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-13195820291 : Int) * (-13195820291 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (174129673152367324681 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G032082E2AtanDown * q11EdgeS005G032082E2AtanDown) = N3.frac (174129673152367324681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082E2AtanDown ^ 2) = (q11EdgeS005G032082E2AtanDown * q11EdgeS005G032082E2AtanDown) := pow_two q11EdgeS005G032082E2AtanDown
  have hBridge8 : (q11EdgeS005G032082E2AtanDown ^ 2) = N3.frac (174129673152367324681) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082E2AtanDown ^ 2)) = N3.frac (-174129673152367324681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (174129673152367324681) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082E2AtanH1 = N3.frac (37592457463345097896035421113138467493884510307775654863701106312511894660414586760453697614107) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_04cf30b596c8ee6f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G032082E2AtanH2 = N3.frac (298440687192540521924535105521711299277616088666680932187954740923207933) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_106f560d3ad225ba
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-174129673152367324681 : Int) * (298440687192540521924535105521711299277616088666680932187954740923207933 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-51967379316204978205455208666840922346625607170847048054769191557071759211875569815485894373 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G032082E2AtanDown ^ 2)) * q11EdgeS005G032082E2AtanH2) = N3.frac (-51967379316204978205455208666840922346625607170847048054769191557071759211875569815485894373) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-51967379316204978205455208666840922346625607170847048054769191557071759211875569815485894373 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37592457463345097896035421113138467493884510307775654863701106312511894660414586760453697614107 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G032082E2AtanDown ^ 2)) * q11EdgeS005G032082E2AtanH2)) = N3.frac (37592457463345097896035421113138467493884510307775654863701106312511894660414586760453697614107) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37592457463345097896035421113138467493884510307775654863701106312511894660414586760453697614107 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37592457463345097896035421113138467493884510307775654863701106312511894660414586760453697614107 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G032082E2AtanDown ^ 2)) * q11EdgeS005G032082E2AtanH2)) = q11EdgeS005G032082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G032082E2AtanDown ^ 2) 1 4 q11EdgeS005G032082E2AtanH2 q11EdgeS005G032082E2AtanH1 q11EdgeS005G032082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7234b86fadc6f83a : q11EdgeS005G032082E2AtanH0 = N3.frac (8526451004575592850854515801625028308322727665168963724324793612701503245847178836490976244547330718849938737835944973) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G032082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082E2AtanH0_exact : hsum (-q11EdgeS005G032082E2AtanDown ^ 2) 0 6 = q11EdgeS005G032082E2AtanH0 := by
  have hBridge1 : q11EdgeS005G032082E2AtanDown = N3.frac (-13195820291) (274877906944) := by simp only [q11EdgeS005G032082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-13195820291 : Int) * (-13195820291 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (174129673152367324681 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G032082E2AtanDown * q11EdgeS005G032082E2AtanDown) = N3.frac (174129673152367324681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082E2AtanDown ^ 2) = (q11EdgeS005G032082E2AtanDown * q11EdgeS005G032082E2AtanDown) := pow_two q11EdgeS005G032082E2AtanDown
  have hBridge8 : (q11EdgeS005G032082E2AtanDown ^ 2) = N3.frac (174129673152367324681) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082E2AtanDown ^ 2)) = N3.frac (-174129673152367324681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (174129673152367324681) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082E2AtanH0 = N3.frac (8526451004575592850854515801625028308322727665168963724324793612701503245847178836490976244547330718849938737835944973) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_7234b86fadc6f83a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G032082E2AtanH1 = N3.frac (37592457463345097896035421113138467493884510307775654863701106312511894660414586760453697614107) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_04cf30b596c8ee6f
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-174129673152367324681 : Int) * (37592457463345097896035421113138467493884510307775654863701106312511894660414586760453697614107 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-6545962331086553554663820062323056339853370591209569702758677655460875292685836543425791276183824612246636314874867 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G032082E2AtanDown ^ 2)) * q11EdgeS005G032082E2AtanH1) = N3.frac (-6545962331086553554663820062323056339853370591209569702758677655460875292685836543425791276183824612246636314874867) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-6545962331086553554663820062323056339853370591209569702758677655460875292685836543425791276183824612246636314874867 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8526451004575592850854515801625028308322727665168963724324793612701503245847178836490976244547330718849938737835944973 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G032082E2AtanDown ^ 2)) * q11EdgeS005G032082E2AtanH1)) = N3.frac (8526451004575592850854515801625028308322727665168963724324793612701503245847178836490976244547330718849938737835944973) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8526451004575592850854515801625028308322727665168963724324793612701503245847178836490976244547330718849938737835944973 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8526451004575592850854515801625028308322727665168963724324793612701503245847178836490976244547330718849938737835944973 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G032082E2AtanDown ^ 2)) * q11EdgeS005G032082E2AtanH1)) = q11EdgeS005G032082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G032082E2AtanDown ^ 2) 0 5 q11EdgeS005G032082E2AtanH1 q11EdgeS005G032082E2AtanH0 q11EdgeS005G032082E2AtanH1_exact hBridge33
theorem q11EdgeS005G032082E2AtanP0_exact : (q11EdgeS005G032082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G032082E2AtanP0 := by
  have hBridge1 : q11EdgeS005G032082E2AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G032082E2AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G032082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8c6b79189d8edf8f : q11EdgeS005G032082E2AtanP1 = N3.frac (174129673152367324681) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G032082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082E2AtanP1_exact : (q11EdgeS005G032082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G032082E2AtanP1 := by
  have hBridge1 : q11EdgeS005G032082E2AtanP1 = N3.frac (174129673152367324681) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_8c6b79189d8edf8f
  have hBridge2 : q11EdgeS005G032082E2AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G032082E2AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082E2AtanDown = N3.frac (-13195820291) (274877906944) := by simp only [q11EdgeS005G032082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-13195820291 : Int) * (-13195820291 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (174129673152367324681 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G032082E2AtanDown * q11EdgeS005G032082E2AtanDown) = N3.frac (174129673152367324681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082E2AtanDown ^ 2) = (q11EdgeS005G032082E2AtanDown * q11EdgeS005G032082E2AtanDown) := pow_two q11EdgeS005G032082E2AtanDown
  have hBridge10 : (q11EdgeS005G032082E2AtanDown ^ 2) = N3.frac (174129673152367324681) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (174129673152367324681 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (174129673152367324681 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G032082E2AtanP0 * (q11EdgeS005G032082E2AtanDown ^ 2)) = N3.frac (174129673152367324681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (174129673152367324681 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (174129673152367324681 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082E2AtanP0 * (q11EdgeS005G032082E2AtanDown ^ 2)) = q11EdgeS005G032082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082E2AtanDown ^ 2) 0 q11EdgeS005G032082E2AtanP0 q11EdgeS005G032082E2AtanP1 q11EdgeS005G032082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d41c7ef672892e5a : q11EdgeS005G032082E2AtanP2 = N3.frac (30321143072150273868390520256445271751761) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G032082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082E2AtanP2_exact : (q11EdgeS005G032082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G032082E2AtanP2 := by
  have hBridge1 : q11EdgeS005G032082E2AtanP2 = N3.frac (30321143072150273868390520256445271751761) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_d41c7ef672892e5a
  have hBridge2 : q11EdgeS005G032082E2AtanP1 = N3.frac (174129673152367324681) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_8c6b79189d8edf8f
  have hBridge3 : q11EdgeS005G032082E2AtanDown = N3.frac (-13195820291) (274877906944) := by simp only [q11EdgeS005G032082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-13195820291 : Int) * (-13195820291 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (174129673152367324681 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G032082E2AtanDown * q11EdgeS005G032082E2AtanDown) = N3.frac (174129673152367324681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082E2AtanDown ^ 2) = (q11EdgeS005G032082E2AtanDown * q11EdgeS005G032082E2AtanDown) := pow_two q11EdgeS005G032082E2AtanDown
  have hBridge10 : (q11EdgeS005G032082E2AtanDown ^ 2) = N3.frac (174129673152367324681) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (174129673152367324681 : Int) * (174129673152367324681 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (30321143072150273868390520256445271751761 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G032082E2AtanP1 * (q11EdgeS005G032082E2AtanDown ^ 2)) = N3.frac (30321143072150273868390520256445271751761) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (30321143072150273868390520256445271751761 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (30321143072150273868390520256445271751761 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082E2AtanP1 * (q11EdgeS005G032082E2AtanDown ^ 2)) = q11EdgeS005G032082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082E2AtanDown ^ 2) 1 q11EdgeS005G032082E2AtanP1 q11EdgeS005G032082E2AtanP2 q11EdgeS005G032082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7077ad231807d4ed : q11EdgeS005G032082E2AtanP3 = N3.frac (5279810732759694046736660915882819575346584208060845920513241) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G032082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082E2AtanP3_exact : (q11EdgeS005G032082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G032082E2AtanP3 := by
  have hBridge1 : q11EdgeS005G032082E2AtanP3 = N3.frac (5279810732759694046736660915882819575346584208060845920513241) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_7077ad231807d4ed
  have hBridge2 : q11EdgeS005G032082E2AtanP2 = N3.frac (30321143072150273868390520256445271751761) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_d41c7ef672892e5a
  have hBridge3 : q11EdgeS005G032082E2AtanDown = N3.frac (-13195820291) (274877906944) := by simp only [q11EdgeS005G032082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-13195820291 : Int) * (-13195820291 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (174129673152367324681 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G032082E2AtanDown * q11EdgeS005G032082E2AtanDown) = N3.frac (174129673152367324681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082E2AtanDown ^ 2) = (q11EdgeS005G032082E2AtanDown * q11EdgeS005G032082E2AtanDown) := pow_two q11EdgeS005G032082E2AtanDown
  have hBridge10 : (q11EdgeS005G032082E2AtanDown ^ 2) = N3.frac (174129673152367324681) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (30321143072150273868390520256445271751761 : Int) * (174129673152367324681 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (5279810732759694046736660915882819575346584208060845920513241 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G032082E2AtanP2 * (q11EdgeS005G032082E2AtanDown ^ 2)) = N3.frac (5279810732759694046736660915882819575346584208060845920513241) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5279810732759694046736660915882819575346584208060845920513241 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (5279810732759694046736660915882819575346584208060845920513241 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082E2AtanP2 * (q11EdgeS005G032082E2AtanDown ^ 2)) = q11EdgeS005G032082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082E2AtanDown ^ 2) 2 q11EdgeS005G032082E2AtanP2 q11EdgeS005G032082E2AtanP3 q11EdgeS005G032082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_423df4b483808492 : q11EdgeS005G032082E2AtanP4 = N3.frac (919371717201806548110926308363903481249219969803174603376268815274548309606601121) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G032082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082E2AtanP4_exact : (q11EdgeS005G032082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G032082E2AtanP4 := by
  have hBridge1 : q11EdgeS005G032082E2AtanP4 = N3.frac (919371717201806548110926308363903481249219969803174603376268815274548309606601121) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_423df4b483808492
  have hBridge2 : q11EdgeS005G032082E2AtanP3 = N3.frac (5279810732759694046736660915882819575346584208060845920513241) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_7077ad231807d4ed
  have hBridge3 : q11EdgeS005G032082E2AtanDown = N3.frac (-13195820291) (274877906944) := by simp only [q11EdgeS005G032082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-13195820291 : Int) * (-13195820291 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (174129673152367324681 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G032082E2AtanDown * q11EdgeS005G032082E2AtanDown) = N3.frac (174129673152367324681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082E2AtanDown ^ 2) = (q11EdgeS005G032082E2AtanDown * q11EdgeS005G032082E2AtanDown) := pow_two q11EdgeS005G032082E2AtanDown
  have hBridge10 : (q11EdgeS005G032082E2AtanDown ^ 2) = N3.frac (174129673152367324681) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5279810732759694046736660915882819575346584208060845920513241 : Int) * (174129673152367324681 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (919371717201806548110926308363903481249219969803174603376268815274548309606601121 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G032082E2AtanP3 * (q11EdgeS005G032082E2AtanDown ^ 2)) = N3.frac (919371717201806548110926308363903481249219969803174603376268815274548309606601121) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (919371717201806548110926308363903481249219969803174603376268815274548309606601121 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (919371717201806548110926308363903481249219969803174603376268815274548309606601121 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082E2AtanP3 * (q11EdgeS005G032082E2AtanDown ^ 2)) = q11EdgeS005G032082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082E2AtanDown ^ 2) 3 q11EdgeS005G032082E2AtanP3 q11EdgeS005G032082E2AtanP4 q11EdgeS005G032082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_cafe71c4919f78d0 : q11EdgeS005G032082E2AtanP5 = N3.frac (160089896621881258169230536918273034223635912474942762664803705221019851761772526286612137384265567401) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G032082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082E2AtanP5_exact : (q11EdgeS005G032082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G032082E2AtanP5 := by
  have hBridge1 : q11EdgeS005G032082E2AtanP5 = N3.frac (160089896621881258169230536918273034223635912474942762664803705221019851761772526286612137384265567401) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_cafe71c4919f78d0
  have hBridge2 : q11EdgeS005G032082E2AtanP4 = N3.frac (919371717201806548110926308363903481249219969803174603376268815274548309606601121) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_423df4b483808492
  have hBridge3 : q11EdgeS005G032082E2AtanDown = N3.frac (-13195820291) (274877906944) := by simp only [q11EdgeS005G032082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-13195820291 : Int) * (-13195820291 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (174129673152367324681 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G032082E2AtanDown * q11EdgeS005G032082E2AtanDown) = N3.frac (174129673152367324681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082E2AtanDown ^ 2) = (q11EdgeS005G032082E2AtanDown * q11EdgeS005G032082E2AtanDown) := pow_two q11EdgeS005G032082E2AtanDown
  have hBridge10 : (q11EdgeS005G032082E2AtanDown ^ 2) = N3.frac (174129673152367324681) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (919371717201806548110926308363903481249219969803174603376268815274548309606601121 : Int) * (174129673152367324681 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (160089896621881258169230536918273034223635912474942762664803705221019851761772526286612137384265567401 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G032082E2AtanP4 * (q11EdgeS005G032082E2AtanDown ^ 2)) = N3.frac (160089896621881258169230536918273034223635912474942762664803705221019851761772526286612137384265567401) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (160089896621881258169230536918273034223635912474942762664803705221019851761772526286612137384265567401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (160089896621881258169230536918273034223635912474942762664803705221019851761772526286612137384265567401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082E2AtanP4 * (q11EdgeS005G032082E2AtanDown ^ 2)) = q11EdgeS005G032082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082E2AtanDown ^ 2) 4 q11EdgeS005G032082E2AtanP4 q11EdgeS005G032082E2AtanP5 q11EdgeS005G032082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d877101f129eed5a : q11EdgeS005G032082E2AtanP6 = N3.frac (27876401373764457386570598807693244036645994877678161796940179995163850438328870522004160137331077397039359641916856324081) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS005G032082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082E2AtanP6_exact : (q11EdgeS005G032082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G032082E2AtanP6 := by
  have hBridge1 : q11EdgeS005G032082E2AtanP6 = N3.frac (27876401373764457386570598807693244036645994877678161796940179995163850438328870522004160137331077397039359641916856324081) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_d877101f129eed5a
  have hBridge2 : q11EdgeS005G032082E2AtanP5 = N3.frac (160089896621881258169230536918273034223635912474942762664803705221019851761772526286612137384265567401) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_cafe71c4919f78d0
  have hBridge3 : q11EdgeS005G032082E2AtanDown = N3.frac (-13195820291) (274877906944) := by simp only [q11EdgeS005G032082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-13195820291 : Int) * (-13195820291 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (174129673152367324681 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G032082E2AtanDown * q11EdgeS005G032082E2AtanDown) = N3.frac (174129673152367324681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082E2AtanDown ^ 2) = (q11EdgeS005G032082E2AtanDown * q11EdgeS005G032082E2AtanDown) := pow_two q11EdgeS005G032082E2AtanDown
  have hBridge10 : (q11EdgeS005G032082E2AtanDown ^ 2) = N3.frac (174129673152367324681) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (160089896621881258169230536918273034223635912474942762664803705221019851761772526286612137384265567401 : Int) * (174129673152367324681 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (27876401373764457386570598807693244036645994877678161796940179995163850438328870522004160137331077397039359641916856324081 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G032082E2AtanP5 * (q11EdgeS005G032082E2AtanDown ^ 2)) = N3.frac (27876401373764457386570598807693244036645994877678161796940179995163850438328870522004160137331077397039359641916856324081) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27876401373764457386570598807693244036645994877678161796940179995163850438328870522004160137331077397039359641916856324081 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (27876401373764457386570598807693244036645994877678161796940179995163850438328870522004160137331077397039359641916856324081 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082E2AtanP5 * (q11EdgeS005G032082E2AtanDown ^ 2)) = q11EdgeS005G032082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082E2AtanDown ^ 2) 5 q11EdgeS005G032082E2AtanP5 q11EdgeS005G032082E2AtanP6 q11EdgeS005G032082E2AtanP5_exact hBridge19
def q11EdgeS005G032082E2AtanSeries : QI := ⟨((-110516651011282330893803172633604636097891456729207726136252087700475611907716815040022773700771087410403204545873668712930711588198750705718995474703339 : Rat) / (45045 * 2 ^ 494)), ((-110516651009186939523091612027267379752957235368698408753005222350970785117328288818014764072912256160077899634604888188490363100178801036834553983147029 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS005G032082E2AtanShifted : QI := ⟨((43286396264140204451343194315680897764501644780698374765274122267230859467929467168522988205967409523851852284700301285769997526368342713368706432059718977943111527941 : Rat) / (4295825958251953125 * 2 ^ 494)), ((43286396264340036545089319475348252329086851329359062450511942213484648865212984585179442575245754528574705761908383155673063810736274594328313553559827600047300874747 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS005G032082E2AtanPositive : QI := ⟨((301844955958527227755092674782003480773256124017860740851296032462895168176313774869556759600667808119225096451966867279354851658965791818345633243969258038229707058693 : Rat) / (4295825958251953125 * 2 ^ 494)), ((301844955958727059849937387156116021822705268435396687725927958685214142147741438577200127016626905798622318588647566304264905475461565584682782975348066197924692038139 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS005G032082E2AtanValue : QI := ⟨((-1510494726765 : Rat) / 1099511627776), ((-1510494726763 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_91159d0ba9043ee4 : q11EdgeS005G032082E2AtanSeries.lo = N3.frac (-110516651011282330893803172633604636097891456729207726136252087700475611907716815040022773700771087410403204545873668712930711588198750705718995474703339) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G032082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2fa51fbfd6a732db : q11EdgeS005G032082E2AtanSeries.hi = N3.frac (-110516651009186939523091612027267379752957235368698408753005222350970785117328288818014764072912256160077899634604888188490363100178801036834553983147029) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G032082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082E2AtanSeries_exact : atser q11EdgeS005G032082E2AtanRatio = q11EdgeS005G032082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G032082E2AtanRatio q11EdgeS005G032082E2AtanDown q11EdgeS005G032082E2AtanUp q11EdgeS005G032082E2AtanH0 q11EdgeS005G032082E2AtanP6 q11EdgeS005G032082E2AtanSeries
    q11EdgeS005G032082E2AtanDown_exact q11EdgeS005G032082E2AtanUp_exact q11EdgeS005G032082E2AtanH0_exact q11EdgeS005G032082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082E2AtanDown = N3.frac (-13195820291) (274877906944) := by simp only [q11EdgeS005G032082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G032082E2AtanUp = N3.frac (-52783281163) (1099511627776) := by simp only [q11EdgeS005G032082E2AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G032082E2AtanH0 = N3.frac (8526451004575592850854515801625028308322727665168963724324793612701503245847178836490976244547330718849938737835944973) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_7234b86fadc6f83a
  have hBridge7 : q11EdgeS005G032082E2AtanP6 = N3.frac (27876401373764457386570598807693244036645994877678161796940179995163850438328870522004160137331077397039359641916856324081) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_d877101f129eed5a
  have hInt8 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-13195820291 : Int) * 1 < (0 : Int) * 274877906944 := by decide +kernel
  have hBridge11 : q11EdgeS005G032082E2AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-13195820291 : Int) * (8526451004575592850854515801625028308322727665168963724324793612701503245847178836490976244547330718849938737835944973 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (-112513515176395941984660556304063679324414453900503665456888041828873691857752563975673395566196644809687637780842492103872847143 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G032082E2AtanDown * q11EdgeS005G032082E2AtanH0) = N3.frac (-112513515176395941984660556304063679324414453900503665456888041828873691857752563975673395566196644809687637780842492103872847143) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G032082E2AtanDown) = N3.frac (13195820291) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-13195820291) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (13195820291 : Int) * (27876401373764457386570598807693244036645994877678161796940179995163850438328870522004160137331077397039359641916856324081 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (367851982887981301836313138650578916562387966790747550407644248893375419483789353765374258326606777700743445288452946816239731727571 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G032082E2AtanDown) * q11EdgeS005G032082E2AtanP6) = N3.frac (367851982887981301836313138650578916562387966790747550407644248893375419483789353765374258326606777700743445288452946816239731727571) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (367851982887981301836313138650578916562387966790747550407644248893375419483789353765374258326606777700743445288452946816239731727571 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (367851982887981301836313138650578916562387966790747550407644248893375419483789353765374258326606777700743445288452946816239731727571 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G032082E2AtanDown) * q11EdgeS005G032082E2AtanP6) / (13 : Rat)) = N3.frac (367851982887981301836313138650578916562387966790747550407644248893375419483789353765374258326606777700743445288452946816239731727571) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-112513515176395941984660556304063679324414453900503665456888041828873691857752563975673395566196644809687637780842492103872847143 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (367851982887981301836313138650578916562387966790747550407644248893375419483789353765374258326606777700743445288452946816239731727571 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-110516651011282330893803172633604636097891456729207726136252087700475611907716815040022773700771087410403204545873668712930711588198750705718995474703339 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G032082E2AtanDown * q11EdgeS005G032082E2AtanH0) - (((-q11EdgeS005G032082E2AtanDown) * q11EdgeS005G032082E2AtanP6) / (13 : Rat))) = N3.frac (-110516651011282330893803172633604636097891456729207726136252087700475611907716815040022773700771087410403204545873668712930711588198750705718995474703339) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-112513515176395941984660556304063679324414453900503665456888041828873691857752563975673395566196644809687637780842492103872847143 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (367851982887981301836313138650578916562387966790747550407644248893375419483789353765374258326606777700743445288452946816239731727571 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-110516651011282328344588931219894214372241405880695834358903477840595087582742170208931116678110865816359594342488699246778635739219829269177654602636309 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G032082E2AtanDown * q11EdgeS005G032082E2AtanH0) + (((-q11EdgeS005G032082E2AtanDown) * q11EdgeS005G032082E2AtanP6) / (13 : Rat))) = N3.frac (-110516651011282328344588931219894214372241405880695834358903477840595087582742170208931116678110865816359594342488699246778635739219829269177654602636309) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-52783281163 : Int) * 274877906944 - (-13195820291 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge44 : (q11EdgeS005G032082E2AtanUp - q11EdgeS005G032082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-110516651011282328344588931219894214372241405880695834358903477840595087582742170208931116678110865816359594342488699246778635739219829269177654602636309 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-110516651009186939523091612027267379752957235368698408753005222350970785117328288818014764072912256160077899634604888188490363100178801036834553983147029 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G032082E2AtanDown * q11EdgeS005G032082E2AtanH0) + (((-q11EdgeS005G032082E2AtanDown) * q11EdgeS005G032082E2AtanP6) / (13 : Rat))) + (q11EdgeS005G032082E2AtanUp - q11EdgeS005G032082E2AtanDown)) = N3.frac (-110516651009186939523091612027267379752957235368698408753005222350970785117328288818014764072912256160077899634604888188490363100178801036834553983147029) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G032082E2AtanSeries.lo = N3.frac (-110516651011282330893803172633604636097891456729207726136252087700475611907716815040022773700771087410403204545873668712930711588198750705718995474703339) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_91159d0ba9043ee4
  have hBridge53 : q11EdgeS005G032082E2AtanSeries.hi = N3.frac (-110516651009186939523091612027267379752957235368698408753005222350970785117328288818014764072912256160077899634604888188490363100178801036834553983147029) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2fa51fbfd6a732db
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-110516651011282330893803172633604636097891456729207726136252087700475611907716815040022773700771087410403204545873668712930711588198750705718995474703339 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-110516651011282330893803172633604636097891456729207726136252087700475611907716815040022773700771087410403204545873668712930711588198750705718995474703339 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G032082E2AtanDown * q11EdgeS005G032082E2AtanH0) - (((-q11EdgeS005G032082E2AtanDown) * q11EdgeS005G032082E2AtanP6) / (13 : Rat))) = q11EdgeS005G032082E2AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-110516651009186939523091612027267379752957235368698408753005222350970785117328288818014764072912256160077899634604888188490363100178801036834553983147029 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-110516651009186939523091612027267379752957235368698408753005222350970785117328288818014764072912256160077899634604888188490363100178801036834553983147029 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G032082E2AtanDown * q11EdgeS005G032082E2AtanH0) + (((-q11EdgeS005G032082E2AtanDown) * q11EdgeS005G032082E2AtanP6) / (13 : Rat))) + (q11EdgeS005G032082E2AtanUp - q11EdgeS005G032082E2AtanDown)) = q11EdgeS005G032082E2AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_4da71c6b247b1581 : q11EdgeS005G032082E2AtanShifted.lo = N3.frac (43286396264140204451343194315680897764501644780698374765274122267230859467929467168522988205967409523851852284700301285769997526368342713368706432059718977943111527941) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G032082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b949d926ab019d1b : q11EdgeS005G032082E2AtanShifted.hi = N3.frac (43286396264340036545089319475348252329086851329359062450511942213484648865212984585179442575245754528574705761908383155673063810736274594328313553559827600047300874747) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G032082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082E2AtanShifted_exact : atanS q11EdgeS005G032082E2AtanReduced = q11EdgeS005G032082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G032082E2AtanReduced q11EdgeS005G032082E2AtanRatio q11EdgeS005G032082E2AtanIndex q11EdgeS005G032082E2AtanSeries q11EdgeS005G032082E2AtanShifted
    q11EdgeS005G032082E2AtanIndex_exact q11EdgeS005G032082E2AtanRatio_exact q11EdgeS005G032082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G032082E2AtanSeries.lo = N3.frac (-110516651011282330893803172633604636097891456729207726136252087700475611907716815040022773700771087410403204545873668712930711588198750705718995474703339) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_91159d0ba9043ee4
  have hBridge9 : q11EdgeS005G032082E2AtanSeries.hi = N3.frac (-110516651009186939523091612027267379752957235368698408753005222350970785117328288818014764072912256160077899634604888188490363100178801036834553983147029) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2fa51fbfd6a732db
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-110516651011282330893803172633604636097891456729207726136252087700475611907716815040022773700771087410403204545873668712930711588198750705718995474703339 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (43286396264140204451343194315680897764501644780698374765274122267230859467929467168522988205967409523851852284700301285769997526368342713368706432059718977943111527941 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G032082E2AtanSeries.lo) = N3.frac (43286396264140204451343194315680897764501644780698374765274122267230859467929467168522988205967409523851852284700301285769997526368342713368706432059718977943111527941) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-110516651009186939523091612027267379752957235368698408753005222350970785117328288818014764072912256160077899634604888188490363100178801036834553983147029 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (43286396264340036545089319475348252329086851329359062450511942213484648865212984585179442575245754528574705761908383155673063810736274594328313553559827600047300874747 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G032082E2AtanSeries.hi) = N3.frac (43286396264340036545089319475348252329086851329359062450511942213484648865212984585179442575245754528574705761908383155673063810736274594328313553559827600047300874747) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G032082E2AtanShifted.lo = N3.frac (43286396264140204451343194315680897764501644780698374765274122267230859467929467168522988205967409523851852284700301285769997526368342713368706432059718977943111527941) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4da71c6b247b1581
  have hBridge21 : q11EdgeS005G032082E2AtanShifted.hi = N3.frac (43286396264340036545089319475348252329086851329359062450511942213484648865212984585179442575245754528574705761908383155673063810736274594328313553559827600047300874747) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b949d926ab019d1b
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (43286396264140204451343194315680897764501644780698374765274122267230859467929467168522988205967409523851852284700301285769997526368342713368706432059718977943111527941 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (43286396264140204451343194315680897764501644780698374765274122267230859467929467168522988205967409523851852284700301285769997526368342713368706432059718977943111527941 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G032082E2AtanSeries.lo) = q11EdgeS005G032082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (43286396264340036545089319475348252329086851329359062450511942213484648865212984585179442575245754528574705761908383155673063810736274594328313553559827600047300874747 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (43286396264340036545089319475348252329086851329359062450511942213484648865212984585179442575245754528574705761908383155673063810736274594328313553559827600047300874747 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G032082E2AtanSeries.hi) = q11EdgeS005G032082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G032082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_39fcbe2d85428b7e : q11EdgeS005G032082E2AtanPositive.lo = N3.frac (301844955958527227755092674782003480773256124017860740851296032462895168176313774869556759600667808119225096451966867279354851658965791818345633243969258038229707058693) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G032082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b5842798a986d96c : q11EdgeS005G032082E2AtanPositive.hi = N3.frac (301844955958727059849937387156116021822705268435396687725927958685214142147741438577200127016626905798622318588647566304264905475461565584682782975348066197924692038139) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G032082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082E2AtanPositive_exact : atanP q11EdgeS005G032082E2AtanMagnitude = q11EdgeS005G032082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G032082E2AtanMagnitude q11EdgeS005G032082E2AtanReduced q11EdgeS005G032082E2AtanShifted q11EdgeS005G032082E2AtanPositive
    q11EdgeS005G032082E2AtanReduced_exact q11EdgeS005G032082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082E2AtanMagnitude = N3.frac (12324315350260554826319) (2459913619230000000000) := by simp only [q11EdgeS005G032082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (2459913619230000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 2459913619230000000000 < (12324315350260554826319 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G032082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G032082E2AtanShifted.lo = N3.frac (43286396264140204451343194315680897764501644780698374765274122267230859467929467168522988205967409523851852284700301285769997526368342713368706432059718977943111527941) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4da71c6b247b1581
  have hBridge24 : q11EdgeS005G032082E2AtanShifted.hi = N3.frac (43286396264340036545089319475348252329086851329359062450511942213484648865212984585179442575245754528574705761908383155673063810736274594328313553559827600047300874747) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b949d926ab019d1b
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (43286396264340036545089319475348252329086851329359062450511942213484648865212984585179442575245754528574705761908383155673063810736274594328313553559827600047300874747 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (301844955958527227755092674782003480773256124017860740851296032462895168176313774869556759600667808119225096451966867279354851658965791818345633243969258038229707058693 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G032082E2AtanShifted.hi) = N3.frac (301844955958527227755092674782003480773256124017860740851296032462895168176313774869556759600667808119225096451966867279354851658965791818345633243969258038229707058693) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (43286396264140204451343194315680897764501644780698374765274122267230859467929467168522988205967409523851852284700301285769997526368342713368706432059718977943111527941 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (301844955958727059849937387156116021822705268435396687725927958685214142147741438577200127016626905798622318588647566304264905475461565584682782975348066197924692038139 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G032082E2AtanShifted.lo) = N3.frac (301844955958727059849937387156116021822705268435396687725927958685214142147741438577200127016626905798622318588647566304264905475461565584682782975348066197924692038139) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G032082E2AtanPositive.lo = N3.frac (301844955958527227755092674782003480773256124017860740851296032462895168176313774869556759600667808119225096451966867279354851658965791818345633243969258038229707058693) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_39fcbe2d85428b7e
  have hBridge46 : q11EdgeS005G032082E2AtanPositive.hi = N3.frac (301844955958727059849937387156116021822705268435396687725927958685214142147741438577200127016626905798622318588647566304264905475461565584682782975348066197924692038139) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b5842798a986d96c
  have hInt47 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (301844955958527227755092674782003480773256124017860740851296032462895168176313774869556759600667808119225096451966867279354851658965791818345633243969258038229707058693 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (301844955958527227755092674782003480773256124017860740851296032462895168176313774869556759600667808119225096451966867279354851658965791818345633243969258038229707058693 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G032082E2AtanShifted.hi) = q11EdgeS005G032082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (301844955958727059849937387156116021822705268435396687725927958685214142147741438577200127016626905798622318588647566304264905475461565584682782975348066197924692038139 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (301844955958727059849937387156116021822705268435396687725927958685214142147741438577200127016626905798622318588647566304264905475461565584682782975348066197924692038139 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G032082E2AtanShifted.lo) = q11EdgeS005G032082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G032082E2AtanValue_exact : atanI q11EdgeS005G032082E2AtanArgument = q11EdgeS005G032082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G032082E2AtanArgument q11EdgeS005G032082E2AtanMagnitude q11EdgeS005G032082E2AtanPositive q11EdgeS005G032082E2AtanValue
    q11EdgeS005G032082E2AtanMagnitude_exact q11EdgeS005G032082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082E2AtanArgument = N3.frac (-12324315350260554826319) (2459913619230000000000) := by simp only [q11EdgeS005G032082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (2459913619230000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-12324315350260554826319 : Int) * 1 < (0 : Int) * 2459913619230000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G032082E2AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G032082E2AtanPositive.lo = N3.frac (301844955958527227755092674782003480773256124017860740851296032462895168176313774869556759600667808119225096451966867279354851658965791818345633243969258038229707058693) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_39fcbe2d85428b7e
  have hBridge10 : q11EdgeS005G032082E2AtanPositive.hi = N3.frac (301844955958727059849937387156116021822705268435396687725927958685214142147741438577200127016626905798622318588647566304264905475461565584682782975348066197924692038139) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b5842798a986d96c
  have hBridge11 : (-q11EdgeS005G032082E2AtanPositive.hi) = N3.frac (-301844955958727059849937387156116021822705268435396687725927958685214142147741438577200127016626905798622318588647566304264905475461565584682782975348066197924692038139) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (301844955958727059849937387156116021822705268435396687725927958685214142147741438577200127016626905798622318588647566304264905475461565584682782975348066197924692038139) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-1510494726765 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (-301844955958727059849937387156116021822705268435396687725927958685214142147741438577200127016626905798622318588647566304264905475461565584682782975348066197924692038139 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 25863856301697046032762842284980899996481712417217491604402711372802491375451631228631898824818031794088958911539964738728364408191218875730376466018464082281036251136 rfl
  have hInt14 : (-301844955958727059849937387156116021822705268435396687725927958685214142147741438577200127016626905798622318588647566304264905475461565584682782975348066197924692038139 : Int) * 1099511627776 < ((-1510494726765 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 193853586587340250940024731490070937882339542795819423224426546824580117960698903706241833069705399207308547514028412336780157567548688642428750061981535917718963748863 rfl
  have hBridge15 : (rdn (-q11EdgeS005G032082E2AtanPositive.hi)) = N3.frac (-1510494726765) 1099511627776 := root129_rdn_cert (-1510494726765 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G032082E2AtanPositive.lo) = N3.frac (-301844955958527227755092674782003480773256124017860740851296032462895168176313774869556759600667808119225096451966867279354851658965791818345633243969258038229707058693) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (301844955958527227755092674782003480773256124017860740851296032462895168176313774869556759600667808119225096451966867279354851658965791818345633243969258038229707058693) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-1510494726763 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (-301844955958527227755092674782003480773256124017860740851296032462895168176313774869556759600667808119225096451966867279354851658965791818345633243969258038229707058693 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 25864125297257469466984761205377148773112804324189578335846985990025719866979376704984536640518490787147594926360831426249256482449085726125754475082354496822398943231 rfl
  have hInt19 : (-301844955958527227755092674782003480773256124017860740851296032462895168176313774869556759600667808119225096451966867279354851658965791818345633243969258038229707058693 : Int) * 1099511627776 ≤ (-1510494726763 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 193853317591779827505802812569674689105708450888847336492982272207356889469171158229889195254004940214249911499207545649259265493290821792033372052917645503177601056768 rfl
  have hBridge20 : (rup (-q11EdgeS005G032082E2AtanPositive.lo)) = N3.frac (-1510494726763) 1099511627776 := root129_rup_cert (-1510494726763 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G032082E2AtanValue.lo = N3.frac (-1510494726765) (1099511627776) := by simp only [q11EdgeS005G032082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G032082E2AtanValue.hi = N3.frac (-1510494726763) (1099511627776) := by simp only [q11EdgeS005G032082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1510494726765 : Int) * 1099511627776 = (-1510494726765 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G032082E2AtanPositive.hi)) = q11EdgeS005G032082E2AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1510494726763 : Int) * 1099511627776 = (-1510494726763 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G032082E2AtanPositive.lo)) = q11EdgeS005G032082E2AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G032082E2 : EV := ⟨⟨((-10583032009 : Rat) / 274877906944), ((-1322879001 : Rat) / 34359738368)⟩, ⟨((818523638621 : Rat) / 1099511627776), ((409261819311 : Rat) / 549755813888)⟩, ⟨((-1510494726765 : Rat) / 1099511627776), ((-1510494726763 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G032082E2AtU_exact : edge q11EdgeS005G032082E2U q11EdgeS005G032082Y = q11EdgeS005G032082E2 := by
  refine q11Edge082_exact q11EdgeS005G032082E2U q11EdgeS005G032082Y q11EdgeS005G032082E2LogArgument q11EdgeS005G032082E2AtanArgument q11EdgeS005G032082E2LogValue q11EdgeS005G032082E2AtanValue q11EdgeS005G032082E2
    q11EdgeS005G032082E2LogArgument_exact q11EdgeS005G032082E2AtanArgument_exact q11EdgeS005G032082E2LogValue_exact q11EdgeS005G032082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082E2U = N3.frac (-12324315350260554826319) (5969507650572297845000) := by simp only [q11EdgeS005G032082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-12324315350260554826319 : Int) * 1 < (0 : Int) * 5969507650572297845000 := by decide +kernel
  have hBridge19 : q11EdgeS005G032082E2U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (5213543799626461 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 5213543799626461 ≤ (2148396174000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G032082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G032082E2LogValue.lo = N3.frac (818523638621) (549755813888) := by simp only [q11EdgeS005G032082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G032082E2LogValue.hi = N3.frac (409261819311) (274877906944) := by simp only [q11EdgeS005G032082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (818523638621 : Int) * (1099511627776 : Int) = (818523638621 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082E2LogValue.lo) = N3.frac (818523638621) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (409261819311 : Int) * (549755813888 : Int) = (409261819311 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082E2LogValue.hi) = N3.frac (409261819311) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G032082E2AtanValue.lo = N3.frac (-1510494726765) (1099511627776) := by simp only [q11EdgeS005G032082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G032082E2AtanValue.hi = N3.frac (-1510494726763) (1099511627776) := by simp only [q11EdgeS005G032082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((409261819311 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-140493994577 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082E2LogValue.hi) - (1 : Rat)) = N3.frac (-140493994577) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (3281771536951016310764323471360000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-12324315350260554826319 : Int) * (-140493994577 : Int) * (3281771536951016310764323471360000 : Int) = (1731492293984744245305872762872063 : Int) * 5969507650572297845000 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeS005G032082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082E2LogValue.hi) - (1 : Rat))) = N3.frac (1731492293984744245305872762872063) (3281771536951016310764323471360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (5213543799626461 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (44784000231318454022438912 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (2148396174000000 : Int) * (-1510494726765 : Int) * (44784000231318454022438912 : Int) = (-25352664779914854664921875 : Int) * 5213543799626461 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G032082Y * q11EdgeS005G032082E2AtanValue.lo) = N3.frac (-25352664779914854664921875) (44784000231318454022438912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (3281771536951016310764323471360000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (44784000231318454022438912 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (3281771536951016310764323471360000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((1731492293984744245305872762872063 : Int) * 44784000231318454022438912 + (-25352664779914854664921875 : Int) * 3281771536951016310764323471360000) * (3281771536951016310764323471360000 : Int) = (-126350981087416304539602237127937 : Int) * 3281771536951016310764323471360000 * 44784000231318454022438912 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G032082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G032082Y * q11EdgeS005G032082E2AtanValue.lo)) = N3.frac (-126350981087416304539602237127937) (3281771536951016310764323471360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((818523638621 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-280987989155 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082E2LogValue.lo) - (1 : Rat)) = N3.frac (-280987989155) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (1312708614780406524305729388544000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-12324315350260554826319 : Int) * (-280987989155 : Int) * (1312708614780406524305729388544000 : Int) = (692596917596362561192401216114089 : Int) * 5969507650572297845000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G032082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082E2LogValue.lo) - (1 : Rat))) = N3.frac (692596917596362561192401216114089) (1312708614780406524305729388544000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (5213543799626461 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (44784000231318454022438912 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (2148396174000000 : Int) * (-1510494726763 : Int) * (44784000231318454022438912 : Int) = (-25352664779881285974703125 : Int) * 5213543799626461 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G032082Y * q11EdgeS005G032082E2AtanValue.hi) = N3.frac (-25352664779881285974703125) (44784000231318454022438912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1312708614780406524305729388544000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (44784000231318454022438912 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1312708614780406524305729388544000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((692596917596362561192401216114089 : Int) * 44784000231318454022438912 + (-25352664779881285974703125 : Int) * 1312708614780406524305729388544000) * (1312708614780406524305729388544000 : Int) = (-50540392431517693298096783885911 : Int) * 1312708614780406524305729388544000 * 44784000231318454022438912 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G032082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G032082Y * q11EdgeS005G032082E2AtanValue.hi)) = N3.frac (-50540392431517693298096783885911) (1312708614780406524305729388544000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (3281771536951016310764323471360000 : Nat) := by decide +kernel
  have hInt79 : (-42332128036 : Int) * 3281771536951016310764323471360000 ≤ (-126350981087416304539602237127937 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-126350981087416304539602237127937 : Int) * 1099511627776 < ((-42332128036 : Int)+1) * 3281771536951016310764323471360000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G032082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G032082Y * q11EdgeS005G032082E2AtanValue.lo))) = N3.frac (-42332128036) 1099511627776 := root129_rdn_cert (-42332128036 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1312708614780406524305729388544000 : Nat) := by decide +kernel
  have hInt83 : ((-42332128032 : Int)-1) * 1312708614780406524305729388544000 < (-50540392431517693298096783885911 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-50540392431517693298096783885911 : Int) * 1099511627776 ≤ (-42332128032 : Int) * 1312708614780406524305729388544000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G032082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G032082Y * q11EdgeS005G032082E2AtanValue.hi))) = N3.frac (-42332128032) 1099511627776 := root129_rup_cert (-42332128032 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G032082E2.g.lo = N3.frac (-10583032009) (274877906944) := by simp only [q11EdgeS005G032082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-42332128036 : Int) * 274877906944 = (-10583032009 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G032082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G032082Y * q11EdgeS005G032082E2AtanValue.lo))) = q11EdgeS005G032082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G032082E2.g.hi = N3.frac (-1322879001) (34359738368) := by simp only [q11EdgeS005G032082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-42332128032 : Int) * 34359738368 = (-1322879001 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G032082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G032082Y * q11EdgeS005G032082E2AtanValue.hi))) = q11EdgeS005G032082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G032082E2.l.lo = N3.frac (818523638621) (1099511627776) := by simp only [q11EdgeS005G032082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (818523638621 : Int) * 1099511627776 = (818523638621 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082E2LogValue.lo) = q11EdgeS005G032082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G032082E2.l.hi = N3.frac (409261819311) (549755813888) := by simp only [q11EdgeS005G032082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (409261819311 : Int) * 549755813888 = (409261819311 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082E2LogValue.hi) = q11EdgeS005G032082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G032082E2.a.lo = N3.frac (-1510494726765) (1099511627776) := by simp only [q11EdgeS005G032082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-1510494726765 : Int) * 1099511627776 = (-1510494726765 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G032082E2AtanValue.lo = q11EdgeS005G032082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G032082E2.a.hi = N3.frac (-1510494726763) (1099511627776) := by simp only [q11EdgeS005G032082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-1510494726763 : Int) * 1099511627776 = (-1510494726763 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G032082E2AtanValue.hi = q11EdgeS005G032082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G032082E2_exact : edge (q11EdgeS005G032082X - 2) q11EdgeS005G032082Y = q11EdgeS005G032082E2 := by
  rw [q11EdgeS005G032082E2U_exact]
  exact q11EdgeS005G032082E2AtU_exact

end Li2Lean.P0.Q11Data
end
