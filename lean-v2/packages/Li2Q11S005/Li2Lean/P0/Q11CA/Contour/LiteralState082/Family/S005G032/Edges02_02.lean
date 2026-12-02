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

def q11EdgeS005G032082P02U : Rat := ((-3370053874402108058819 : Rat) / 5969507650572297845000)
def q11EdgeS005G032082P02LogArgument : Rat := ((17408438130445896944733772520579184363674761 : Rat) / 35635021590241195227939553323391644025000000)
def q11EdgeS005G032082P02AtanArgument : Rat := ((-3370053874402108058819 : Rat) / 2459913619230000000000)
theorem q11EdgeS005G032082P02U_exact : q11EdgeS005G032082X - pinnedEdge 2 = q11EdgeS005G032082P02U := by
  have hBridge1 : q11EdgeS005G032082X = N3.frac (-385300049115959136319) (5969507650572297845000) := by simp only [q11EdgeS005G032082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-385300049115959136319 : Int) * 32 - (16 : Int) * 5969507650572297845000) * (5969507650572297845000 : Int) = (-3370053874402108058819 : Int) * 5969507650572297845000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G032082X - pinnedEdge 2) = N3.frac (-3370053874402108058819) (5969507650572297845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G032082P02U = N3.frac (-3370053874402108058819) (5969507650572297845000) := by simp only [q11EdgeS005G032082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-3370053874402108058819 : Int) * 5969507650572297845000 = (-3370053874402108058819 : Int) * 5969507650572297845000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G032082X - pinnedEdge 2) = q11EdgeS005G032082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G032082P02LogArgument_exact : q11EdgeS005G032082P02U ^ 2 + q11EdgeS005G032082Y ^ 2 = q11EdgeS005G032082P02LogArgument := by
  have hBridge1 : q11EdgeS005G032082P02U = N3.frac (-3370053874402108058819) (5969507650572297845000) := by simp only [q11EdgeS005G032082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (35635021590241195227939553323391644025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-3370053874402108058819 : Int) * (-3370053874402108058819 : Int) * (35635021590241195227939553323391644025000000 : Int) = (11357263116372659518940872520579184363674761 : Int) * 5969507650572297845000 * 5969507650572297845000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082P02U * q11EdgeS005G032082P02U) = N3.frac (11357263116372659518940872520579184363674761) (35635021590241195227939553323391644025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P02U ^ 2) = (q11EdgeS005G032082P02U * q11EdgeS005G032082P02U) := pow_two q11EdgeS005G032082P02U
  have hBridge8 : (q11EdgeS005G032082P02U ^ 2) = N3.frac (11357263116372659518940872520579184363674761) (35635021590241195227939553323391644025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((11357263116372659518940872520579184363674761 : Int) * 27181038950623516125123131384521 + (4615606120457838276000000000000 : Int) * 35635021590241195227939553323391644025000000) * (35635021590241195227939553323391644025000000 : Int) = (17408438130445896944733772520579184363674761 : Int) * 35635021590241195227939553323391644025000000 * 27181038950623516125123131384521 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G032082P02U ^ 2) + (q11EdgeS005G032082Y ^ 2)) = N3.frac (17408438130445896944733772520579184363674761) (35635021590241195227939553323391644025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G032082P02LogArgument = N3.frac (17408438130445896944733772520579184363674761) (35635021590241195227939553323391644025000000) := by simp only [q11EdgeS005G032082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (35635021590241195227939553323391644025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (35635021590241195227939553323391644025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (17408438130445896944733772520579184363674761 : Int) * 35635021590241195227939553323391644025000000 = (17408438130445896944733772520579184363674761 : Int) * 35635021590241195227939553323391644025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G032082P02U ^ 2) + (q11EdgeS005G032082Y ^ 2)) = q11EdgeS005G032082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G032082P02AtanArgument_exact : q11EdgeS005G032082P02U / q11EdgeS005G032082Y = q11EdgeS005G032082P02AtanArgument := by
  have hBridge1 : q11EdgeS005G032082P02U = N3.frac (-3370053874402108058819) (5969507650572297845000) := by simp only [q11EdgeS005G032082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082Y = N3.frac (2148396174000000) (5213543799626461) := by simp only [q11EdgeS005G032082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5213543799626461 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2459913619230000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2148396174000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-3370053874402108058819 : Int) * 5213543799626461 * (2459913619230000000000 : Int) = (-3370053874402108058819 : Int) * 5969507650572297845000 * (2148396174000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082P02U / q11EdgeS005G032082Y) = N3.frac (-3370053874402108058819) (2459913619230000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G032082P02AtanArgument = N3.frac (-3370053874402108058819) (2459913619230000000000) := by simp only [q11EdgeS005G032082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (2459913619230000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2459913619230000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-3370053874402108058819 : Int) * 2459913619230000000000 = (-3370053874402108058819 : Int) * 2459913619230000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G032082P02U / q11EdgeS005G032082Y) = q11EdgeS005G032082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G032082P02LogK : Int := -1
def q11EdgeS005G032082P02LogDown : Rat := ((1074267913511 : Rat) / 1099511627776)
def q11EdgeS005G032082P02LogUp : Rat := ((134283489189 : Rat) / 137438953472)
def q11EdgeS005G032082P02LogY : Rat := ((-25243714265 : Rat) / 2173779541287)
theorem q11EdgeS005G032082P02LogK_exact : logRed q11EdgeS005G032082P02LogArgument = q11EdgeS005G032082P02LogK := by
  have hBridge1 : q11EdgeS005G032082P02LogArgument = N3.frac (17408438130445896944733772520579184363674761) (35635021590241195227939553323391644025000000) := by simp only [q11EdgeS005G032082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (35635021590241195227939553323391644025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-16554948347454597520412439134663476082633159 : Int) * 17408438130445896944733772520579184363674761 + (8087431442396391570035596321077758038754814 : Int) * 35635021590241195227939553323391644025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G032082P02LogArgument.num = (17408438130445896944733772520579184363674761 : Int) ∧ q11EdgeS005G032082P02LogArgument.den = (35635021590241195227939553323391644025000000 : Nat) := N3.canonical hInt2 (-16554948347454597520412439134663476082633159) (8087431442396391570035596321077758038754814) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 17408438130445896944733772520579184363674761 := by decide +kernel
  have hInt6 : (17408438130445896944733772520579184363674761 : Nat) < 2 ^ (143 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 17408438130445896944733772520579184363674761 = 143 := N3.log2 hInt5 hInt6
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
  have hInt22 : (17408438130445896944733772520579184363674761 : Int) * 2 * (17817510795120597613969776661695822012500000 : Int) = (17408438130445896944733772520579184363674761 : Int) * 35635021590241195227939553323391644025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G032082P02LogArgument / pow2z (-1 : Int)) = N3.frac (17408438130445896944733772520579184363674761) (17817510795120597613969776661695822012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt42 : (17408438130445896944733772520579184363674761 : Int) * 3 ≤ (4 : Int) * 17817510795120597613969776661695822012500000 := by decide +kernel
  have hBridge43 : (q11EdgeS005G032082P02LogArgument / pow2z (-1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : 0 < (17817510795120597613969776661695822012500000 : Int) := by decide +kernel
  have hInt46 : (2 : Int) * 17817510795120597613969776661695822012500000 ≤ (17408438130445896944733772520579184363674761 : Int) * 3 := by decide +kernel
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G032082P02LogArgument / pow2z (-1 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (143 : Int) - 144 = -1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G032082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G032082P02LogArgument.den : Int) = -1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 17408438130445896944733772520579184363674761 : Int) - (Nat.log2 35635021590241195227939553323391644025000000 : Int)) = -1
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS005G032082P02LogArgument (-1) he hBridge43 hBridge47
theorem q11EdgeS005G032082P02LogDown_exact : rdn (q11EdgeS005G032082P02LogArgument / pow2z q11EdgeS005G032082P02LogK) = q11EdgeS005G032082P02LogDown := by
  have hInt1 : (-1 : Int) < 0 := by decide +kernel
  have hInt2 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge3 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge3]
  have hBridge6 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge5
  have hBridge7 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS005G032082P02LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G032082P02LogK]
  have hBridge9 : pow2z q11EdgeS005G032082P02LogK = N3.frac (1) (2) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G032082P02LogArgument = N3.frac (17408438130445896944733772520579184363674761) (35635021590241195227939553323391644025000000) := by simp only [q11EdgeS005G032082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (35635021590241195227939553323391644025000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (17817510795120597613969776661695822012500000 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (17408438130445896944733772520579184363674761 : Int) * 2 * (17817510795120597613969776661695822012500000 : Int) = (17408438130445896944733772520579184363674761 : Int) * 35635021590241195227939553323391644025000000 * (1 : Int) := by decide +kernel
  have hBridge16 : (q11EdgeS005G032082P02LogArgument / pow2z q11EdgeS005G032082P02LogK) = N3.frac (17408438130445896944733772520579184363674761) (17817510795120597613969776661695822012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (17817510795120597613969776661695822012500000 : Nat) := by decide +kernel
  have hInt18 : (1074267913511 : Int) * 17817510795120597613969776661695822012500000 ≤ (17408438130445896944733772520579184363674761 : Int) * 1099511627776 := by decide +kernel
  have hInt19 : (17408438130445896944733772520579184363674761 : Int) * 1099511627776 < ((1074267913511 : Int)+1) * 17817510795120597613969776661695822012500000 := by decide +kernel
  have hBridge20 : (rdn (q11EdgeS005G032082P02LogArgument / pow2z q11EdgeS005G032082P02LogK)) = N3.frac (1074267913511) 1099511627776 := root129_rdn_cert (1074267913511 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G032082P02LogDown = N3.frac (1074267913511) (1099511627776) := by simp only [q11EdgeS005G032082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1074267913511 : Int) * 1099511627776 = (1074267913511 : Int) * 1099511627776 := by decide +kernel
  have hBridge25 : (rdn (q11EdgeS005G032082P02LogArgument / pow2z q11EdgeS005G032082P02LogK)) = q11EdgeS005G032082P02LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS005G032082P02LogUp_exact : rup (q11EdgeS005G032082P02LogArgument / pow2z q11EdgeS005G032082P02LogK) = q11EdgeS005G032082P02LogUp := by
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
  have hBridge15 : pow2z q11EdgeS005G032082P02LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G032082P02LogK]
  have hBridge16 : pow2z q11EdgeS005G032082P02LogK = N3.frac (1) (2) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS005G032082P02LogArgument = N3.frac (17408438130445896944733772520579184363674761) (35635021590241195227939553323391644025000000) := by simp only [q11EdgeS005G032082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (35635021590241195227939553323391644025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (17817510795120597613969776661695822012500000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (17408438130445896944733772520579184363674761 : Int) * 2 * (17817510795120597613969776661695822012500000 : Int) = (17408438130445896944733772520579184363674761 : Int) * 35635021590241195227939553323391644025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G032082P02LogArgument / pow2z q11EdgeS005G032082P02LogK) = N3.frac (17408438130445896944733772520579184363674761) (17817510795120597613969776661695822012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (17817510795120597613969776661695822012500000 : Nat) := by decide +kernel
  have hInt25 : ((1074267913512 : Int)-1) * 17817510795120597613969776661695822012500000 < (17408438130445896944733772520579184363674761 : Int) * 1099511627776 := by decide +kernel
  have hInt26 : (17408438130445896944733772520579184363674761 : Int) * 1099511627776 ≤ (1074267913512 : Int) * 17817510795120597613969776661695822012500000 := by decide +kernel
  have hBridge27 : (rup (q11EdgeS005G032082P02LogArgument / pow2z q11EdgeS005G032082P02LogK)) = N3.frac (1074267913512) 1099511627776 := root129_rup_cert (1074267913512 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS005G032082P02LogUp = N3.frac (134283489189) (137438953472) := by simp only [q11EdgeS005G032082P02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt29 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1074267913512 : Int) * 137438953472 = (134283489189 : Int) * 1099511627776 := by decide +kernel
  have hBridge32 : (rup (q11EdgeS005G032082P02LogArgument / pow2z q11EdgeS005G032082P02LogK)) = q11EdgeS005G032082P02LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS005G032082P02LogY_exact : logCoordinate q11EdgeS005G032082P02LogDown = q11EdgeS005G032082P02LogY := by
  have hBridge1 : q11EdgeS005G032082P02LogDown = N3.frac (1074267913511) (1099511627776) := by simp only [q11EdgeS005G032082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1074267913511 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-25243714265 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G032082P02LogDown - (1 : Rat)) = N3.frac (-25243714265) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1074267913511 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2173779541287 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G032082P02LogDown + (1 : Rat)) = N3.frac (2173779541287) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2173779541287 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2173779541287 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-25243714265 : Int) * 1099511627776 * (2173779541287 : Int) = (-25243714265 : Int) * 1099511627776 * (2173779541287 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G032082P02LogDown - (1 : Rat)) / (q11EdgeS005G032082P02LogDown + (1 : Rat))) = N3.frac (-25243714265) (2173779541287) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G032082P02LogDown = ((q11EdgeS005G032082P02LogDown - (1 : Rat)) / (q11EdgeS005G032082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G032082P02LogDown = N3.frac (-25243714265) (2173779541287) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G032082P02LogY = N3.frac (-25243714265) (2173779541287) := by simp only [q11EdgeS005G032082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2173779541287 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2173779541287 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-25243714265 : Int) * 2173779541287 = (-25243714265 : Int) * 2173779541287 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G032082P02LogDown = q11EdgeS005G032082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G032082P02LogH0 : Rat := ((2355995703723099730995094699922313106472967481879328641802929337472609500191771505994042980328406302465000828967688219054924 : Rat) / 2355889791916588497063945587013002759332020044927569971226413463495870263886278333050586522211784320820431760515531314492849)
def q11EdgeS005G032082P02LogH1 : Rat := ((166202619474041178990698334716069546907962990247689260705144917117691758610929481295972909920128587 : Rat) / 498567513156354557389979560105370753526194843184727721546235992447476551047769447598918816927593921)
def q11EdgeS005G032082P02LogH2 : Rat := ((105520008817737900142812879752454046100019962279524230948114543295913634784 : Rat) / 527549221588784127135043263281349103960507543177230251481415797078193857045)
def q11EdgeS005G032082P02LogH3 : Rat := ((22330967711772333001843751440491764677749395861861 : Rat) / 156300377941518021500526558662418247822575117209127)
def q11EdgeS005G032082P02LogH4 : Rat := ((525093208497839981759516 : Rat) / 4725317494117920137616369)
def q11EdgeS005G032082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G032082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G032082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G032082P02LogP1 : Rat := ((637245109892964490225 : Rat) / 4725317494117920137616369)
def q11EdgeS005G032082P02LogP2 : Rat := ((406081330082496389610504699852794120550625 : Rat) / 22328625420216860214360936951774035403225016744161)
def q11EdgeS005G032082P02LogP3 : Rat := ((258773341813901598696458880746653388913859102542491049430140625 : Rat) / 105509844317756825427008652656269820792101508635446050296283159415638771409)
def q11EdgeS005G032082P02LogP4 : Rat := ((164902046641569387233269515273715069162240946216564745864965871819463924953187890625 : Rat) / 498567513156354557389979560105370753526194843184727721546235992447476551047769447598918816927593921)
def q11EdgeS005G032082P02LogP5 : Rat := ((105083022833681640114876221851697859949660598532399043441173857010890243594652334237409284865596181640625 : Rat) / 2355889791916588497063945587013002759332020044927569971226413463495870263886278333050586522211784320820431760515531314492849)
def q11EdgeS005G032082P02LogP6 : Rat := ((66963642433534353542283631240515740483463587685455988999418664571580610467837427193147104790203385304252778932552207275390625 : Rat) / 11132327247957282262447232762276881440869791856338339677896571243090232263925158194250277032502742304621318744832011134716786464630390360382955845281)
theorem q11EdgeS005G032082P02LogH6_exact : hsum (q11EdgeS005G032082P02LogY ^ 2) 6 0 = q11EdgeS005G032082P02LogH6 := by
  have hBridge1 : q11EdgeS005G032082P02LogY = N3.frac (-25243714265) (2173779541287) := by simp only [q11EdgeS005G032082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2173779541287 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2173779541287 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4725317494117920137616369 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-25243714265 : Int) * (-25243714265 : Int) * (4725317494117920137616369 : Int) = (637245109892964490225 : Int) * 2173779541287 * 2173779541287 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082P02LogY * q11EdgeS005G032082P02LogY) = N3.frac (637245109892964490225) (4725317494117920137616369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P02LogY ^ 2) = (q11EdgeS005G032082P02LogY * q11EdgeS005G032082P02LogY) := pow_two q11EdgeS005G032082P02LogY
  have hBridge8 : (q11EdgeS005G032082P02LogY ^ 2) = N3.frac (637245109892964490225) (4725317494117920137616369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082P02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G032082P02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G032082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G032082P02LogH5_exact : hsum (q11EdgeS005G032082P02LogY ^ 2) 5 1 = q11EdgeS005G032082P02LogH5 := by
  have hBridge1 : q11EdgeS005G032082P02LogY = N3.frac (-25243714265) (2173779541287) := by simp only [q11EdgeS005G032082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2173779541287 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2173779541287 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4725317494117920137616369 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-25243714265 : Int) * (-25243714265 : Int) * (4725317494117920137616369 : Int) = (637245109892964490225 : Int) * 2173779541287 * 2173779541287 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082P02LogY * q11EdgeS005G032082P02LogY) = N3.frac (637245109892964490225) (4725317494117920137616369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P02LogY ^ 2) = (q11EdgeS005G032082P02LogY * q11EdgeS005G032082P02LogY) := pow_two q11EdgeS005G032082P02LogY
  have hBridge8 : (q11EdgeS005G032082P02LogY ^ 2) = N3.frac (637245109892964490225) (4725317494117920137616369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082P02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G032082P02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G032082P02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G032082P02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4725317494117920137616369 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (637245109892964490225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4725317494117920137616369 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G032082P02LogY ^ 2) * q11EdgeS005G032082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G032082P02LogY ^ 2) * q11EdgeS005G032082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G032082P02LogY ^ 2) * q11EdgeS005G032082P02LogH6)) = q11EdgeS005G032082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G032082P02LogY ^ 2) 5 0 q11EdgeS005G032082P02LogH6 q11EdgeS005G032082P02LogH5 q11EdgeS005G032082P02LogH6_exact hBridge32
theorem q11EdgeS005G032082P02LogH4_exact : hsum (q11EdgeS005G032082P02LogY ^ 2) 4 2 = q11EdgeS005G032082P02LogH4 := by
  have hBridge1 : q11EdgeS005G032082P02LogY = N3.frac (-25243714265) (2173779541287) := by simp only [q11EdgeS005G032082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2173779541287 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2173779541287 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4725317494117920137616369 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-25243714265 : Int) * (-25243714265 : Int) * (4725317494117920137616369 : Int) = (637245109892964490225 : Int) * 2173779541287 * 2173779541287 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082P02LogY * q11EdgeS005G032082P02LogY) = N3.frac (637245109892964490225) (4725317494117920137616369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P02LogY ^ 2) = (q11EdgeS005G032082P02LogY * q11EdgeS005G032082P02LogY) := pow_two q11EdgeS005G032082P02LogY
  have hBridge8 : (q11EdgeS005G032082P02LogY ^ 2) = N3.frac (637245109892964490225) (4725317494117920137616369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082P02LogH4 = N3.frac (525093208497839981759516) (4725317494117920137616369) := by simp only [q11EdgeS005G032082P02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G032082P02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G032082P02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4725317494117920137616369 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4725317494117920137616369 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (637245109892964490225 : Int) * (1 : Int) * (4725317494117920137616369 : Int) = (57931373626633135475 : Int) * 4725317494117920137616369 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G032082P02LogY ^ 2) * q11EdgeS005G032082P02LogH5) = N3.frac (57931373626633135475) (4725317494117920137616369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4725317494117920137616369 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (4725317494117920137616369 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4725317494117920137616369 + (57931373626633135475 : Int) * 9) * (4725317494117920137616369 : Int) = (525093208497839981759516 : Int) * 9 * 4725317494117920137616369 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G032082P02LogY ^ 2) * q11EdgeS005G032082P02LogH5)) = N3.frac (525093208497839981759516) (4725317494117920137616369) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4725317494117920137616369 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4725317494117920137616369 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (525093208497839981759516 : Int) * 4725317494117920137616369 = (525093208497839981759516 : Int) * 4725317494117920137616369 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G032082P02LogY ^ 2) * q11EdgeS005G032082P02LogH5)) = q11EdgeS005G032082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G032082P02LogY ^ 2) 4 1 q11EdgeS005G032082P02LogH5 q11EdgeS005G032082P02LogH4 q11EdgeS005G032082P02LogH5_exact hBridge32
theorem q11EdgeS005G032082P02LogH3_exact : hsum (q11EdgeS005G032082P02LogY ^ 2) 3 3 = q11EdgeS005G032082P02LogH3 := by
  have hBridge1 : q11EdgeS005G032082P02LogY = N3.frac (-25243714265) (2173779541287) := by simp only [q11EdgeS005G032082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2173779541287 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2173779541287 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4725317494117920137616369 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-25243714265 : Int) * (-25243714265 : Int) * (4725317494117920137616369 : Int) = (637245109892964490225 : Int) * 2173779541287 * 2173779541287 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082P02LogY * q11EdgeS005G032082P02LogY) = N3.frac (637245109892964490225) (4725317494117920137616369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P02LogY ^ 2) = (q11EdgeS005G032082P02LogY * q11EdgeS005G032082P02LogY) := pow_two q11EdgeS005G032082P02LogY
  have hBridge8 : (q11EdgeS005G032082P02LogY ^ 2) = N3.frac (637245109892964490225) (4725317494117920137616369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082P02LogH3 = N3.frac (22330967711772333001843751440491764677749395861861) (156300377941518021500526558662418247822575117209127) := by simp only [q11EdgeS005G032082P02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G032082P02LogH4 = N3.frac (525093208497839981759516) (4725317494117920137616369) := by simp only [q11EdgeS005G032082P02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4725317494117920137616369 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4725317494117920137616369 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (22328625420216860214360936951774035403225016744161 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (637245109892964490225 : Int) * (525093208497839981759516 : Int) * (22328625420216860214360936951774035403225016744161 : Int) = (334613079353255354687784102532753503482731100 : Int) * 4725317494117920137616369 * 4725317494117920137616369 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G032082P02LogY ^ 2) * q11EdgeS005G032082P02LogH4) = N3.frac (334613079353255354687784102532753503482731100) (22328625420216860214360936951774035403225016744161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (22328625420216860214360936951774035403225016744161 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (156300377941518021500526558662418247822575117209127 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 22328625420216860214360936951774035403225016744161 + (334613079353255354687784102532753503482731100 : Int) * 7) * (156300377941518021500526558662418247822575117209127 : Int) = (22330967711772333001843751440491764677749395861861 : Int) * 7 * 22328625420216860214360936951774035403225016744161 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G032082P02LogY ^ 2) * q11EdgeS005G032082P02LogH4)) = N3.frac (22330967711772333001843751440491764677749395861861) (156300377941518021500526558662418247822575117209127) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (156300377941518021500526558662418247822575117209127 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (156300377941518021500526558662418247822575117209127 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (22330967711772333001843751440491764677749395861861 : Int) * 156300377941518021500526558662418247822575117209127 = (22330967711772333001843751440491764677749395861861 : Int) * 156300377941518021500526558662418247822575117209127 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G032082P02LogY ^ 2) * q11EdgeS005G032082P02LogH4)) = q11EdgeS005G032082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G032082P02LogY ^ 2) 3 2 q11EdgeS005G032082P02LogH4 q11EdgeS005G032082P02LogH3 q11EdgeS005G032082P02LogH4_exact hBridge32
theorem q11EdgeS005G032082P02LogH2_exact : hsum (q11EdgeS005G032082P02LogY ^ 2) 2 4 = q11EdgeS005G032082P02LogH2 := by
  have hBridge1 : q11EdgeS005G032082P02LogY = N3.frac (-25243714265) (2173779541287) := by simp only [q11EdgeS005G032082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2173779541287 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2173779541287 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4725317494117920137616369 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-25243714265 : Int) * (-25243714265 : Int) * (4725317494117920137616369 : Int) = (637245109892964490225 : Int) * 2173779541287 * 2173779541287 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082P02LogY * q11EdgeS005G032082P02LogY) = N3.frac (637245109892964490225) (4725317494117920137616369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P02LogY ^ 2) = (q11EdgeS005G032082P02LogY * q11EdgeS005G032082P02LogY) := pow_two q11EdgeS005G032082P02LogY
  have hBridge8 : (q11EdgeS005G032082P02LogY ^ 2) = N3.frac (637245109892964490225) (4725317494117920137616369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082P02LogH2 = N3.frac (105520008817737900142812879752454046100019962279524230948114543295913634784) (527549221588784127135043263281349103960507543177230251481415797078193857045) := by simp only [q11EdgeS005G032082P02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G032082P02LogH3 = N3.frac (22330967711772333001843751440491764677749395861861) (156300377941518021500526558662418247822575117209127) := by simp only [q11EdgeS005G032082P02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4725317494117920137616369 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (156300377941518021500526558662418247822575117209127 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (105509844317756825427008652656269820792101508635446050296283159415638771409 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (637245109892964490225 : Int) * (22330967711772333001843751440491764677749395861861 : Int) * (105509844317756825427008652656269820792101508635446050296283159415638771409 : Int) = (2032899996214943160845419236845061583690728815636130366276776054972675 : Int) * 4725317494117920137616369 * 156300377941518021500526558662418247822575117209127 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G032082P02LogY ^ 2) * q11EdgeS005G032082P02LogH3) = N3.frac (2032899996214943160845419236845061583690728815636130366276776054972675) (105509844317756825427008652656269820792101508635446050296283159415638771409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (105509844317756825427008652656269820792101508635446050296283159415638771409 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (527549221588784127135043263281349103960507543177230251481415797078193857045 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 105509844317756825427008652656269820792101508635446050296283159415638771409 + (2032899996214943160845419236845061583690728815636130366276776054972675 : Int) * 5) * (527549221588784127135043263281349103960507543177230251481415797078193857045 : Int) = (105520008817737900142812879752454046100019962279524230948114543295913634784 : Int) * 5 * 105509844317756825427008652656269820792101508635446050296283159415638771409 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G032082P02LogY ^ 2) * q11EdgeS005G032082P02LogH3)) = N3.frac (105520008817737900142812879752454046100019962279524230948114543295913634784) (527549221588784127135043263281349103960507543177230251481415797078193857045) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (527549221588784127135043263281349103960507543177230251481415797078193857045 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (527549221588784127135043263281349103960507543177230251481415797078193857045 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (105520008817737900142812879752454046100019962279524230948114543295913634784 : Int) * 527549221588784127135043263281349103960507543177230251481415797078193857045 = (105520008817737900142812879752454046100019962279524230948114543295913634784 : Int) * 527549221588784127135043263281349103960507543177230251481415797078193857045 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G032082P02LogY ^ 2) * q11EdgeS005G032082P02LogH3)) = q11EdgeS005G032082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G032082P02LogY ^ 2) 2 3 q11EdgeS005G032082P02LogH3 q11EdgeS005G032082P02LogH2 q11EdgeS005G032082P02LogH3_exact hBridge32
theorem q11EdgeS005G032082P02LogH1_exact : hsum (q11EdgeS005G032082P02LogY ^ 2) 1 5 = q11EdgeS005G032082P02LogH1 := by
  have hBridge1 : q11EdgeS005G032082P02LogY = N3.frac (-25243714265) (2173779541287) := by simp only [q11EdgeS005G032082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2173779541287 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2173779541287 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4725317494117920137616369 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-25243714265 : Int) * (-25243714265 : Int) * (4725317494117920137616369 : Int) = (637245109892964490225 : Int) * 2173779541287 * 2173779541287 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082P02LogY * q11EdgeS005G032082P02LogY) = N3.frac (637245109892964490225) (4725317494117920137616369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P02LogY ^ 2) = (q11EdgeS005G032082P02LogY * q11EdgeS005G032082P02LogY) := pow_two q11EdgeS005G032082P02LogY
  have hBridge8 : (q11EdgeS005G032082P02LogY ^ 2) = N3.frac (637245109892964490225) (4725317494117920137616369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082P02LogH1 = N3.frac (166202619474041178990698334716069546907962990247689260705144917117691758610929481295972909920128587) (498567513156354557389979560105370753526194843184727721546235992447476551047769447598918816927593921) := by simp only [q11EdgeS005G032082P02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G032082P02LogH2 = N3.frac (105520008817737900142812879752454046100019962279524230948114543295913634784) (527549221588784127135043263281349103960507543177230251481415797078193857045) := by simp only [q11EdgeS005G032082P02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4725317494117920137616369 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (527549221588784127135043263281349103960507543177230251481415797078193857045 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (498567513156354557389979560105370753526194843184727721546235992447476551047769447598918816927593921 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (637245109892964490225 : Int) * (105520008817737900142812879752454046100019962279524230948114543295913634784 : Int) * (498567513156354557389979560105370753526194843184727721546235992447476551047769447598918816927593921 : Int) = (13448421922993194038481347612629065898042519446686856399586301866241595006332096333304277597280 : Int) * 4725317494117920137616369 * 527549221588784127135043263281349103960507543177230251481415797078193857045 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G032082P02LogY ^ 2) * q11EdgeS005G032082P02LogH2) = N3.frac (13448421922993194038481347612629065898042519446686856399586301866241595006332096333304277597280) (498567513156354557389979560105370753526194843184727721546235992447476551047769447598918816927593921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (498567513156354557389979560105370753526194843184727721546235992447476551047769447598918816927593921 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (498567513156354557389979560105370753526194843184727721546235992447476551047769447598918816927593921 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 498567513156354557389979560105370753526194843184727721546235992447476551047769447598918816927593921 + (13448421922993194038481347612629065898042519446686856399586301866241595006332096333304277597280 : Int) * 3) * (498567513156354557389979560105370753526194843184727721546235992447476551047769447598918816927593921 : Int) = (166202619474041178990698334716069546907962990247689260705144917117691758610929481295972909920128587 : Int) * 3 * 498567513156354557389979560105370753526194843184727721546235992447476551047769447598918816927593921 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G032082P02LogY ^ 2) * q11EdgeS005G032082P02LogH2)) = N3.frac (166202619474041178990698334716069546907962990247689260705144917117691758610929481295972909920128587) (498567513156354557389979560105370753526194843184727721546235992447476551047769447598918816927593921) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (498567513156354557389979560105370753526194843184727721546235992447476551047769447598918816927593921 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (498567513156354557389979560105370753526194843184727721546235992447476551047769447598918816927593921 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (166202619474041178990698334716069546907962990247689260705144917117691758610929481295972909920128587 : Int) * 498567513156354557389979560105370753526194843184727721546235992447476551047769447598918816927593921 = (166202619474041178990698334716069546907962990247689260705144917117691758610929481295972909920128587 : Int) * 498567513156354557389979560105370753526194843184727721546235992447476551047769447598918816927593921 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G032082P02LogY ^ 2) * q11EdgeS005G032082P02LogH2)) = q11EdgeS005G032082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G032082P02LogY ^ 2) 1 4 q11EdgeS005G032082P02LogH2 q11EdgeS005G032082P02LogH1 q11EdgeS005G032082P02LogH2_exact hBridge32
theorem q11EdgeS005G032082P02LogH0_exact : hsum (q11EdgeS005G032082P02LogY ^ 2) 0 6 = q11EdgeS005G032082P02LogH0 := by
  have hBridge1 : q11EdgeS005G032082P02LogY = N3.frac (-25243714265) (2173779541287) := by simp only [q11EdgeS005G032082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2173779541287 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2173779541287 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4725317494117920137616369 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-25243714265 : Int) * (-25243714265 : Int) * (4725317494117920137616369 : Int) = (637245109892964490225 : Int) * 2173779541287 * 2173779541287 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082P02LogY * q11EdgeS005G032082P02LogY) = N3.frac (637245109892964490225) (4725317494117920137616369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P02LogY ^ 2) = (q11EdgeS005G032082P02LogY * q11EdgeS005G032082P02LogY) := pow_two q11EdgeS005G032082P02LogY
  have hBridge8 : (q11EdgeS005G032082P02LogY ^ 2) = N3.frac (637245109892964490225) (4725317494117920137616369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082P02LogH0 = N3.frac (2355995703723099730995094699922313106472967481879328641802929337472609500191771505994042980328406302465000828967688219054924) (2355889791916588497063945587013002759332020044927569971226413463495870263886278333050586522211784320820431760515531314492849) := by simp only [q11EdgeS005G032082P02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G032082P02LogH1 = N3.frac (166202619474041178990698334716069546907962990247689260705144917117691758610929481295972909920128587) (498567513156354557389979560105370753526194843184727721546235992447476551047769447598918816927593921) := by simp only [q11EdgeS005G032082P02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4725317494117920137616369 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (498567513156354557389979560105370753526194843184727721546235992447476551047769447598918816927593921 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2355889791916588497063945587013002759332020044927569971226413463495870263886278333050586522211784320820431760515531314492849 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (637245109892964490225 : Int) * (166202619474041178990698334716069546907962990247689260705144917117691758610929481295972909920128587 : Int) * (2355889791916588497063945587013002759332020044927569971226413463495870263886278333050586522211784320820431760515531314492849 : Int) = (105911806511233931149112909310347140947436951758670576515873976739236305493172943456458116621981644569068452156904562075 : Int) * 4725317494117920137616369 * 498567513156354557389979560105370753526194843184727721546235992447476551047769447598918816927593921 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G032082P02LogY ^ 2) * q11EdgeS005G032082P02LogH1) = N3.frac (105911806511233931149112909310347140947436951758670576515873976739236305493172943456458116621981644569068452156904562075) (2355889791916588497063945587013002759332020044927569971226413463495870263886278333050586522211784320820431760515531314492849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2355889791916588497063945587013002759332020044927569971226413463495870263886278333050586522211784320820431760515531314492849 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2355889791916588497063945587013002759332020044927569971226413463495870263886278333050586522211784320820431760515531314492849 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2355889791916588497063945587013002759332020044927569971226413463495870263886278333050586522211784320820431760515531314492849 + (105911806511233931149112909310347140947436951758670576515873976739236305493172943456458116621981644569068452156904562075 : Int) * 1) * (2355889791916588497063945587013002759332020044927569971226413463495870263886278333050586522211784320820431760515531314492849 : Int) = (2355995703723099730995094699922313106472967481879328641802929337472609500191771505994042980328406302465000828967688219054924 : Int) * 1 * 2355889791916588497063945587013002759332020044927569971226413463495870263886278333050586522211784320820431760515531314492849 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G032082P02LogY ^ 2) * q11EdgeS005G032082P02LogH1)) = N3.frac (2355995703723099730995094699922313106472967481879328641802929337472609500191771505994042980328406302465000828967688219054924) (2355889791916588497063945587013002759332020044927569971226413463495870263886278333050586522211784320820431760515531314492849) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2355889791916588497063945587013002759332020044927569971226413463495870263886278333050586522211784320820431760515531314492849 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2355889791916588497063945587013002759332020044927569971226413463495870263886278333050586522211784320820431760515531314492849 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2355995703723099730995094699922313106472967481879328641802929337472609500191771505994042980328406302465000828967688219054924 : Int) * 2355889791916588497063945587013002759332020044927569971226413463495870263886278333050586522211784320820431760515531314492849 = (2355995703723099730995094699922313106472967481879328641802929337472609500191771505994042980328406302465000828967688219054924 : Int) * 2355889791916588497063945587013002759332020044927569971226413463495870263886278333050586522211784320820431760515531314492849 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G032082P02LogY ^ 2) * q11EdgeS005G032082P02LogH1)) = q11EdgeS005G032082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G032082P02LogY ^ 2) 0 5 q11EdgeS005G032082P02LogH1 q11EdgeS005G032082P02LogH0 q11EdgeS005G032082P02LogH1_exact hBridge32
theorem q11EdgeS005G032082P02LogP0_exact : (q11EdgeS005G032082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G032082P02LogP0 := by
  have hBridge1 : q11EdgeS005G032082P02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G032082P02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G032082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G032082P02LogP1_exact : (q11EdgeS005G032082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G032082P02LogP1 := by
  have hBridge1 : q11EdgeS005G032082P02LogP1 = N3.frac (637245109892964490225) (4725317494117920137616369) := by simp only [q11EdgeS005G032082P02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082P02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G032082P02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082P02LogY = N3.frac (-25243714265) (2173779541287) := by simp only [q11EdgeS005G032082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2173779541287 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2173779541287 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4725317494117920137616369 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-25243714265 : Int) * (-25243714265 : Int) * (4725317494117920137616369 : Int) = (637245109892964490225 : Int) * 2173779541287 * 2173779541287 := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082P02LogY * q11EdgeS005G032082P02LogY) = N3.frac (637245109892964490225) (4725317494117920137616369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P02LogY ^ 2) = (q11EdgeS005G032082P02LogY * q11EdgeS005G032082P02LogY) := pow_two q11EdgeS005G032082P02LogY
  have hBridge10 : (q11EdgeS005G032082P02LogY ^ 2) = N3.frac (637245109892964490225) (4725317494117920137616369) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4725317494117920137616369 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4725317494117920137616369 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (637245109892964490225 : Int) * (4725317494117920137616369 : Int) = (637245109892964490225 : Int) * 1 * 4725317494117920137616369 := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082P02LogP0 * (q11EdgeS005G032082P02LogY ^ 2)) = N3.frac (637245109892964490225) (4725317494117920137616369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4725317494117920137616369 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4725317494117920137616369 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (637245109892964490225 : Int) * 4725317494117920137616369 = (637245109892964490225 : Int) * 4725317494117920137616369 := by decide +kernel
  have hBridge19 : (q11EdgeS005G032082P02LogP0 * (q11EdgeS005G032082P02LogY ^ 2)) = q11EdgeS005G032082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P02LogY ^ 2) 0 q11EdgeS005G032082P02LogP0 q11EdgeS005G032082P02LogP1 q11EdgeS005G032082P02LogP0_exact hBridge19
theorem q11EdgeS005G032082P02LogP2_exact : (q11EdgeS005G032082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G032082P02LogP2 := by
  have hBridge1 : q11EdgeS005G032082P02LogP2 = N3.frac (406081330082496389610504699852794120550625) (22328625420216860214360936951774035403225016744161) := by simp only [q11EdgeS005G032082P02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082P02LogP1 = N3.frac (637245109892964490225) (4725317494117920137616369) := by simp only [q11EdgeS005G032082P02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082P02LogY = N3.frac (-25243714265) (2173779541287) := by simp only [q11EdgeS005G032082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2173779541287 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2173779541287 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4725317494117920137616369 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-25243714265 : Int) * (-25243714265 : Int) * (4725317494117920137616369 : Int) = (637245109892964490225 : Int) * 2173779541287 * 2173779541287 := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082P02LogY * q11EdgeS005G032082P02LogY) = N3.frac (637245109892964490225) (4725317494117920137616369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P02LogY ^ 2) = (q11EdgeS005G032082P02LogY * q11EdgeS005G032082P02LogY) := pow_two q11EdgeS005G032082P02LogY
  have hBridge10 : (q11EdgeS005G032082P02LogY ^ 2) = N3.frac (637245109892964490225) (4725317494117920137616369) := hBridge9.trans hBridge8
  have hInt11 : (4725317494117920137616369 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4725317494117920137616369 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (22328625420216860214360936951774035403225016744161 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (637245109892964490225 : Int) * (637245109892964490225 : Int) * (22328625420216860214360936951774035403225016744161 : Int) = (406081330082496389610504699852794120550625 : Int) * 4725317494117920137616369 * 4725317494117920137616369 := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082P02LogP1 * (q11EdgeS005G032082P02LogY ^ 2)) = N3.frac (406081330082496389610504699852794120550625) (22328625420216860214360936951774035403225016744161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22328625420216860214360936951774035403225016744161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (22328625420216860214360936951774035403225016744161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (406081330082496389610504699852794120550625 : Int) * 22328625420216860214360936951774035403225016744161 = (406081330082496389610504699852794120550625 : Int) * 22328625420216860214360936951774035403225016744161 := by decide +kernel
  have hBridge19 : (q11EdgeS005G032082P02LogP1 * (q11EdgeS005G032082P02LogY ^ 2)) = q11EdgeS005G032082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P02LogY ^ 2) 1 q11EdgeS005G032082P02LogP1 q11EdgeS005G032082P02LogP2 q11EdgeS005G032082P02LogP1_exact hBridge19
theorem q11EdgeS005G032082P02LogP3_exact : (q11EdgeS005G032082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G032082P02LogP3 := by
  have hBridge1 : q11EdgeS005G032082P02LogP3 = N3.frac (258773341813901598696458880746653388913859102542491049430140625) (105509844317756825427008652656269820792101508635446050296283159415638771409) := by simp only [q11EdgeS005G032082P02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082P02LogP2 = N3.frac (406081330082496389610504699852794120550625) (22328625420216860214360936951774035403225016744161) := by simp only [q11EdgeS005G032082P02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082P02LogY = N3.frac (-25243714265) (2173779541287) := by simp only [q11EdgeS005G032082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2173779541287 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2173779541287 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4725317494117920137616369 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-25243714265 : Int) * (-25243714265 : Int) * (4725317494117920137616369 : Int) = (637245109892964490225 : Int) * 2173779541287 * 2173779541287 := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082P02LogY * q11EdgeS005G032082P02LogY) = N3.frac (637245109892964490225) (4725317494117920137616369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P02LogY ^ 2) = (q11EdgeS005G032082P02LogY * q11EdgeS005G032082P02LogY) := pow_two q11EdgeS005G032082P02LogY
  have hBridge10 : (q11EdgeS005G032082P02LogY ^ 2) = N3.frac (637245109892964490225) (4725317494117920137616369) := hBridge9.trans hBridge8
  have hInt11 : (22328625420216860214360936951774035403225016744161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4725317494117920137616369 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (105509844317756825427008652656269820792101508635446050296283159415638771409 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (406081330082496389610504699852794120550625 : Int) * (637245109892964490225 : Int) * (105509844317756825427008652656269820792101508635446050296283159415638771409 : Int) = (258773341813901598696458880746653388913859102542491049430140625 : Int) * 22328625420216860214360936951774035403225016744161 * 4725317494117920137616369 := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082P02LogP2 * (q11EdgeS005G032082P02LogY ^ 2)) = N3.frac (258773341813901598696458880746653388913859102542491049430140625) (105509844317756825427008652656269820792101508635446050296283159415638771409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (105509844317756825427008652656269820792101508635446050296283159415638771409 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (105509844317756825427008652656269820792101508635446050296283159415638771409 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (258773341813901598696458880746653388913859102542491049430140625 : Int) * 105509844317756825427008652656269820792101508635446050296283159415638771409 = (258773341813901598696458880746653388913859102542491049430140625 : Int) * 105509844317756825427008652656269820792101508635446050296283159415638771409 := by decide +kernel
  have hBridge19 : (q11EdgeS005G032082P02LogP2 * (q11EdgeS005G032082P02LogY ^ 2)) = q11EdgeS005G032082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P02LogY ^ 2) 2 q11EdgeS005G032082P02LogP2 q11EdgeS005G032082P02LogP3 q11EdgeS005G032082P02LogP2_exact hBridge19
theorem q11EdgeS005G032082P02LogP4_exact : (q11EdgeS005G032082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G032082P02LogP4 := by
  have hBridge1 : q11EdgeS005G032082P02LogP4 = N3.frac (164902046641569387233269515273715069162240946216564745864965871819463924953187890625) (498567513156354557389979560105370753526194843184727721546235992447476551047769447598918816927593921) := by simp only [q11EdgeS005G032082P02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082P02LogP3 = N3.frac (258773341813901598696458880746653388913859102542491049430140625) (105509844317756825427008652656269820792101508635446050296283159415638771409) := by simp only [q11EdgeS005G032082P02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082P02LogY = N3.frac (-25243714265) (2173779541287) := by simp only [q11EdgeS005G032082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2173779541287 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2173779541287 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4725317494117920137616369 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-25243714265 : Int) * (-25243714265 : Int) * (4725317494117920137616369 : Int) = (637245109892964490225 : Int) * 2173779541287 * 2173779541287 := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082P02LogY * q11EdgeS005G032082P02LogY) = N3.frac (637245109892964490225) (4725317494117920137616369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P02LogY ^ 2) = (q11EdgeS005G032082P02LogY * q11EdgeS005G032082P02LogY) := pow_two q11EdgeS005G032082P02LogY
  have hBridge10 : (q11EdgeS005G032082P02LogY ^ 2) = N3.frac (637245109892964490225) (4725317494117920137616369) := hBridge9.trans hBridge8
  have hInt11 : (105509844317756825427008652656269820792101508635446050296283159415638771409 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4725317494117920137616369 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (498567513156354557389979560105370753526194843184727721546235992447476551047769447598918816927593921 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (258773341813901598696458880746653388913859102542491049430140625 : Int) * (637245109892964490225 : Int) * (498567513156354557389979560105370753526194843184727721546235992447476551047769447598918816927593921 : Int) = (164902046641569387233269515273715069162240946216564745864965871819463924953187890625 : Int) * 105509844317756825427008652656269820792101508635446050296283159415638771409 * 4725317494117920137616369 := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082P02LogP3 * (q11EdgeS005G032082P02LogY ^ 2)) = N3.frac (164902046641569387233269515273715069162240946216564745864965871819463924953187890625) (498567513156354557389979560105370753526194843184727721546235992447476551047769447598918816927593921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (498567513156354557389979560105370753526194843184727721546235992447476551047769447598918816927593921 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (498567513156354557389979560105370753526194843184727721546235992447476551047769447598918816927593921 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (164902046641569387233269515273715069162240946216564745864965871819463924953187890625 : Int) * 498567513156354557389979560105370753526194843184727721546235992447476551047769447598918816927593921 = (164902046641569387233269515273715069162240946216564745864965871819463924953187890625 : Int) * 498567513156354557389979560105370753526194843184727721546235992447476551047769447598918816927593921 := by decide +kernel
  have hBridge19 : (q11EdgeS005G032082P02LogP3 * (q11EdgeS005G032082P02LogY ^ 2)) = q11EdgeS005G032082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P02LogY ^ 2) 3 q11EdgeS005G032082P02LogP3 q11EdgeS005G032082P02LogP4 q11EdgeS005G032082P02LogP3_exact hBridge19
theorem q11EdgeS005G032082P02LogP5_exact : (q11EdgeS005G032082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G032082P02LogP5 := by
  have hBridge1 : q11EdgeS005G032082P02LogP5 = N3.frac (105083022833681640114876221851697859949660598532399043441173857010890243594652334237409284865596181640625) (2355889791916588497063945587013002759332020044927569971226413463495870263886278333050586522211784320820431760515531314492849) := by simp only [q11EdgeS005G032082P02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082P02LogP4 = N3.frac (164902046641569387233269515273715069162240946216564745864965871819463924953187890625) (498567513156354557389979560105370753526194843184727721546235992447476551047769447598918816927593921) := by simp only [q11EdgeS005G032082P02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082P02LogY = N3.frac (-25243714265) (2173779541287) := by simp only [q11EdgeS005G032082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2173779541287 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2173779541287 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4725317494117920137616369 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-25243714265 : Int) * (-25243714265 : Int) * (4725317494117920137616369 : Int) = (637245109892964490225 : Int) * 2173779541287 * 2173779541287 := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082P02LogY * q11EdgeS005G032082P02LogY) = N3.frac (637245109892964490225) (4725317494117920137616369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P02LogY ^ 2) = (q11EdgeS005G032082P02LogY * q11EdgeS005G032082P02LogY) := pow_two q11EdgeS005G032082P02LogY
  have hBridge10 : (q11EdgeS005G032082P02LogY ^ 2) = N3.frac (637245109892964490225) (4725317494117920137616369) := hBridge9.trans hBridge8
  have hInt11 : (498567513156354557389979560105370753526194843184727721546235992447476551047769447598918816927593921 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4725317494117920137616369 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2355889791916588497063945587013002759332020044927569971226413463495870263886278333050586522211784320820431760515531314492849 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (164902046641569387233269515273715069162240946216564745864965871819463924953187890625 : Int) * (637245109892964490225 : Int) * (2355889791916588497063945587013002759332020044927569971226413463495870263886278333050586522211784320820431760515531314492849 : Int) = (105083022833681640114876221851697859949660598532399043441173857010890243594652334237409284865596181640625 : Int) * 498567513156354557389979560105370753526194843184727721546235992447476551047769447598918816927593921 * 4725317494117920137616369 := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082P02LogP4 * (q11EdgeS005G032082P02LogY ^ 2)) = N3.frac (105083022833681640114876221851697859949660598532399043441173857010890243594652334237409284865596181640625) (2355889791916588497063945587013002759332020044927569971226413463495870263886278333050586522211784320820431760515531314492849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2355889791916588497063945587013002759332020044927569971226413463495870263886278333050586522211784320820431760515531314492849 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2355889791916588497063945587013002759332020044927569971226413463495870263886278333050586522211784320820431760515531314492849 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (105083022833681640114876221851697859949660598532399043441173857010890243594652334237409284865596181640625 : Int) * 2355889791916588497063945587013002759332020044927569971226413463495870263886278333050586522211784320820431760515531314492849 = (105083022833681640114876221851697859949660598532399043441173857010890243594652334237409284865596181640625 : Int) * 2355889791916588497063945587013002759332020044927569971226413463495870263886278333050586522211784320820431760515531314492849 := by decide +kernel
  have hBridge19 : (q11EdgeS005G032082P02LogP4 * (q11EdgeS005G032082P02LogY ^ 2)) = q11EdgeS005G032082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P02LogY ^ 2) 4 q11EdgeS005G032082P02LogP4 q11EdgeS005G032082P02LogP5 q11EdgeS005G032082P02LogP4_exact hBridge19
theorem q11EdgeS005G032082P02LogP6_exact : (q11EdgeS005G032082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G032082P02LogP6 := by
  have hBridge1 : q11EdgeS005G032082P02LogP6 = N3.frac (66963642433534353542283631240515740483463587685455988999418664571580610467837427193147104790203385304252778932552207275390625) (11132327247957282262447232762276881440869791856338339677896571243090232263925158194250277032502742304621318744832011134716786464630390360382955845281) := by simp only [q11EdgeS005G032082P02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082P02LogP5 = N3.frac (105083022833681640114876221851697859949660598532399043441173857010890243594652334237409284865596181640625) (2355889791916588497063945587013002759332020044927569971226413463495870263886278333050586522211784320820431760515531314492849) := by simp only [q11EdgeS005G032082P02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082P02LogY = N3.frac (-25243714265) (2173779541287) := by simp only [q11EdgeS005G032082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2173779541287 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2173779541287 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4725317494117920137616369 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-25243714265 : Int) * (-25243714265 : Int) * (4725317494117920137616369 : Int) = (637245109892964490225 : Int) * 2173779541287 * 2173779541287 := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082P02LogY * q11EdgeS005G032082P02LogY) = N3.frac (637245109892964490225) (4725317494117920137616369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P02LogY ^ 2) = (q11EdgeS005G032082P02LogY * q11EdgeS005G032082P02LogY) := pow_two q11EdgeS005G032082P02LogY
  have hBridge10 : (q11EdgeS005G032082P02LogY ^ 2) = N3.frac (637245109892964490225) (4725317494117920137616369) := hBridge9.trans hBridge8
  have hInt11 : (2355889791916588497063945587013002759332020044927569971226413463495870263886278333050586522211784320820431760515531314492849 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4725317494117920137616369 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (11132327247957282262447232762276881440869791856338339677896571243090232263925158194250277032502742304621318744832011134716786464630390360382955845281 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (105083022833681640114876221851697859949660598532399043441173857010890243594652334237409284865596181640625 : Int) * (637245109892964490225 : Int) * (11132327247957282262447232762276881440869791856338339677896571243090232263925158194250277032502742304621318744832011134716786464630390360382955845281 : Int) = (66963642433534353542283631240515740483463587685455988999418664571580610467837427193147104790203385304252778932552207275390625 : Int) * 2355889791916588497063945587013002759332020044927569971226413463495870263886278333050586522211784320820431760515531314492849 * 4725317494117920137616369 := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082P02LogP5 * (q11EdgeS005G032082P02LogY ^ 2)) = N3.frac (66963642433534353542283631240515740483463587685455988999418664571580610467837427193147104790203385304252778932552207275390625) (11132327247957282262447232762276881440869791856338339677896571243090232263925158194250277032502742304621318744832011134716786464630390360382955845281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11132327247957282262447232762276881440869791856338339677896571243090232263925158194250277032502742304621318744832011134716786464630390360382955845281 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (11132327247957282262447232762276881440869791856338339677896571243090232263925158194250277032502742304621318744832011134716786464630390360382955845281 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (66963642433534353542283631240515740483463587685455988999418664571580610467837427193147104790203385304252778932552207275390625 : Int) * 11132327247957282262447232762276881440869791856338339677896571243090232263925158194250277032502742304621318744832011134716786464630390360382955845281 = (66963642433534353542283631240515740483463587685455988999418664571580610467837427193147104790203385304252778932552207275390625 : Int) * 11132327247957282262447232762276881440869791856338339677896571243090232263925158194250277032502742304621318744832011134716786464630390360382955845281 := by decide +kernel
  have hBridge19 : (q11EdgeS005G032082P02LogP5 * (q11EdgeS005G032082P02LogY ^ 2)) = q11EdgeS005G032082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P02LogY ^ 2) 5 q11EdgeS005G032082P02LogP5 q11EdgeS005G032082P02LogP6 q11EdgeS005G032082P02LogP5_exact hBridge19
def q11EdgeS005G032082P02LogPositive : QI := ⟨((-196915349461 : Rat) / 274877906944), ((-393830698921 : Rat) / 549755813888)⟩
theorem q11EdgeS005G032082P02LogPositive_exact : logPos q11EdgeS005G032082P02LogArgument q11EdgeS005G032082P02LogK = q11EdgeS005G032082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G032082P02LogArgument q11EdgeS005G032082P02LogK q11EdgeS005G032082P02LogDown q11EdgeS005G032082P02LogUp q11EdgeS005G032082P02LogY q11EdgeS005G032082P02LogH0 q11EdgeS005G032082P02LogP6 q11EdgeS005G032082P02LogPositive
    q11EdgeS005G032082P02LogDown_exact q11EdgeS005G032082P02LogUp_exact q11EdgeS005G032082P02LogY_exact q11EdgeS005G032082P02LogH0_exact q11EdgeS005G032082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082P02LogDown = N3.frac (1074267913511) (1099511627776) := by simp only [q11EdgeS005G032082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G032082P02LogUp = N3.frac (134283489189) (137438953472) := by simp only [q11EdgeS005G032082P02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G032082P02LogY = N3.frac (-25243714265) (2173779541287) := by simp only [q11EdgeS005G032082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G032082P02LogH0 = N3.frac (2355995703723099730995094699922313106472967481879328641802929337472609500191771505994042980328406302465000828967688219054924) (2355889791916588497063945587013002759332020044927569971226413463495870263886278333050586522211784320820431760515531314492849) := by simp only [q11EdgeS005G032082P02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G032082P02LogP6 = N3.frac (66963642433534353542283631240515740483463587685455988999418664571580610467837427193147104790203385304252778932552207275390625) (11132327247957282262447232762276881440869791856338339677896571243090232263925158194250277032502742304621318744832011134716786464630390360382955845281) := by simp only [q11EdgeS005G032082P02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1074267913511 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G032082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2173779541287 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-25243714265 : Int) * 1 < (0 : Int) * 2173779541287 := by decide +kernel
  have hBridge16 : q11EdgeS005G032082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G032082P02LogY) = N3.frac (25243714265) (2173779541287) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-25243714265) (2173779541287))
  have hInt18 : (2173779541287 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2355889791916588497063945587013002759332020044927569971226413463495870263886278333050586522211784320820431760515531314492849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (5121185031195167623713604384443453082685223791793742183192148847496253781649577756752310981619837157578816995870737499457349434261756663 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-25243714265 : Int) * (2355995703723099730995094699922313106472967481879328641802929337472609500191771505994042980328406302465000828967688219054924 : Int) * (5121185031195167623713604384443453082685223791793742183192148847496253781649577756752310981619837157578816995870737499457349434261756663 : Int) = (-59474082354353526289338534721454789757668113059198337443703682635144311486765542601482355787539304562251646089448456319429229797290860 : Int) * 2173779541287 * 2355889791916588497063945587013002759332020044927569971226413463495870263886278333050586522211784320820431760515531314492849 := by decide +kernel
  have hBridge22 : (q11EdgeS005G032082P02LogY * q11EdgeS005G032082P02LogH0) = N3.frac (-59474082354353526289338534721454789757668113059198337443703682635144311486765542601482355787539304562251646089448456319429229797290860) (5121185031195167623713604384443453082685223791793742183192148847496253781649577756752310981619837157578816995870737499457349434261756663) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (5121185031195167623713604384443453082685223791793742183192148847496253781649577756752310981619837157578816995870737499457349434261756663 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5121185031195167623713604384443453082685223791793742183192148847496253781649577756752310981619837157578816995870737499457349434261756663 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-59474082354353526289338534721454789757668113059198337443703682635144311486765542601482355787539304562251646089448456319429229797290860 : Int) * (5121185031195167623713604384443453082685223791793742183192148847496253781649577756752310981619837157578816995870737499457349434261756663 : Int) = (-118948164708707052578677069442909579515336226118396674887407365270288622973531085202964711575078609124503292178896912638858459594581720 : Int) * 1 * 5121185031195167623713604384443453082685223791793742183192148847496253781649577756752310981619837157578816995870737499457349434261756663 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G032082P02LogY * q11EdgeS005G032082P02LogH0)) = N3.frac (-118948164708707052578677069442909579515336226118396674887407365270288622973531085202964711575078609124503292178896912638858459594581720) (5121185031195167623713604384443453082685223791793742183192148847496253781649577756752310981619837157578816995870737499457349434261756663) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2173779541287 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (11132327247957282262447232762276881440869791856338339677896571243090232263925158194250277032502742304621318744832011134716786464630390360382955845281 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (24199225218521352144233727180024757256218819755766324228489199969834800459025517897596276448586482756509299481381943766298332441742980407593008375008107523616647 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (25243714265 : Int) * (66963642433534353542283631240515740483463587685455988999418664571580610467837427193147104790203385304252778932552207275390625 : Int) * (24199225218521352144233727180024757256218819755766324228489199969834800459025517897596276448586482756509299481381943766298332441742980407593008375008107523616647 : Int) = (1690411055735770474882898582622206843999447765063423682534308019552859570064355984536546479435907029856257240705559627655015103759765625 : Int) * 2173779541287 * 11132327247957282262447232762276881440869791856338339677896571243090232263925158194250277032502742304621318744832011134716786464630390360382955845281 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G032082P02LogY) * q11EdgeS005G032082P02LogP6) = N3.frac (1690411055735770474882898582622206843999447765063423682534308019552859570064355984536546479435907029856257240705559627655015103759765625) (24199225218521352144233727180024757256218819755766324228489199969834800459025517897596276448586482756509299481381943766298332441742980407593008375008107523616647) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2173779541287 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2173779541287 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4725317494117920137616369 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-25243714265 : Int) * (-25243714265 : Int) * (4725317494117920137616369 : Int) = (637245109892964490225 : Int) * 2173779541287 * 2173779541287 := by decide +kernel
  have hBridge37 : (q11EdgeS005G032082P02LogY * q11EdgeS005G032082P02LogY) = N3.frac (637245109892964490225) (4725317494117920137616369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G032082P02LogY ^ 2) = (q11EdgeS005G032082P02LogY * q11EdgeS005G032082P02LogY) := pow_two q11EdgeS005G032082P02LogY
  have hBridge39 : (q11EdgeS005G032082P02LogY ^ 2) = N3.frac (637245109892964490225) (4725317494117920137616369) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4725317494117920137616369 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4725317494117920137616369 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4725317494117920137616369 - (637245109892964490225 : Int) * 1) * (4725317494117920137616369 : Int) = (4724680249008027173126144 : Int) * 1 * 4725317494117920137616369 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G032082P02LogY ^ 2)) = N3.frac (4724680249008027173126144) (4725317494117920137616369) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (24199225218521352144233727180024757256218819755766324228489199969834800459025517897596276448586482756509299481381943766298332441742980407593008375008107523616647 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4725317494117920137616369 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (24195961768403365974860351439634416866694255751316114516308774650447574228648512136693142903027853699955963090737154184316604076620695462882068222053318731497472 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4724680249008027173126144 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1690411055735770474882898582622206843999447765063423682534308019552859570064355984536546479435907029856257240705559627655015103759765625 : Int) * 4725317494117920137616369 * (24195961768403365974860351439634416866694255751316114516308774650447574228648512136693142903027853699955963090737154184316604076620695462882068222053318731497472 : Int) = (1690411055735770474882898582622206843999447765063423682534308019552859570064355984536546479435907029856257240705559627655015103759765625 : Int) * 24199225218521352144233727180024757256218819755766324228489199969834800459025517897596276448586482756509299481381943766298332441742980407593008375008107523616647 * (4724680249008027173126144 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G032082P02LogY) * q11EdgeS005G032082P02LogP6) / ((1 : Rat) - (q11EdgeS005G032082P02LogY ^ 2))) = N3.frac (1690411055735770474882898582622206843999447765063423682534308019552859570064355984536546479435907029856257240705559627655015103759765625) (24195961768403365974860351439634416866694255751316114516308774650447574228648512136693142903027853699955963090737154184316604076620695462882068222053318731497472) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (24195961768403365974860351439634416866694255751316114516308774650447574228648512136693142903027853699955963090737154184316604076620695462882068222053318731497472 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (12097980884201682987430175719817208433347127875658057258154387325223787114324256068346571451513926849977981545368577092158302038310347731441034111026659365748736 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (1690411055735770474882898582622206843999447765063423682534308019552859570064355984536546479435907029856257240705559627655015103759765625 : Int) * (12097980884201682987430175719817208433347127875658057258154387325223787114324256068346571451513926849977981545368577092158302038310347731441034111026659365748736 : Int) = (1690411055735770474882898582622206843999447765063423682534308019552859570064355984536546479435907029856257240705559627655015103759765625 : Int) * 1 * 24195961768403365974860351439634416866694255751316114516308774650447574228648512136693142903027853699955963090737154184316604076620695462882068222053318731497472 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G032082P02LogY) * q11EdgeS005G032082P02LogP6) / ((1 : Rat) - (q11EdgeS005G032082P02LogY ^ 2)))) = N3.frac (1690411055735770474882898582622206843999447765063423682534308019552859570064355984536546479435907029856257240705559627655015103759765625) (12097980884201682987430175719817208433347127875658057258154387325223787114324256068346571451513926849977981545368577092158302038310347731441034111026659365748736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-1 : Int)
  have hBridge61 : (q11EdgeS005G032082P02LogK : Rat) = (-1 : Rat) := by simp only [q11EdgeS005G032082P02LogK, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
  have hBridge62 : (q11EdgeS005G032082P02LogK : Rat) = N3.frac (-1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (-1 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge66 : (q11EdgeS005G032082P02LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((134283489189 : Int) * 1099511627776 - (1074267913511 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G032082P02LogUp - q11EdgeS005G032082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1074267913511 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1074267913511 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (1074267913511 : Int) = (1 : Int) * 1099511627776 * (1074267913511 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G032082P02LogUp - q11EdgeS005G032082P02LogDown) / q11EdgeS005G032082P02LogDown) = N3.frac (1) (1074267913511) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (5121185031195167623713604384443453082685223791793742183192148847496253781649577756752310981619837157578816995870737499457349434261756663 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (12097980884201682987430175719817208433347127875658057258154387325223787114324256068346571451513926849977981545368577092158302038310347731441034111026659365748736 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (12097980884201682987430175719817208433347127875658057258154387325223787114324256068346571451513926849977981545368577092158302038310347731441034111026659365748736 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-118948164708707052578677069442909579515336226118396674887407365270288622973531085202964711575078609124503292178896912638858459594581720 : Int) * 12097980884201682987430175719817208433347127875658057258154387325223787114324256068346571451513926849977981545368577092158302038310347731441034111026659365748736 - (1690411055735770474882898582622206843999447765063423682534308019552859570064355984536546479435907029856257240705559627655015103759765625 : Int) * 5121185031195167623713604384443453082685223791793742183192148847496253781649577756752310981619837157578816995870737499457349434261756663) * (12097980884201682987430175719817208433347127875658057258154387325223787114324256068346571451513926849977981545368577092158302038310347731441034111026659365748736 : Int) = (-280996022227490933578318666387306037178994857499442597920048968952308167469655474941609115620035378464725999323518886050371821111549493272649484443191998009465 : Int) * 5121185031195167623713604384443453082685223791793742183192148847496253781649577756752310981619837157578816995870737499457349434261756663 * 12097980884201682987430175719817208433347127875658057258154387325223787114324256068346571451513926849977981545368577092158302038310347731441034111026659365748736 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G032082P02LogY * q11EdgeS005G032082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G032082P02LogY) * q11EdgeS005G032082P02LogP6) / ((1 : Rat) - (q11EdgeS005G032082P02LogY ^ 2))))) = N3.frac (-280996022227490933578318666387306037178994857499442597920048968952308167469655474941609115620035378464725999323518886050371821111549493272649484443191998009465) (12097980884201682987430175719817208433347127875658057258154387325223787114324256068346571451513926849977981545368577092158302038310347731441034111026659365748736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (-1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G032082P02LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (12097980884201682987430175719817208433347127875658057258154387325223787114324256068346571451513926849977981545368577092158302038310347731441034111026659365748736 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (5768766824818459981646621570499996391938747346715000752522653257953542287027481111691747403866733002652159474071777864531661051898168435783879333031968768000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-280996022227490933578318666387306037178994857499442597920048968952308167469655474941609115620035378464725999323518886050371821111549493272649484443191998009465 : Int) * 500000000000000000000 + (-346573590279972654709 : Int) * 12097980884201682987430175719817208433347127875658057258154387325223787114324256068346571451513926849977981545368577092158302038310347731441034111026659365748736) * (5768766824818459981646621570499996391938747346715000752522653257953542287027481111691747403866733002652159474071777864531661051898168435783879333031968768000000000000000000000 : Int) = (-4132593804636002396157684813402180922665086820708643044674519753380269140777827284878720895804598623433426916186775732517719601286690771302980120266939189204933782179614835149 : Int) * 12097980884201682987430175719817208433347127875658057258154387325223787114324256068346571451513926849977981545368577092158302038310347731441034111026659365748736 * 500000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G032082P02LogY * q11EdgeS005G032082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G032082P02LogY) * q11EdgeS005G032082P02LogP6) / ((1 : Rat) - (q11EdgeS005G032082P02LogY ^ 2))))) + ((q11EdgeS005G032082P02LogK : Rat) * L2.hi)) = N3.frac (-4132593804636002396157684813402180922665086820708643044674519753380269140777827284878720895804598623433426916186775732517719601286690771302980120266939189204933782179614835149) (5768766824818459981646621570499996391938747346715000752522653257953542287027481111691747403866733002652159474071777864531661051898168435783879333031968768000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (5121185031195167623713604384443453082685223791793742183192148847496253781649577756752310981619837157578816995870737499457349434261756663 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (12097980884201682987430175719817208433347127875658057258154387325223787114324256068346571451513926849977981545368577092158302038310347731441034111026659365748736 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (4032660294733894329143391906605736144449042625219352419384795775074595704774752022782190483837975616659327181789525697386100679436782577147011370342219788582912 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-118948164708707052578677069442909579515336226118396674887407365270288622973531085202964711575078609124503292178896912638858459594581720 : Int) * 12097980884201682987430175719817208433347127875658057258154387325223787114324256068346571451513926849977981545368577092158302038310347731441034111026659365748736 + (1690411055735770474882898582622206843999447765063423682534308019552859570064355984536546479435907029856257240705559627655015103759765625 : Int) * 5121185031195167623713604384443453082685223791793742183192148847496253781649577756752310981619837157578816995870737499457349434261756663) * (4032660294733894329143391906605736144449042625219352419384795775074595704774752022782190483837975616659327181789525697386100679436782577147011370342219788582912 : Int) = (-93665340742496977859438428521731521879348363900759117835453656685592680207430135441856669966965083250918975410186671412104036199022694051131391470994826159405 : Int) * 5121185031195167623713604384443453082685223791793742183192148847496253781649577756752310981619837157578816995870737499457349434261756663 * 12097980884201682987430175719817208433347127875658057258154387325223787114324256068346571451513926849977981545368577092158302038310347731441034111026659365748736 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G032082P02LogY * q11EdgeS005G032082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G032082P02LogY) * q11EdgeS005G032082P02LogP6) / ((1 : Rat) - (q11EdgeS005G032082P02LogY ^ 2))))) = N3.frac (-93665340742496977859438428521731521879348363900759117835453656685592680207430135441856669966965083250918975410186671412104036199022694051131391470994826159405) (4032660294733894329143391906605736144449042625219352419384795775074595704774752022782190483837975616659327181789525697386100679436782577147011370342219788582912) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (4032660294733894329143391906605736144449042625219352419384795775074595704774752022782190483837975616659327181789525697386100679436782577147011370342219788582912 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1074267913511 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (4032660294733894329143391906605736144449042625219352419384795775074595704774752022782190483837975616659327181789525697386100679436782577147011370342219788582912 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-93665340742496977859438428521731521879348363900759117835453656685592680207430135441856669966965083250918975410186671412104036199022694051131391470994826159405 : Int) * 1074267913511 + (1 : Int) * 4032660294733894329143391906605736144449042625219352419384795775074595704774752022782190483837975616659327181789525697386100679436782577147011370342219788582912) * (4032660294733894329143391906605736144449042625219352419384795775074595704774752022782190483837975616659327181789525697386100679436782577147011370342219788582912 : Int) = (-93665340738743109532910772459935175869498022840246107480561669766464629829367543190174321355131872569151917029958982018673203626680057922363673622061263578413 : Int) * 4032660294733894329143391906605736144449042625219352419384795775074595704774752022782190483837975616659327181789525697386100679436782577147011370342219788582912 * 1074267913511 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G032082P02LogY * q11EdgeS005G032082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G032082P02LogY) * q11EdgeS005G032082P02LogP6) / ((1 : Rat) - (q11EdgeS005G032082P02LogY ^ 2))))) + ((q11EdgeS005G032082P02LogUp - q11EdgeS005G032082P02LogDown) / q11EdgeS005G032082P02LogDown)) = N3.frac (-93665340738743109532910772459935175869498022840246107480561669766464629829367543190174321355131872569151917029958982018673203626680057922363673622061263578413) (4032660294733894329143391906605736144449042625219352419384795775074595704774752022782190483837975616659327181789525697386100679436782577147011370342219788582912) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (-1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G032082P02LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (4032660294733894329143391906605736144449042625219352419384795775074595704774752022782190483837975616659327181789525697386100679436782577147011370342219788582912 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (1922922274939486660548873856833332130646249115571666917507551085984514095675827037230582467955577667550719824690592621510553683966056145261293111010656256000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-93665340738743109532910772459935175869498022840246107480561669766464629829367543190174321355131872569151917029958982018673203626680057922363673622061263578413 : Int) * 1000000000000000000000 + (-693147180559945309417 : Int) * 4032660294733894329143391906605736144449042625219352419384795775074595704774752022782190483837975616659327181789525697386100679436782577147011370342219788582912) * (1922922274939486660548873856833332130646249115571666917507551085984514095675827037230582467955577667550719824690592621510553683966056145261293111010656256000000000000000000000 : Int) = (-1377531268210210814812214643463183773958047420426090668759909846355496383330153594564067418640365854184634098124468045895365159591151591590542888571855783385251086084765903377 : Int) * 4032660294733894329143391906605736144449042625219352419384795775074595704774752022782190483837975616659327181789525697386100679436782577147011370342219788582912 * 1000000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G032082P02LogY * q11EdgeS005G032082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G032082P02LogY) * q11EdgeS005G032082P02LogP6) / ((1 : Rat) - (q11EdgeS005G032082P02LogY ^ 2))))) + ((q11EdgeS005G032082P02LogUp - q11EdgeS005G032082P02LogDown) / q11EdgeS005G032082P02LogDown)) + ((q11EdgeS005G032082P02LogK : Rat) * L2.lo)) = N3.frac (-1377531268210210814812214643463183773958047420426090668759909846355496383330153594564067418640365854184634098124468045895365159591151591590542888571855783385251086084765903377) (1922922274939486660548873856833332130646249115571666917507551085984514095675827037230582467955577667550719824690592621510553683966056145261293111010656256000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (5768766824818459981646621570499996391938747346715000752522653257953542287027481111691747403866733002652159474071777864531661051898168435783879333031968768000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (-787661397844 : Int) * 5768766824818459981646621570499996391938747346715000752522653257953542287027481111691747403866733002652159474071777864531661051898168435783879333031968768000000000000000000000 ≤ (-4132593804636002396157684813402180922665086820708643044674519753380269140777827284878720895804598623433426916186775732517719601286690771302980120266939189204933782179614835149 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (-4132593804636002396157684813402180922665086820708643044674519753380269140777827284878720895804598623433426916186775732517719601286690771302980120266939189204933782179614835149 : Int) * 1099511627776 < ((-787661397844 : Int)+1) * 5768766824818459981646621570499996391938747346715000752522653257953542287027481111691747403866733002652159474071777864531661051898168435783879333031968768000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G032082P02LogY * q11EdgeS005G032082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G032082P02LogY) * q11EdgeS005G032082P02LogP6) / ((1 : Rat) - (q11EdgeS005G032082P02LogY ^ 2))))) + ((q11EdgeS005G032082P02LogK : Rat) * L2.hi))) = N3.frac (-787661397844) 1099511627776 := root129_rdn_cert (-787661397844 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1922922274939486660548873856833332130646249115571666917507551085984514095675827037230582467955577667550719824690592621510553683966056145261293111010656256000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((-787661397842 : Int)-1) * 1922922274939486660548873856833332130646249115571666917507551085984514095675827037230582467955577667550719824690592621510553683966056145261293111010656256000000000000000000000 < (-1377531268210210814812214643463183773958047420426090668759909846355496383330153594564067418640365854184634098124468045895365159591151591590542888571855783385251086084765903377 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (-1377531268210210814812214643463183773958047420426090668759909846355496383330153594564067418640365854184634098124468045895365159591151591590542888571855783385251086084765903377 : Int) * 1099511627776 ≤ (-787661397842 : Int) * 1922922274939486660548873856833332130646249115571666917507551085984514095675827037230582467955577667550719824690592621510553683966056145261293111010656256000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G032082P02LogY * q11EdgeS005G032082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G032082P02LogY) * q11EdgeS005G032082P02LogP6) / ((1 : Rat) - (q11EdgeS005G032082P02LogY ^ 2))))) + ((q11EdgeS005G032082P02LogUp - q11EdgeS005G032082P02LogDown) / q11EdgeS005G032082P02LogDown)) + ((q11EdgeS005G032082P02LogK : Rat) * L2.lo))) = N3.frac (-787661397842) 1099511627776 := root129_rup_cert (-787661397842 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G032082P02LogPositive.lo = N3.frac (-196915349461) (274877906944) := by simp only [q11EdgeS005G032082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G032082P02LogPositive.hi = N3.frac (-393830698921) (549755813888) := by simp only [q11EdgeS005G032082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (-787661397844 : Int) * 274877906944 = (-196915349461 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G032082P02LogY * q11EdgeS005G032082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G032082P02LogY) * q11EdgeS005G032082P02LogP6) / ((1 : Rat) - (q11EdgeS005G032082P02LogY ^ 2))))) + ((q11EdgeS005G032082P02LogK : Rat) * L2.hi))) = q11EdgeS005G032082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (-787661397842 : Int) * 549755813888 = (-393830698921 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G032082P02LogY * q11EdgeS005G032082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G032082P02LogY) * q11EdgeS005G032082P02LogP6) / ((1 : Rat) - (q11EdgeS005G032082P02LogY ^ 2))))) + ((q11EdgeS005G032082P02LogUp - q11EdgeS005G032082P02LogDown) / q11EdgeS005G032082P02LogDown)) + ((q11EdgeS005G032082P02LogK : Rat) * L2.lo))) = q11EdgeS005G032082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G032082P02LogValue : QI := ⟨((-196915349461 : Rat) / 274877906944), ((-393830698921 : Rat) / 549755813888)⟩
theorem q11EdgeS005G032082P02LogValue_exact : logI q11EdgeS005G032082P02LogArgument = q11EdgeS005G032082P02LogValue := by
  refine q11LogI082_exact q11EdgeS005G032082P02LogArgument q11EdgeS005G032082P02LogK q11EdgeS005G032082P02LogPositive q11EdgeS005G032082P02LogValue q11EdgeS005G032082P02LogK_exact q11EdgeS005G032082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082P02LogArgument = N3.frac (17408438130445896944733772520579184363674761) (35635021590241195227939553323391644025000000) := by simp only [q11EdgeS005G032082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (35635021590241195227939553323391644025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 35635021590241195227939553323391644025000000 < (17408438130445896944733772520579184363674761 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G032082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G032082P02LogPositive.lo = N3.frac (-196915349461) (274877906944) := by simp only [q11EdgeS005G032082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G032082P02LogPositive.hi = N3.frac (-393830698921) (549755813888) := by simp only [q11EdgeS005G032082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G032082P02LogValue.lo = N3.frac (-196915349461) (274877906944) := by simp only [q11EdgeS005G032082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G032082P02LogValue.hi = N3.frac (-393830698921) (549755813888) := by simp only [q11EdgeS005G032082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-196915349461 : Int) * 274877906944 = (-196915349461 : Int) * 274877906944 := by decide +kernel
  have hBridge16 : q11EdgeS005G032082P02LogPositive.lo = q11EdgeS005G032082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-393830698921 : Int) * 549755813888 = (-393830698921 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G032082P02LogPositive.hi = q11EdgeS005G032082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G032082P02AtanMagnitude : Rat := ((3370053874402108058819 : Rat) / 2459913619230000000000)
def q11EdgeS005G032082P02AtanReduced : Rat := ((2459913619230000000000 : Rat) / 3370053874402108058819)
def q11EdgeS005G032082P02AtanRatio : Rat := ((-270507146286324176457 : Rat) / 20859956355298432235276)
def q11EdgeS005G032082P02AtanDown : Rat := ((-7129107743 : Rat) / 549755813888)
def q11EdgeS005G032082P02AtanUp : Rat := ((-14258215485 : Rat) / 1099511627776)
def q11EdgeS005G032082P02AtanIndex : Nat := 3
theorem q11EdgeS005G032082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G032082P02AtanArgument = q11EdgeS005G032082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS005G032082P02AtanArgument = N3.frac (-3370053874402108058819) (2459913619230000000000) := by simp only [q11EdgeS005G032082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (2459913619230000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-3370053874402108058819 : Int) * 1 < (0 : Int) * 2459913619230000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G032082P02AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G032082P02AtanArgument) = N3.frac (3370053874402108058819) (2459913619230000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-3370053874402108058819) (2459913619230000000000))
  have hBridge8 : q11EdgeS005G032082P02AtanMagnitude = N3.frac (3370053874402108058819) (2459913619230000000000) := by simp only [q11EdgeS005G032082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (2459913619230000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2459913619230000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (3370053874402108058819 : Int) * 2459913619230000000000 = (3370053874402108058819 : Int) * 2459913619230000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G032082P02AtanArgument) = q11EdgeS005G032082P02AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G032082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS005G032082P02AtanMagnitude = q11EdgeS005G032082P02AtanReduced := by
  have hBridge1 : q11EdgeS005G032082P02AtanMagnitude = N3.frac (3370053874402108058819) (2459913619230000000000) := by simp only [q11EdgeS005G032082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (2459913619230000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 2459913619230000000000 < (3370053874402108058819 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G032082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2459913619230000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (3370053874402108058819 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3370053874402108058819 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 2459913619230000000000 * (3370053874402108058819 : Int) = (2459913619230000000000 : Int) * 1 * (3370053874402108058819 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G032082P02AtanMagnitude) = N3.frac (2459913619230000000000) (3370053874402108058819) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G032082P02AtanReduced = N3.frac (2459913619230000000000) (3370053874402108058819) := by simp only [q11EdgeS005G032082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (3370053874402108058819 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3370053874402108058819 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2459913619230000000000 : Int) * 3370053874402108058819 = (2459913619230000000000 : Int) * 3370053874402108058819 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G032082P02AtanMagnitude) = q11EdgeS005G032082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G032082P02AtanIndex_exact : atIdx q11EdgeS005G032082P02AtanReduced = q11EdgeS005G032082P02AtanIndex := by
  have hBridge1 : q11EdgeS005G032082P02AtanReduced = N3.frac (2459913619230000000000) (3370053874402108058819) := by simp only [q11EdgeS005G032082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (3370053874402108058819 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 3370053874402108058819 ≤ (2459913619230000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G032082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (3370053874402108058819 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 3370053874402108058819 ≤ (2459913619230000000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G032082P02AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (3370053874402108058819 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 3370053874402108058819 ≤ (2459913619230000000000 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G032082P02AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G032082P02AtanIndex]
theorem q11EdgeS005G032082P02AtanRatio_exact : (q11EdgeS005G032082P02AtanReduced - (q11EdgeS005G032082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS005G032082P02AtanReduced * ((q11EdgeS005G032082P02AtanIndex : Rat) / 4)) = q11EdgeS005G032082P02AtanRatio := by
  have hBridge1 : q11EdgeS005G032082P02AtanReduced = N3.frac (2459913619230000000000) (3370053874402108058819) := by simp only [q11EdgeS005G032082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G032082P02AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G032082P02AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G032082P02AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G032082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3370053874402108058819 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (13480215497608432235276 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((2459913619230000000000 : Int) * 4 - (3 : Int) * 3370053874402108058819) * (13480215497608432235276 : Int) = (-270507146286324176457 : Int) * 3370053874402108058819 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G032082P02AtanReduced - ((q11EdgeS005G032082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-270507146286324176457) (13480215497608432235276) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3370053874402108058819 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3370053874402108058819 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2459913619230000000000 : Int) * (3 : Int) * (3370053874402108058819 : Int) = (1844935214422500000000 : Int) * 3370053874402108058819 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G032082P02AtanReduced * ((q11EdgeS005G032082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (1844935214422500000000) (3370053874402108058819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (3370053874402108058819 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3370053874402108058819 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 3370053874402108058819 + (1844935214422500000000 : Int) * 1) * (3370053874402108058819 : Int) = (5214989088824608058819 : Int) * 1 * 3370053874402108058819 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G032082P02AtanReduced * ((q11EdgeS005G032082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (5214989088824608058819) (3370053874402108058819) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (13480215497608432235276 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3370053874402108058819 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (20859956355298432235276 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5214989088824608058819 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-270507146286324176457 : Int) * 3370053874402108058819 * (20859956355298432235276 : Int) = (-270507146286324176457 : Int) * 13480215497608432235276 * (5214989088824608058819 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G032082P02AtanReduced - ((q11EdgeS005G032082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G032082P02AtanReduced * ((q11EdgeS005G032082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-270507146286324176457) (20859956355298432235276) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G032082P02AtanRatio = N3.frac (-270507146286324176457) (20859956355298432235276) := by simp only [q11EdgeS005G032082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (20859956355298432235276 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (20859956355298432235276 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-270507146286324176457 : Int) * 20859956355298432235276 = (-270507146286324176457 : Int) * 20859956355298432235276 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G032082P02AtanReduced - ((q11EdgeS005G032082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G032082P02AtanReduced * ((q11EdgeS005G032082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G032082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G032082P02AtanDown_exact : rdn q11EdgeS005G032082P02AtanRatio = q11EdgeS005G032082P02AtanDown := by
  have hBridge1 : q11EdgeS005G032082P02AtanRatio = N3.frac (-270507146286324176457) (20859956355298432235276) := by simp only [q11EdgeS005G032082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (20859956355298432235276 : Nat) := by decide +kernel
  have hInt3 : (-14258215486 : Int) * 20859956355298432235276 ≤ (-270507146286324176457 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-270507146286324176457 : Int) * 1099511627776 < ((-14258215486 : Int)+1) * 20859956355298432235276 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G032082P02AtanRatio) = N3.frac (-14258215486) 1099511627776 := root129_rdn_cert (-14258215486 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G032082P02AtanDown = N3.frac (-7129107743) (549755813888) := by simp only [q11EdgeS005G032082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-14258215486 : Int) * 549755813888 = (-7129107743 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G032082P02AtanRatio) = q11EdgeS005G032082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G032082P02AtanUp_exact : rup q11EdgeS005G032082P02AtanRatio = q11EdgeS005G032082P02AtanUp := by
  have hBridge1 : q11EdgeS005G032082P02AtanRatio = N3.frac (-270507146286324176457) (20859956355298432235276) := by simp only [q11EdgeS005G032082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (20859956355298432235276 : Nat) := by decide +kernel
  have hInt3 : ((-14258215485 : Int)-1) * 20859956355298432235276 < (-270507146286324176457 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-270507146286324176457 : Int) * 1099511627776 ≤ (-14258215485 : Int) * 20859956355298432235276 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G032082P02AtanRatio) = N3.frac (-14258215485) 1099511627776 := root129_rup_cert (-14258215485 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G032082P02AtanUp = N3.frac (-14258215485) (1099511627776) := by simp only [q11EdgeS005G032082P02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-14258215485 : Int) * 1099511627776 = (-14258215485 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G032082P02AtanRatio) = q11EdgeS005G032082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G032082P02AtanH0 : Rat := ((8737299152314067831112396046014149230440061150080878949873690924365332156707557622976930918973396971117442122080609452677 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS005G032082P02AtanH1 : Rat := ((9636000526595196622993277339734349523829302970861771280076119327676338341756113163611750654647867 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS005G032082P02AtanH2 : Rat := ((19129343148140573882881708464692713610170813759436046408764342318229016837 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS005G032082P02AtanH3 : Rat := ((9041858772513312424213738153610282409501527604415 : Rat) / (693 * 2 ^ 156))
def q11EdgeS005G032082P02AtanH4 : Rat := ((3324088586345328507455543 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G032082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G032082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G032082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G032082P02AtanP1 : Rat := ((50824177211302554049 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G032082P02AtanP2 : Rat := ((2583096989205885859725654693630566294401 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G032082P02AtanP3 : Rat := ((131283779133382023551979712053565657169653803438144948579649 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G032082P02AtanP4 : Rat := ((6672390055644512409712418997576638508261817991924464581875024399420608603948801 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G032082P02AtanP5 : Rat := ((339118734611009608158755203214507294390886658375081087821067054792505238056583674782142958131245249 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G032082P02AtanP6 : Rat := ((17235430663542633222932563266268770397706936826128736261104026395711721478561527247004953804310798476157266262496963201 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G032082P02AtanH6_exact : hsum (-q11EdgeS005G032082P02AtanDown ^ 2) 6 0 = q11EdgeS005G032082P02AtanH6 := by
  have hBridge1 : q11EdgeS005G032082P02AtanDown = N3.frac (-7129107743) (549755813888) := by simp only [q11EdgeS005G032082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7129107743 : Int) * (-7129107743 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (50824177211302554049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G032082P02AtanDown * q11EdgeS005G032082P02AtanDown) = N3.frac (50824177211302554049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P02AtanDown ^ 2) = (q11EdgeS005G032082P02AtanDown * q11EdgeS005G032082P02AtanDown) := pow_two q11EdgeS005G032082P02AtanDown
  have hBridge8 : (q11EdgeS005G032082P02AtanDown ^ 2) = N3.frac (50824177211302554049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082P02AtanDown ^ 2)) = N3.frac (-50824177211302554049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (50824177211302554049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082P02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G032082P02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G032082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G032082P02AtanH5_exact : hsum (-q11EdgeS005G032082P02AtanDown ^ 2) 5 1 = q11EdgeS005G032082P02AtanH5 := by
  have hBridge1 : q11EdgeS005G032082P02AtanDown = N3.frac (-7129107743) (549755813888) := by simp only [q11EdgeS005G032082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7129107743 : Int) * (-7129107743 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (50824177211302554049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G032082P02AtanDown * q11EdgeS005G032082P02AtanDown) = N3.frac (50824177211302554049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P02AtanDown ^ 2) = (q11EdgeS005G032082P02AtanDown * q11EdgeS005G032082P02AtanDown) := pow_two q11EdgeS005G032082P02AtanDown
  have hBridge8 : (q11EdgeS005G032082P02AtanDown ^ 2) = N3.frac (50824177211302554049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082P02AtanDown ^ 2)) = N3.frac (-50824177211302554049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (50824177211302554049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082P02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G032082P02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G032082P02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G032082P02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-50824177211302554049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G032082P02AtanDown ^ 2)) * q11EdgeS005G032082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G032082P02AtanDown ^ 2)) * q11EdgeS005G032082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G032082P02AtanDown ^ 2)) * q11EdgeS005G032082P02AtanH6)) = q11EdgeS005G032082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G032082P02AtanDown ^ 2) 5 0 q11EdgeS005G032082P02AtanH6 q11EdgeS005G032082P02AtanH5 q11EdgeS005G032082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b80d73fa7f5dc60a : q11EdgeS005G032082P02AtanH4 = N3.frac (3324088586345328507455543) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G032082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P02AtanH4_exact : hsum (-q11EdgeS005G032082P02AtanDown ^ 2) 4 2 = q11EdgeS005G032082P02AtanH4 := by
  have hBridge1 : q11EdgeS005G032082P02AtanDown = N3.frac (-7129107743) (549755813888) := by simp only [q11EdgeS005G032082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7129107743 : Int) * (-7129107743 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (50824177211302554049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G032082P02AtanDown * q11EdgeS005G032082P02AtanDown) = N3.frac (50824177211302554049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P02AtanDown ^ 2) = (q11EdgeS005G032082P02AtanDown * q11EdgeS005G032082P02AtanDown) := pow_two q11EdgeS005G032082P02AtanDown
  have hBridge8 : (q11EdgeS005G032082P02AtanDown ^ 2) = N3.frac (50824177211302554049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082P02AtanDown ^ 2)) = N3.frac (-50824177211302554049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (50824177211302554049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082P02AtanH4 = N3.frac (3324088586345328507455543) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b80d73fa7f5dc60a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G032082P02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G032082P02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-50824177211302554049 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-50824177211302554049 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G032082P02AtanDown ^ 2)) * q11EdgeS005G032082P02AtanH5) = N3.frac (-50824177211302554049) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-50824177211302554049 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324088586345328507455543 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G032082P02AtanDown ^ 2)) * q11EdgeS005G032082P02AtanH5)) = N3.frac (3324088586345328507455543) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324088586345328507455543 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324088586345328507455543 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G032082P02AtanDown ^ 2)) * q11EdgeS005G032082P02AtanH5)) = q11EdgeS005G032082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G032082P02AtanDown ^ 2) 4 1 q11EdgeS005G032082P02AtanH5 q11EdgeS005G032082P02AtanH4 q11EdgeS005G032082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_442fb48a7fcbdf98 : q11EdgeS005G032082P02AtanH3 = N3.frac (9041858772513312424213738153610282409501527604415) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G032082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P02AtanH3_exact : hsum (-q11EdgeS005G032082P02AtanDown ^ 2) 3 3 = q11EdgeS005G032082P02AtanH3 := by
  have hBridge1 : q11EdgeS005G032082P02AtanDown = N3.frac (-7129107743) (549755813888) := by simp only [q11EdgeS005G032082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7129107743 : Int) * (-7129107743 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (50824177211302554049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G032082P02AtanDown * q11EdgeS005G032082P02AtanDown) = N3.frac (50824177211302554049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P02AtanDown ^ 2) = (q11EdgeS005G032082P02AtanDown * q11EdgeS005G032082P02AtanDown) := pow_two q11EdgeS005G032082P02AtanDown
  have hBridge8 : (q11EdgeS005G032082P02AtanDown ^ 2) = N3.frac (50824177211302554049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082P02AtanDown ^ 2)) = N3.frac (-50824177211302554049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (50824177211302554049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082P02AtanH3 = N3.frac (9041858772513312424213738153610282409501527604415) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_442fb48a7fcbdf98
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G032082P02AtanH4 = N3.frac (3324088586345328507455543) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b80d73fa7f5dc60a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-50824177211302554049 : Int) * (3324088586345328507455543 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-168944067378483167365964117388396374222143607 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G032082P02AtanDown ^ 2)) * q11EdgeS005G032082P02AtanH4) = N3.frac (-168944067378483167365964117388396374222143607) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-168944067378483167365964117388396374222143607 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9041858772513312424213738153610282409501527604415 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G032082P02AtanDown ^ 2)) * q11EdgeS005G032082P02AtanH4)) = N3.frac (9041858772513312424213738153610282409501527604415) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9041858772513312424213738153610282409501527604415 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9041858772513312424213738153610282409501527604415 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G032082P02AtanDown ^ 2)) * q11EdgeS005G032082P02AtanH4)) = q11EdgeS005G032082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G032082P02AtanDown ^ 2) 3 2 q11EdgeS005G032082P02AtanH4 q11EdgeS005G032082P02AtanH3 q11EdgeS005G032082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_07add7ed94116345 : q11EdgeS005G032082P02AtanH2 = N3.frac (19129343148140573882881708464692713610170813759436046408764342318229016837) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G032082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P02AtanH2_exact : hsum (-q11EdgeS005G032082P02AtanDown ^ 2) 2 4 = q11EdgeS005G032082P02AtanH2 := by
  have hBridge1 : q11EdgeS005G032082P02AtanDown = N3.frac (-7129107743) (549755813888) := by simp only [q11EdgeS005G032082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7129107743 : Int) * (-7129107743 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (50824177211302554049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G032082P02AtanDown * q11EdgeS005G032082P02AtanDown) = N3.frac (50824177211302554049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P02AtanDown ^ 2) = (q11EdgeS005G032082P02AtanDown * q11EdgeS005G032082P02AtanDown) := pow_two q11EdgeS005G032082P02AtanDown
  have hBridge8 : (q11EdgeS005G032082P02AtanDown ^ 2) = N3.frac (50824177211302554049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082P02AtanDown ^ 2)) = N3.frac (-50824177211302554049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (50824177211302554049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082P02AtanH2 = N3.frac (19129343148140573882881708464692713610170813759436046408764342318229016837) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_07add7ed94116345
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G032082P02AtanH3 = N3.frac (9041858772513312424213738153610282409501527604415) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_442fb48a7fcbdf98
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-50824177211302554049 : Int) * (9041858772513312424213738153610282409501527604415 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-459545032573787177486957107840188804732062284053024429234966028526335 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G032082P02AtanDown ^ 2)) * q11EdgeS005G032082P02AtanH3) = N3.frac (-459545032573787177486957107840188804732062284053024429234966028526335) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-459545032573787177486957107840188804732062284053024429234966028526335 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19129343148140573882881708464692713610170813759436046408764342318229016837 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G032082P02AtanDown ^ 2)) * q11EdgeS005G032082P02AtanH3)) = N3.frac (19129343148140573882881708464692713610170813759436046408764342318229016837) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19129343148140573882881708464692713610170813759436046408764342318229016837 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19129343148140573882881708464692713610170813759436046408764342318229016837 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G032082P02AtanDown ^ 2)) * q11EdgeS005G032082P02AtanH3)) = q11EdgeS005G032082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G032082P02AtanDown ^ 2) 2 3 q11EdgeS005G032082P02AtanH3 q11EdgeS005G032082P02AtanH2 q11EdgeS005G032082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_dafb033d075f0d4c : q11EdgeS005G032082P02AtanH1 = N3.frac (9636000526595196622993277339734349523829302970861771280076119327676338341756113163611750654647867) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G032082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P02AtanH1_exact : hsum (-q11EdgeS005G032082P02AtanDown ^ 2) 1 5 = q11EdgeS005G032082P02AtanH1 := by
  have hBridge1 : q11EdgeS005G032082P02AtanDown = N3.frac (-7129107743) (549755813888) := by simp only [q11EdgeS005G032082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7129107743 : Int) * (-7129107743 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (50824177211302554049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G032082P02AtanDown * q11EdgeS005G032082P02AtanDown) = N3.frac (50824177211302554049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P02AtanDown ^ 2) = (q11EdgeS005G032082P02AtanDown * q11EdgeS005G032082P02AtanDown) := pow_two q11EdgeS005G032082P02AtanDown
  have hBridge8 : (q11EdgeS005G032082P02AtanDown ^ 2) = N3.frac (50824177211302554049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082P02AtanDown ^ 2)) = N3.frac (-50824177211302554049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (50824177211302554049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082P02AtanH1 = N3.frac (9636000526595196622993277339734349523829302970861771280076119327676338341756113163611750654647867) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_dafb033d075f0d4c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G032082P02AtanH2 = N3.frac (19129343148140573882881708464692713610170813759436046408764342318229016837) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_07add7ed94116345
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-50824177211302554049 : Int) * (19129343148140573882881708464692713610170813759436046408764342318229016837 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-972233126096912812386998647809430725867823364533209333384801365317061668261192937160323523013 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G032082P02AtanDown ^ 2)) * q11EdgeS005G032082P02AtanH2) = N3.frac (-972233126096912812386998647809430725867823364533209333384801365317061668261192937160323523013) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-972233126096912812386998647809430725867823364533209333384801365317061668261192937160323523013 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9636000526595196622993277339734349523829302970861771280076119327676338341756113163611750654647867 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G032082P02AtanDown ^ 2)) * q11EdgeS005G032082P02AtanH2)) = N3.frac (9636000526595196622993277339734349523829302970861771280076119327676338341756113163611750654647867) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9636000526595196622993277339734349523829302970861771280076119327676338341756113163611750654647867 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9636000526595196622993277339734349523829302970861771280076119327676338341756113163611750654647867 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G032082P02AtanDown ^ 2)) * q11EdgeS005G032082P02AtanH2)) = q11EdgeS005G032082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G032082P02AtanDown ^ 2) 1 4 q11EdgeS005G032082P02AtanH2 q11EdgeS005G032082P02AtanH1 q11EdgeS005G032082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ea893a9a56a5e8c0 : q11EdgeS005G032082P02AtanH0 = N3.frac (8737299152314067831112396046014149230440061150080878949873690924365332156707557622976930918973396971117442122080609452677) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G032082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P02AtanH0_exact : hsum (-q11EdgeS005G032082P02AtanDown ^ 2) 0 6 = q11EdgeS005G032082P02AtanH0 := by
  have hBridge1 : q11EdgeS005G032082P02AtanDown = N3.frac (-7129107743) (549755813888) := by simp only [q11EdgeS005G032082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7129107743 : Int) * (-7129107743 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (50824177211302554049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G032082P02AtanDown * q11EdgeS005G032082P02AtanDown) = N3.frac (50824177211302554049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P02AtanDown ^ 2) = (q11EdgeS005G032082P02AtanDown * q11EdgeS005G032082P02AtanDown) := pow_two q11EdgeS005G032082P02AtanDown
  have hBridge8 : (q11EdgeS005G032082P02AtanDown ^ 2) = N3.frac (50824177211302554049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082P02AtanDown ^ 2)) = N3.frac (-50824177211302554049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (50824177211302554049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082P02AtanH0 = N3.frac (8737299152314067831112396046014149230440061150080878949873690924365332156707557622976930918973396971117442122080609452677) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ea893a9a56a5e8c0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G032082P02AtanH1 = N3.frac (9636000526595196622993277339734349523829302970861771280076119327676338341756113163611750654647867) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_dafb033d075f0d4c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-50824177211302554049 : Int) * (9636000526595196622993277339734349523829302970861771280076119327676338341756113163611750654647867 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-489741798371879002603886593698566974421830537538503210522620960199103339663802210296765709881921387835701049830063483 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G032082P02AtanDown ^ 2)) * q11EdgeS005G032082P02AtanH1) = N3.frac (-489741798371879002603886593698566974421830537538503210522620960199103339663802210296765709881921387835701049830063483) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-489741798371879002603886593698566974421830537538503210522620960199103339663802210296765709881921387835701049830063483 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8737299152314067831112396046014149230440061150080878949873690924365332156707557622976930918973396971117442122080609452677 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G032082P02AtanDown ^ 2)) * q11EdgeS005G032082P02AtanH1)) = N3.frac (8737299152314067831112396046014149230440061150080878949873690924365332156707557622976930918973396971117442122080609452677) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8737299152314067831112396046014149230440061150080878949873690924365332156707557622976930918973396971117442122080609452677 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8737299152314067831112396046014149230440061150080878949873690924365332156707557622976930918973396971117442122080609452677 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G032082P02AtanDown ^ 2)) * q11EdgeS005G032082P02AtanH1)) = q11EdgeS005G032082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G032082P02AtanDown ^ 2) 0 5 q11EdgeS005G032082P02AtanH1 q11EdgeS005G032082P02AtanH0 q11EdgeS005G032082P02AtanH1_exact hBridge33
theorem q11EdgeS005G032082P02AtanP0_exact : (q11EdgeS005G032082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G032082P02AtanP0 := by
  have hBridge1 : q11EdgeS005G032082P02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G032082P02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G032082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_87bcf2ac7cf8e392 : q11EdgeS005G032082P02AtanP1 = N3.frac (50824177211302554049) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G032082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P02AtanP1_exact : (q11EdgeS005G032082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G032082P02AtanP1 := by
  have hBridge1 : q11EdgeS005G032082P02AtanP1 = N3.frac (50824177211302554049) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_87bcf2ac7cf8e392
  have hBridge2 : q11EdgeS005G032082P02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G032082P02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082P02AtanDown = N3.frac (-7129107743) (549755813888) := by simp only [q11EdgeS005G032082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7129107743 : Int) * (-7129107743 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (50824177211302554049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G032082P02AtanDown * q11EdgeS005G032082P02AtanDown) = N3.frac (50824177211302554049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P02AtanDown ^ 2) = (q11EdgeS005G032082P02AtanDown * q11EdgeS005G032082P02AtanDown) := pow_two q11EdgeS005G032082P02AtanDown
  have hBridge10 : (q11EdgeS005G032082P02AtanDown ^ 2) = N3.frac (50824177211302554049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (50824177211302554049 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (50824177211302554049 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G032082P02AtanP0 * (q11EdgeS005G032082P02AtanDown ^ 2)) = N3.frac (50824177211302554049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (50824177211302554049 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (50824177211302554049 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082P02AtanP0 * (q11EdgeS005G032082P02AtanDown ^ 2)) = q11EdgeS005G032082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P02AtanDown ^ 2) 0 q11EdgeS005G032082P02AtanP0 q11EdgeS005G032082P02AtanP1 q11EdgeS005G032082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5bcdbd5444e434be : q11EdgeS005G032082P02AtanP2 = N3.frac (2583096989205885859725654693630566294401) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G032082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P02AtanP2_exact : (q11EdgeS005G032082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G032082P02AtanP2 := by
  have hBridge1 : q11EdgeS005G032082P02AtanP2 = N3.frac (2583096989205885859725654693630566294401) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5bcdbd5444e434be
  have hBridge2 : q11EdgeS005G032082P02AtanP1 = N3.frac (50824177211302554049) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_87bcf2ac7cf8e392
  have hBridge3 : q11EdgeS005G032082P02AtanDown = N3.frac (-7129107743) (549755813888) := by simp only [q11EdgeS005G032082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7129107743 : Int) * (-7129107743 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (50824177211302554049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G032082P02AtanDown * q11EdgeS005G032082P02AtanDown) = N3.frac (50824177211302554049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P02AtanDown ^ 2) = (q11EdgeS005G032082P02AtanDown * q11EdgeS005G032082P02AtanDown) := pow_two q11EdgeS005G032082P02AtanDown
  have hBridge10 : (q11EdgeS005G032082P02AtanDown ^ 2) = N3.frac (50824177211302554049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (50824177211302554049 : Int) * (50824177211302554049 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (2583096989205885859725654693630566294401 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G032082P02AtanP1 * (q11EdgeS005G032082P02AtanDown ^ 2)) = N3.frac (2583096989205885859725654693630566294401) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2583096989205885859725654693630566294401 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (2583096989205885859725654693630566294401 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082P02AtanP1 * (q11EdgeS005G032082P02AtanDown ^ 2)) = q11EdgeS005G032082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P02AtanDown ^ 2) 1 q11EdgeS005G032082P02AtanP1 q11EdgeS005G032082P02AtanP2 q11EdgeS005G032082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_66cf2e4a313a78a0 : q11EdgeS005G032082P02AtanP3 = N3.frac (131283779133382023551979712053565657169653803438144948579649) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G032082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P02AtanP3_exact : (q11EdgeS005G032082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G032082P02AtanP3 := by
  have hBridge1 : q11EdgeS005G032082P02AtanP3 = N3.frac (131283779133382023551979712053565657169653803438144948579649) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_66cf2e4a313a78a0
  have hBridge2 : q11EdgeS005G032082P02AtanP2 = N3.frac (2583096989205885859725654693630566294401) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5bcdbd5444e434be
  have hBridge3 : q11EdgeS005G032082P02AtanDown = N3.frac (-7129107743) (549755813888) := by simp only [q11EdgeS005G032082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7129107743 : Int) * (-7129107743 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (50824177211302554049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G032082P02AtanDown * q11EdgeS005G032082P02AtanDown) = N3.frac (50824177211302554049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P02AtanDown ^ 2) = (q11EdgeS005G032082P02AtanDown * q11EdgeS005G032082P02AtanDown) := pow_two q11EdgeS005G032082P02AtanDown
  have hBridge10 : (q11EdgeS005G032082P02AtanDown ^ 2) = N3.frac (50824177211302554049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2583096989205885859725654693630566294401 : Int) * (50824177211302554049 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (131283779133382023551979712053565657169653803438144948579649 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G032082P02AtanP2 * (q11EdgeS005G032082P02AtanDown ^ 2)) = N3.frac (131283779133382023551979712053565657169653803438144948579649) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (131283779133382023551979712053565657169653803438144948579649 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (131283779133382023551979712053565657169653803438144948579649 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082P02AtanP2 * (q11EdgeS005G032082P02AtanDown ^ 2)) = q11EdgeS005G032082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P02AtanDown ^ 2) 2 q11EdgeS005G032082P02AtanP2 q11EdgeS005G032082P02AtanP3 q11EdgeS005G032082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7d5a5b039a587775 : q11EdgeS005G032082P02AtanP4 = N3.frac (6672390055644512409712418997576638508261817991924464581875024399420608603948801) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G032082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P02AtanP4_exact : (q11EdgeS005G032082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G032082P02AtanP4 := by
  have hBridge1 : q11EdgeS005G032082P02AtanP4 = N3.frac (6672390055644512409712418997576638508261817991924464581875024399420608603948801) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7d5a5b039a587775
  have hBridge2 : q11EdgeS005G032082P02AtanP3 = N3.frac (131283779133382023551979712053565657169653803438144948579649) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_66cf2e4a313a78a0
  have hBridge3 : q11EdgeS005G032082P02AtanDown = N3.frac (-7129107743) (549755813888) := by simp only [q11EdgeS005G032082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7129107743 : Int) * (-7129107743 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (50824177211302554049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G032082P02AtanDown * q11EdgeS005G032082P02AtanDown) = N3.frac (50824177211302554049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P02AtanDown ^ 2) = (q11EdgeS005G032082P02AtanDown * q11EdgeS005G032082P02AtanDown) := pow_two q11EdgeS005G032082P02AtanDown
  have hBridge10 : (q11EdgeS005G032082P02AtanDown ^ 2) = N3.frac (50824177211302554049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (131283779133382023551979712053565657169653803438144948579649 : Int) * (50824177211302554049 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (6672390055644512409712418997576638508261817991924464581875024399420608603948801 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G032082P02AtanP3 * (q11EdgeS005G032082P02AtanDown ^ 2)) = N3.frac (6672390055644512409712418997576638508261817991924464581875024399420608603948801) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6672390055644512409712418997576638508261817991924464581875024399420608603948801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (6672390055644512409712418997576638508261817991924464581875024399420608603948801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082P02AtanP3 * (q11EdgeS005G032082P02AtanDown ^ 2)) = q11EdgeS005G032082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P02AtanDown ^ 2) 3 q11EdgeS005G032082P02AtanP3 q11EdgeS005G032082P02AtanP4 q11EdgeS005G032082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6d45f8cd461b0053 : q11EdgeS005G032082P02AtanP5 = N3.frac (339118734611009608158755203214507294390886658375081087821067054792505238056583674782142958131245249) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G032082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P02AtanP5_exact : (q11EdgeS005G032082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G032082P02AtanP5 := by
  have hBridge1 : q11EdgeS005G032082P02AtanP5 = N3.frac (339118734611009608158755203214507294390886658375081087821067054792505238056583674782142958131245249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6d45f8cd461b0053
  have hBridge2 : q11EdgeS005G032082P02AtanP4 = N3.frac (6672390055644512409712418997576638508261817991924464581875024399420608603948801) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7d5a5b039a587775
  have hBridge3 : q11EdgeS005G032082P02AtanDown = N3.frac (-7129107743) (549755813888) := by simp only [q11EdgeS005G032082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7129107743 : Int) * (-7129107743 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (50824177211302554049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G032082P02AtanDown * q11EdgeS005G032082P02AtanDown) = N3.frac (50824177211302554049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P02AtanDown ^ 2) = (q11EdgeS005G032082P02AtanDown * q11EdgeS005G032082P02AtanDown) := pow_two q11EdgeS005G032082P02AtanDown
  have hBridge10 : (q11EdgeS005G032082P02AtanDown ^ 2) = N3.frac (50824177211302554049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6672390055644512409712418997576638508261817991924464581875024399420608603948801 : Int) * (50824177211302554049 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (339118734611009608158755203214507294390886658375081087821067054792505238056583674782142958131245249 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G032082P02AtanP4 * (q11EdgeS005G032082P02AtanDown ^ 2)) = N3.frac (339118734611009608158755203214507294390886658375081087821067054792505238056583674782142958131245249) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (339118734611009608158755203214507294390886658375081087821067054792505238056583674782142958131245249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (339118734611009608158755203214507294390886658375081087821067054792505238056583674782142958131245249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082P02AtanP4 * (q11EdgeS005G032082P02AtanDown ^ 2)) = q11EdgeS005G032082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P02AtanDown ^ 2) 4 q11EdgeS005G032082P02AtanP4 q11EdgeS005G032082P02AtanP5 q11EdgeS005G032082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c16f1214dc240741 : q11EdgeS005G032082P02AtanP6 = N3.frac (17235430663542633222932563266268770397706936826128736261104026395711721478561527247004953804310798476157266262496963201) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G032082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P02AtanP6_exact : (q11EdgeS005G032082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G032082P02AtanP6 := by
  have hBridge1 : q11EdgeS005G032082P02AtanP6 = N3.frac (17235430663542633222932563266268770397706936826128736261104026395711721478561527247004953804310798476157266262496963201) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c16f1214dc240741
  have hBridge2 : q11EdgeS005G032082P02AtanP5 = N3.frac (339118734611009608158755203214507294390886658375081087821067054792505238056583674782142958131245249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6d45f8cd461b0053
  have hBridge3 : q11EdgeS005G032082P02AtanDown = N3.frac (-7129107743) (549755813888) := by simp only [q11EdgeS005G032082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7129107743 : Int) * (-7129107743 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (50824177211302554049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G032082P02AtanDown * q11EdgeS005G032082P02AtanDown) = N3.frac (50824177211302554049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P02AtanDown ^ 2) = (q11EdgeS005G032082P02AtanDown * q11EdgeS005G032082P02AtanDown) := pow_two q11EdgeS005G032082P02AtanDown
  have hBridge10 : (q11EdgeS005G032082P02AtanDown ^ 2) = N3.frac (50824177211302554049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (339118734611009608158755203214507294390886658375081087821067054792505238056583674782142958131245249 : Int) * (50824177211302554049 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (17235430663542633222932563266268770397706936826128736261104026395711721478561527247004953804310798476157266262496963201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G032082P02AtanP5 * (q11EdgeS005G032082P02AtanDown ^ 2)) = N3.frac (17235430663542633222932563266268770397706936826128736261104026395711721478561527247004953804310798476157266262496963201) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17235430663542633222932563266268770397706936826128736261104026395711721478561527247004953804310798476157266262496963201 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (17235430663542633222932563266268770397706936826128736261104026395711721478561527247004953804310798476157266262496963201 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082P02AtanP5 * (q11EdgeS005G032082P02AtanDown ^ 2)) = q11EdgeS005G032082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P02AtanDown ^ 2) 5 q11EdgeS005G032082P02AtanP5 q11EdgeS005G032082P02AtanP6 q11EdgeS005G032082P02AtanP5_exact hBridge19
def q11EdgeS005G032082P02AtanSeries : QI := ⟨((-244734613948593184448262291437218456329648071337849623161573574465535763289350869237824193913019173922916035381509320029541754322916882868956086421033675287 : Rat) / (45045 * 2 ^ 507)), ((-244734613931427759222555401099650999136670907395723810227207059119263967766786883561258191787660134118977070532091340950962274308293941668789275416481666537 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS005G032082P02AtanShifted : QI := ⟨((1134914209675829461344812093654403090444568543148767427545688567266953880633951272190144435209508934887923315690986437412229934475209287946961732675790747408103101306337177 : Rat) / (4295825958251953125 * 2 ^ 507)), ((1134914209677466483863406880772261091785570474584210019310353326081733644500678640327034843393876806760396338935553067225587647833372955812256085731139526410660012726323303 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G032082P02AtanPositive : QI := ⟨((1692401827732262145283684016183964305788823179460214609338057602467169816703508573126164124831207098450379640800512984338161035694426372240368886434218743138105236264417177 : Rat) / (4295825958251953125 * 2 ^ 507)), ((1692401827733899167811278429762557274813830489917483324382238879895475572601624787678819324693983696233785092103479293885335990915781320830676068549693828752605945506990183 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G032082P02AtanValue : QI := ⟨((-516914645453 : Rat) / 549755813888), ((-129228661363 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_562a82876b6e3992 : q11EdgeS005G032082P02AtanSeries.lo = N3.frac (-244734613948593184448262291437218456329648071337849623161573574465535763289350869237824193913019173922916035381509320029541754322916882868956086421033675287) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G032082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f9e4d00def4851e8 : q11EdgeS005G032082P02AtanSeries.hi = N3.frac (-244734613931427759222555401099650999136670907395723810227207059119263967766786883561258191787660134118977070532091340950962274308293941668789275416481666537) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G032082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P02AtanSeries_exact : atser q11EdgeS005G032082P02AtanRatio = q11EdgeS005G032082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G032082P02AtanRatio q11EdgeS005G032082P02AtanDown q11EdgeS005G032082P02AtanUp q11EdgeS005G032082P02AtanH0 q11EdgeS005G032082P02AtanP6 q11EdgeS005G032082P02AtanSeries
    q11EdgeS005G032082P02AtanDown_exact q11EdgeS005G032082P02AtanUp_exact q11EdgeS005G032082P02AtanH0_exact q11EdgeS005G032082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082P02AtanDown = N3.frac (-7129107743) (549755813888) := by simp only [q11EdgeS005G032082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G032082P02AtanUp = N3.frac (-14258215485) (1099511627776) := by simp only [q11EdgeS005G032082P02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G032082P02AtanH0 = N3.frac (8737299152314067831112396046014149230440061150080878949873690924365332156707557622976930918973396971117442122080609452677) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ea893a9a56a5e8c0
  have hBridge7 : q11EdgeS005G032082P02AtanP6 = N3.frac (17235430663542633222932563266268770397706936826128736261104026395711721478561527247004953804310798476157266262496963201) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c16f1214dc240741
  have hInt8 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-7129107743 : Int) * 1 < (0 : Int) * 549755813888 := by decide +kernel
  have hBridge11 : q11EdgeS005G032082P02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-7129107743 : Int) * (8737299152314067831112396046014149230440061150080878949873690924365332156707557622976930918973396971117442122080609452677 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (-62289147039669557342610598954922055566287731242435079197790238840881716839150738436583512924829349957806103994879224119238592778011 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G032082P02AtanDown * q11EdgeS005G032082P02AtanH0) = N3.frac (-62289147039669557342610598954922055566287731242435079197790238840881716839150738436583512924829349957806103994879224119238592778011) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G032082P02AtanDown) = N3.frac (7129107743) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-7129107743) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (7129107743 : Int) * (17235430663542633222932563266268770397706936826128736261104026395711721478561527247004953804310798476157266262496963201 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (122873242197401414320217581948394061761381712771966218393841584306144815588672392398528489725669420194885367797679770870235165343 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G032082P02AtanDown) * q11EdgeS005G032082P02AtanP6) = N3.frac (122873242197401414320217581948394061761381712771966218393841584306144815588672392398528489725669420194885367797679770870235165343) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (122873242197401414320217581948394061761381712771966218393841584306144815588672392398528489725669420194885367797679770870235165343 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (122873242197401414320217581948394061761381712771966218393841584306144815588672392398528489725669420194885367797679770870235165343 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G032082P02AtanDown) * q11EdgeS005G032082P02AtanP6) / (13 : Rat)) = N3.frac (122873242197401414320217581948394061761381712771966218393841584306144815588672392398528489725669420194885367797679770870235165343) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-62289147039669557342610598954922055566287731242435079197790238840881716839150738436583512924829349957806103994879224119238592778011 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (122873242197401414320217581948394061761381712771966218393841584306144815588672392398528489725669420194885367797679770870235165343 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-244734613948593184448262291437218456329648071337849623161573574465535763289350869237824193913019173922916035381509320029541754322916882868956086421033675287 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G032082P02AtanDown * q11EdgeS005G032082P02AtanH0) - (((-q11EdgeS005G032082P02AtanDown) * q11EdgeS005G032082P02AtanP6) / (13 : Rat))) = N3.frac (-244734613948593184448262291437218456329648071337849623161573574465535763289350869237824193913019173922916035381509320029541754322916882868956086421033675287) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-62289147039669557342610598954922055566287731242435079197790238840881716839150738436583512924829349957806103994879224119238592778011 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (122873242197401414320217581948394061761381712771966218393841584306144815588672392398528489725669420194885367797679770870235165343 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-244734613948593184448261439925650028337846832230006720790725568090266253563457399915644952329447144423236713579075521140459803767318044948143955691337848297 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G032082P02AtanDown * q11EdgeS005G032082P02AtanH0) + (((-q11EdgeS005G032082P02AtanDown) * q11EdgeS005G032082P02AtanP6) / (13 : Rat))) = N3.frac (-244734613948593184448261439925650028337846832230006720790725568090266253563457399915644952329447144423236713579075521140459803767318044948143955691337848297) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-14258215485 : Int) * 549755813888 - (-7129107743 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge44 : (q11EdgeS005G032082P02AtanUp - q11EdgeS005G032082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-244734613948593184448261439925650028337846832230006720790725568090266253563457399915644952329447144423236713579075521140459803767318044948143955691337848297 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-244734613931427759222555401099650999136670907395723810227207059119263967766786883561258191787660134118977070532091340950962274308293941668789275416481666537 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G032082P02AtanDown * q11EdgeS005G032082P02AtanH0) + (((-q11EdgeS005G032082P02AtanDown) * q11EdgeS005G032082P02AtanP6) / (13 : Rat))) + (q11EdgeS005G032082P02AtanUp - q11EdgeS005G032082P02AtanDown)) = N3.frac (-244734613931427759222555401099650999136670907395723810227207059119263967766786883561258191787660134118977070532091340950962274308293941668789275416481666537) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G032082P02AtanSeries.lo = N3.frac (-244734613948593184448262291437218456329648071337849623161573574465535763289350869237824193913019173922916035381509320029541754322916882868956086421033675287) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_562a82876b6e3992
  have hBridge53 : q11EdgeS005G032082P02AtanSeries.hi = N3.frac (-244734613931427759222555401099650999136670907395723810227207059119263967766786883561258191787660134118977070532091340950962274308293941668789275416481666537) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f9e4d00def4851e8
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-244734613948593184448262291437218456329648071337849623161573574465535763289350869237824193913019173922916035381509320029541754322916882868956086421033675287 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-244734613948593184448262291437218456329648071337849623161573574465535763289350869237824193913019173922916035381509320029541754322916882868956086421033675287 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G032082P02AtanDown * q11EdgeS005G032082P02AtanH0) - (((-q11EdgeS005G032082P02AtanDown) * q11EdgeS005G032082P02AtanP6) / (13 : Rat))) = q11EdgeS005G032082P02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-244734613931427759222555401099650999136670907395723810227207059119263967766786883561258191787660134118977070532091340950962274308293941668789275416481666537 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-244734613931427759222555401099650999136670907395723810227207059119263967766786883561258191787660134118977070532091340950962274308293941668789275416481666537 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G032082P02AtanDown * q11EdgeS005G032082P02AtanH0) + (((-q11EdgeS005G032082P02AtanDown) * q11EdgeS005G032082P02AtanP6) / (13 : Rat))) + (q11EdgeS005G032082P02AtanUp - q11EdgeS005G032082P02AtanDown)) = q11EdgeS005G032082P02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_d2bdd7b1512aeb96 : q11EdgeS005G032082P02AtanShifted.lo = N3.frac (1134914209675829461344812093654403090444568543148767427545688567266953880633951272190144435209508934887923315690986437412229934475209287946961732675790747408103101306337177) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G032082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1b5dcdf5ad23e19f : q11EdgeS005G032082P02AtanShifted.hi = N3.frac (1134914209677466483863406880772261091785570474584210019310353326081733644500678640327034843393876806760396338935553067225587647833372955812256085731139526410660012726323303) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G032082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P02AtanShifted_exact : atanS q11EdgeS005G032082P02AtanReduced = q11EdgeS005G032082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G032082P02AtanReduced q11EdgeS005G032082P02AtanRatio q11EdgeS005G032082P02AtanIndex q11EdgeS005G032082P02AtanSeries q11EdgeS005G032082P02AtanShifted
    q11EdgeS005G032082P02AtanIndex_exact q11EdgeS005G032082P02AtanRatio_exact q11EdgeS005G032082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G032082P02AtanSeries.lo = N3.frac (-244734613948593184448262291437218456329648071337849623161573574465535763289350869237824193913019173922916035381509320029541754322916882868956086421033675287) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_562a82876b6e3992
  have hBridge9 : q11EdgeS005G032082P02AtanSeries.hi = N3.frac (-244734613931427759222555401099650999136670907395723810227207059119263967766786883561258191787660134118977070532091340950962274308293941668789275416481666537) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f9e4d00def4851e8
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-244734613948593184448262291437218456329648071337849623161573574465535763289350869237824193913019173922916035381509320029541754322916882868956086421033675287 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1134914209675829461344812093654403090444568543148767427545688567266953880633951272190144435209508934887923315690986437412229934475209287946961732675790747408103101306337177 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G032082P02AtanSeries.lo) = N3.frac (1134914209675829461344812093654403090444568543148767427545688567266953880633951272190144435209508934887923315690986437412229934475209287946961732675790747408103101306337177) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-244734613931427759222555401099650999136670907395723810227207059119263967766786883561258191787660134118977070532091340950962274308293941668789275416481666537 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1134914209677466483863406880772261091785570474584210019310353326081733644500678640327034843393876806760396338935553067225587647833372955812256085731139526410660012726323303 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G032082P02AtanSeries.hi) = N3.frac (1134914209677466483863406880772261091785570474584210019310353326081733644500678640327034843393876806760396338935553067225587647833372955812256085731139526410660012726323303) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G032082P02AtanShifted.lo = N3.frac (1134914209675829461344812093654403090444568543148767427545688567266953880633951272190144435209508934887923315690986437412229934475209287946961732675790747408103101306337177) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d2bdd7b1512aeb96
  have hBridge21 : q11EdgeS005G032082P02AtanShifted.hi = N3.frac (1134914209677466483863406880772261091785570474584210019310353326081733644500678640327034843393876806760396338935553067225587647833372955812256085731139526410660012726323303) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1b5dcdf5ad23e19f
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (1134914209675829461344812093654403090444568543148767427545688567266953880633951272190144435209508934887923315690986437412229934475209287946961732675790747408103101306337177 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1134914209675829461344812093654403090444568543148767427545688567266953880633951272190144435209508934887923315690986437412229934475209287946961732675790747408103101306337177 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G032082P02AtanSeries.lo) = q11EdgeS005G032082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (1134914209677466483863406880772261091785570474584210019310353326081733644500678640327034843393876806760396338935553067225587647833372955812256085731139526410660012726323303 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1134914209677466483863406880772261091785570474584210019310353326081733644500678640327034843393876806760396338935553067225587647833372955812256085731139526410660012726323303 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G032082P02AtanSeries.hi) = q11EdgeS005G032082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G032082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_343ae84ea996324a : q11EdgeS005G032082P02AtanPositive.lo = N3.frac (1692401827732262145283684016183964305788823179460214609338057602467169816703508573126164124831207098450379640800512984338161035694426372240368886434218743138105236264417177) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G032082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_27ccf605e85d22af : q11EdgeS005G032082P02AtanPositive.hi = N3.frac (1692401827733899167811278429762557274813830489917483324382238879895475572601624787678819324693983696233785092103479293885335990915781320830676068549693828752605945506990183) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G032082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P02AtanPositive_exact : atanP q11EdgeS005G032082P02AtanMagnitude = q11EdgeS005G032082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G032082P02AtanMagnitude q11EdgeS005G032082P02AtanReduced q11EdgeS005G032082P02AtanShifted q11EdgeS005G032082P02AtanPositive
    q11EdgeS005G032082P02AtanReduced_exact q11EdgeS005G032082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082P02AtanMagnitude = N3.frac (3370053874402108058819) (2459913619230000000000) := by simp only [q11EdgeS005G032082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (2459913619230000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 2459913619230000000000 < (3370053874402108058819 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G032082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G032082P02AtanShifted.lo = N3.frac (1134914209675829461344812093654403090444568543148767427545688567266953880633951272190144435209508934887923315690986437412229934475209287946961732675790747408103101306337177) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d2bdd7b1512aeb96
  have hBridge24 : q11EdgeS005G032082P02AtanShifted.hi = N3.frac (1134914209677466483863406880772261091785570474584210019310353326081733644500678640327034843393876806760396338935553067225587647833372955812256085731139526410660012726323303) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1b5dcdf5ad23e19f
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (1134914209677466483863406880772261091785570474584210019310353326081733644500678640327034843393876806760396338935553067225587647833372955812256085731139526410660012726323303 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1692401827732262145283684016183964305788823179460214609338057602467169816703508573126164124831207098450379640800512984338161035694426372240368886434218743138105236264417177 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G032082P02AtanShifted.hi) = N3.frac (1692401827732262145283684016183964305788823179460214609338057602467169816703508573126164124831207098450379640800512984338161035694426372240368886434218743138105236264417177) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (1134914209675829461344812093654403090444568543148767427545688567266953880633951272190144435209508934887923315690986437412229934475209287946961732675790747408103101306337177 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1692401827733899167811278429762557274813830489917483324382238879895475572601624787678819324693983696233785092103479293885335990915781320830676068549693828752605945506990183 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G032082P02AtanShifted.lo) = N3.frac (1692401827733899167811278429762557274813830489917483324382238879895475572601624787678819324693983696233785092103479293885335990915781320830676068549693828752605945506990183) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G032082P02AtanPositive.lo = N3.frac (1692401827732262145283684016183964305788823179460214609338057602467169816703508573126164124831207098450379640800512984338161035694426372240368886434218743138105236264417177) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_343ae84ea996324a
  have hBridge46 : q11EdgeS005G032082P02AtanPositive.hi = N3.frac (1692401827733899167811278429762557274813830489917483324382238879895475572601624787678819324693983696233785092103479293885335990915781320830676068549693828752605945506990183) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_27ccf605e85d22af
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (1692401827732262145283684016183964305788823179460214609338057602467169816703508573126164124831207098450379640800512984338161035694426372240368886434218743138105236264417177 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1692401827732262145283684016183964305788823179460214609338057602467169816703508573126164124831207098450379640800512984338161035694426372240368886434218743138105236264417177 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G032082P02AtanShifted.hi) = q11EdgeS005G032082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (1692401827733899167811278429762557274813830489917483324382238879895475572601624787678819324693983696233785092103479293885335990915781320830676068549693828752605945506990183 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1692401827733899167811278429762557274813830489917483324382238879895475572601624787678819324693983696233785092103479293885335990915781320830676068549693828752605945506990183 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G032082P02AtanShifted.lo) = q11EdgeS005G032082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G032082P02AtanValue_exact : atanI q11EdgeS005G032082P02AtanArgument = q11EdgeS005G032082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G032082P02AtanArgument q11EdgeS005G032082P02AtanMagnitude q11EdgeS005G032082P02AtanPositive q11EdgeS005G032082P02AtanValue
    q11EdgeS005G032082P02AtanMagnitude_exact q11EdgeS005G032082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082P02AtanArgument = N3.frac (-3370053874402108058819) (2459913619230000000000) := by simp only [q11EdgeS005G032082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (2459913619230000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-3370053874402108058819 : Int) * 1 < (0 : Int) * 2459913619230000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G032082P02AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G032082P02AtanPositive.lo = N3.frac (1692401827732262145283684016183964305788823179460214609338057602467169816703508573126164124831207098450379640800512984338161035694426372240368886434218743138105236264417177) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_343ae84ea996324a
  have hBridge10 : q11EdgeS005G032082P02AtanPositive.hi = N3.frac (1692401827733899167811278429762557274813830489917483324382238879895475572601624787678819324693983696233785092103479293885335990915781320830676068549693828752605945506990183) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_27ccf605e85d22af
  have hBridge11 : (-q11EdgeS005G032082P02AtanPositive.hi) = N3.frac (-1692401827733899167811278429762557274813830489917483324382238879895475572601624787678819324693983696233785092103479293885335990915781320830676068549693828752605945506990183) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (1692401827733899167811278429762557274813830489917483324382238879895475572601624787678819324693983696233785092103479293885335990915781320830676068549693828752605945506990183) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-1033829290906 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (-1692401827733899167811278429762557274813830489917483324382238879895475572601624787678819324693983696233785092103479293885335990915781320830676068549693828752605945506990183 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1324203095190684925067151050915005220153674529336216416341540545162402305307178207152764349941429539489400583422870128185331691127222044282166997583101253713670303217876992 rfl
  have hInt14 : (-1692401827733899167811278429762557274813830489917483324382238879895475572601624787678819324693983696233785092103479293885335990915781320830676068549693828752605945506990183 : Int) * 1099511627776 < ((-1033829290906 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 475722196956308611733924753450219435749629193368981989936228737990556030374566975033721261738506407274047789215386016817234120898039278106592566934274746286329696782123007 rfl
  have hBridge15 : (rdn (-q11EdgeS005G032082P02AtanPositive.hi)) = N3.frac (-1033829290906) 1099511627776 := root129_rdn_cert (-1033829290906 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G032082P02AtanPositive.lo) = N3.frac (-1692401827732262145283684016183964305788823179460214609338057602467169816703508573126164124831207098450379640800512984338161035694426372240368886434218743138105236264417177) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (1692401827732262145283684016183964305788823179460214609338057602467169816703508573126164124831207098450379640800512984338161035694426372240368886434218743138105236264417177) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-1033829290904 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (-1692401827732262145283684016183964305788823179460214609338057602467169816703508573126164124831207098450379640800512984338161035694426372240368886434218743138105236264417177 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1324203107065006939588987926984316135421682575898674112483280067377315844434611488958387598132854835442339358286438460874655799903407065543094016638361302521604168795291647 rfl
  have hInt19 : (-1692401827732262145283684016183964305788823179460214609338057602467169816703508573126164124831207098450379640800512984338161035694426372240368886434218743138105236264417177 : Int) * 1099511627776 ≤ (-1033829290904 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 475722185081986597212087877380908520481621146806524293794489215775642491247133693228098013547081111321109014351817684127910012121854256845665547879014697478395831204708352 rfl
  have hBridge20 : (rup (-q11EdgeS005G032082P02AtanPositive.lo)) = N3.frac (-1033829290904) 1099511627776 := root129_rup_cert (-1033829290904 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G032082P02AtanValue.lo = N3.frac (-516914645453) (549755813888) := by simp only [q11EdgeS005G032082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G032082P02AtanValue.hi = N3.frac (-129228661363) (137438953472) := by simp only [q11EdgeS005G032082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1033829290906 : Int) * 549755813888 = (-516914645453 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G032082P02AtanPositive.hi)) = q11EdgeS005G032082P02AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1033829290904 : Int) * 137438953472 = (-129228661363 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G032082P02AtanPositive.lo)) = q11EdgeS005G032082P02AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G032082P02 : EV := ⟨⟨((417038303149 : Rat) / 1099511627776), ((26064893947 : Rat) / 68719476736)⟩, ⟨((-196915349461 : Rat) / 549755813888), ((-393830698921 : Rat) / 1099511627776)⟩, ⟨((-516914645453 : Rat) / 549755813888), ((-129228661363 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS005G032082P02AtU_exact : edge q11EdgeS005G032082P02U q11EdgeS005G032082Y = q11EdgeS005G032082P02 := by
  refine q11Edge082_exact q11EdgeS005G032082P02U q11EdgeS005G032082Y q11EdgeS005G032082P02LogArgument q11EdgeS005G032082P02AtanArgument q11EdgeS005G032082P02LogValue q11EdgeS005G032082P02AtanValue q11EdgeS005G032082P02
    q11EdgeS005G032082P02LogArgument_exact q11EdgeS005G032082P02AtanArgument_exact q11EdgeS005G032082P02LogValue_exact q11EdgeS005G032082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082P02U = N3.frac (-3370053874402108058819) (5969507650572297845000) := by simp only [q11EdgeS005G032082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-3370053874402108058819 : Int) * 1 < (0 : Int) * 5969507650572297845000 := by decide +kernel
  have hBridge19 : q11EdgeS005G032082P02U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (5213543799626461 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 5213543799626461 ≤ (2148396174000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G032082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G032082P02LogValue.lo = N3.frac (-196915349461) (274877906944) := by simp only [q11EdgeS005G032082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G032082P02LogValue.hi = N3.frac (-393830698921) (549755813888) := by simp only [q11EdgeS005G032082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-196915349461 : Int) * (549755813888 : Int) = (-196915349461 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P02LogValue.lo) = N3.frac (-196915349461) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-393830698921 : Int) * (1099511627776 : Int) = (-393830698921 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P02LogValue.hi) = N3.frac (-393830698921) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G032082P02AtanValue.lo = N3.frac (-516914645453) (549755813888) := by simp only [q11EdgeS005G032082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G032082P02AtanValue.hi = N3.frac (-129228661363) (137438953472) := by simp only [q11EdgeS005G032082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-393830698921 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1493342326697 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P02LogValue.hi) - (1 : Rat)) = N3.frac (-1493342326697) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (504887928761694817040665149440000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-3370053874402108058819 : Int) * (-1493342326697 : Int) * (504887928761694817040665149440000 : Int) = (387126468761067958332183045383911 : Int) * 5969507650572297845000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G032082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P02LogValue.hi) - (1 : Rat))) = N3.frac (387126468761067958332183045383911) (504887928761694817040665149440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (5213543799626461 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (22392000115659227011219456 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (2148396174000000 : Int) * (-516914645453 : Int) * (22392000115659227011219456 : Int) = (-8676073801373372631421875 : Int) * 5213543799626461 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G032082Y * q11EdgeS005G032082P02AtanValue.lo) = N3.frac (-8676073801373372631421875) (22392000115659227011219456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (504887928761694817040665149440000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (22392000115659227011219456 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (6563543073902032621528646942720000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((387126468761067958332183045383911 : Int) * 22392000115659227011219456 + (-8676073801373372631421875 : Int) * 504887928761694817040665149440000) * (6563543073902032621528646942720000 : Int) = (2489513341235320472595999589990843 : Int) * 504887928761694817040665149440000 * 22392000115659227011219456 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G032082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G032082Y * q11EdgeS005G032082P02AtanValue.lo)) = N3.frac (2489513341235320472595999589990843) (6563543073902032621528646942720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-196915349461 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-746671163349 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P02LogValue.lo) - (1 : Rat)) = N3.frac (-746671163349) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (3281771536951016310764323471360000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-3370053874402108058819 : Int) * (-746671163349 : Int) * (3281771536951016310764323471360000 : Int) = (2516322046948626756096390849024831 : Int) * 5969507650572297845000 * 549755813888 := by decide +kernel
  have hBridge67 : (q11EdgeS005G032082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P02LogValue.lo) - (1 : Rat))) = N3.frac (2516322046948626756096390849024831) (3281771536951016310764323471360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (5213543799626461 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (5598000028914806752804864 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (2148396174000000 : Int) * (-129228661363 : Int) * (5598000028914806752804864 : Int) = (-2169018450339147071578125 : Int) * 5213543799626461 * 137438953472 := by decide +kernel
  have hBridge72 : (q11EdgeS005G032082Y * q11EdgeS005G032082P02AtanValue.hi) = N3.frac (-2169018450339147071578125) (5598000028914806752804864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (3281771536951016310764323471360000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (5598000028914806752804864 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (3281771536951016310764323471360000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((2516322046948626756096390849024831 : Int) * 5598000028914806752804864 + (-2169018450339147071578125 : Int) * 3281771536951016310764323471360000) * (3281771536951016310764323471360000 : Int) = (1244756670621805176854430849024831 : Int) * 3281771536951016310764323471360000 * 5598000028914806752804864 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G032082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G032082Y * q11EdgeS005G032082P02AtanValue.hi)) = N3.frac (1244756670621805176854430849024831) (3281771536951016310764323471360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (6563543073902032621528646942720000 : Nat) := by decide +kernel
  have hInt79 : (417038303149 : Int) * 6563543073902032621528646942720000 ≤ (2489513341235320472595999589990843 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (2489513341235320472595999589990843 : Int) * 1099511627776 < ((417038303149 : Int)+1) * 6563543073902032621528646942720000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G032082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G032082Y * q11EdgeS005G032082P02AtanValue.lo))) = N3.frac (417038303149) 1099511627776 := root129_rdn_cert (417038303149 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (3281771536951016310764323471360000 : Nat) := by decide +kernel
  have hInt83 : ((417038303152 : Int)-1) * 3281771536951016310764323471360000 < (1244756670621805176854430849024831 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (1244756670621805176854430849024831 : Int) * 1099511627776 ≤ (417038303152 : Int) * 3281771536951016310764323471360000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G032082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G032082Y * q11EdgeS005G032082P02AtanValue.hi))) = N3.frac (417038303152) 1099511627776 := root129_rup_cert (417038303152 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G032082P02.g.lo = N3.frac (417038303149) (1099511627776) := by simp only [q11EdgeS005G032082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (417038303149 : Int) * 1099511627776 = (417038303149 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G032082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G032082Y * q11EdgeS005G032082P02AtanValue.lo))) = q11EdgeS005G032082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G032082P02.g.hi = N3.frac (26064893947) (68719476736) := by simp only [q11EdgeS005G032082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (417038303152 : Int) * 68719476736 = (26064893947 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G032082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G032082Y * q11EdgeS005G032082P02AtanValue.hi))) = q11EdgeS005G032082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G032082P02.l.lo = N3.frac (-196915349461) (549755813888) := by simp only [q11EdgeS005G032082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-196915349461 : Int) * 549755813888 = (-196915349461 : Int) * 549755813888 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P02LogValue.lo) = q11EdgeS005G032082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G032082P02.l.hi = N3.frac (-393830698921) (1099511627776) := by simp only [q11EdgeS005G032082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-393830698921 : Int) * 1099511627776 = (-393830698921 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P02LogValue.hi) = q11EdgeS005G032082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G032082P02.a.lo = N3.frac (-516914645453) (549755813888) := by simp only [q11EdgeS005G032082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-516914645453 : Int) * 549755813888 = (-516914645453 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G032082P02AtanValue.lo = q11EdgeS005G032082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G032082P02.a.hi = N3.frac (-129228661363) (137438953472) := by simp only [q11EdgeS005G032082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-129228661363 : Int) * 137438953472 = (-129228661363 : Int) * 137438953472 := by decide +kernel
  have hBridge115 : q11EdgeS005G032082P02AtanValue.hi = q11EdgeS005G032082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G032082P02_exact : edge (q11EdgeS005G032082X - pinnedEdge 2) q11EdgeS005G032082Y = q11EdgeS005G032082P02 := by
  rw [q11EdgeS005G032082P02U_exact]
  exact q11EdgeS005G032082P02AtU_exact

end Li2Lean.P0.Q11Data
end
