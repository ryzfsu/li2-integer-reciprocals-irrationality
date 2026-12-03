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

def q11EdgeS005G032082P06U : Rat := ((-6354807699688256981319 : Rat) / 5969507650572297845000)
def q11EdgeS005G032082P06LogArgument : Rat := ((46434755914090393554819558422296342314979761 : Rat) / 35635021590241195227939553323391644025000000)
def q11EdgeS005G032082P06AtanArgument : Rat := ((-2118269233229418993773 : Rat) / 819971206410000000000)
theorem q11EdgeS005G032082P06U_exact : q11EdgeS005G032082X - pinnedEdge 6 = q11EdgeS005G032082P06U := by
  have hBridge1 : q11EdgeS005G032082X = N3.frac (-385300049115959136319) (5969507650572297845000) := by simp only [q11EdgeS005G032082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-385300049115959136319 : Int) * 32 - (32 : Int) * 5969507650572297845000) * (5969507650572297845000 : Int) = (-6354807699688256981319 : Int) * 5969507650572297845000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G032082X - pinnedEdge 6) = N3.frac (-6354807699688256981319) (5969507650572297845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G032082P06U = N3.frac (-6354807699688256981319) (5969507650572297845000) := by simp only [q11EdgeS005G032082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-6354807699688256981319 : Int) * 5969507650572297845000 = (-6354807699688256981319 : Int) * 5969507650572297845000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G032082X - pinnedEdge 6) = q11EdgeS005G032082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G032082P06LogArgument_exact : q11EdgeS005G032082P06U ^ 2 + q11EdgeS005G032082Y ^ 2 = q11EdgeS005G032082P06LogArgument := by
  have hBridge1 : q11EdgeS005G032082P06U = N3.frac (-6354807699688256981319) (5969507650572297845000) := by simp only [q11EdgeS005G032082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (35635021590241195227939553323391644025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-6354807699688256981319 : Int) * (-6354807699688256981319 : Int) * (35635021590241195227939553323391644025000000 : Int) = (40383580900017156129026658422296342314979761 : Int) * 5969507650572297845000 * 5969507650572297845000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082P06U * q11EdgeS005G032082P06U) = N3.frac (40383580900017156129026658422296342314979761) (35635021590241195227939553323391644025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P06U ^ 2) = (q11EdgeS005G032082P06U * q11EdgeS005G032082P06U) := pow_two q11EdgeS005G032082P06U
  have hBridge8 : (q11EdgeS005G032082P06U ^ 2) = N3.frac (40383580900017156129026658422296342314979761) (35635021590241195227939553323391644025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((40383580900017156129026658422296342314979761 : Int) * 27181038950623516125123131384521 + (4615606120457838276000000000000 : Int) * 35635021590241195227939553323391644025000000) * (35635021590241195227939553323391644025000000 : Int) = (46434755914090393554819558422296342314979761 : Int) * 35635021590241195227939553323391644025000000 * 27181038950623516125123131384521 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G032082P06U ^ 2) + (q11EdgeS005G032082Y ^ 2)) = N3.frac (46434755914090393554819558422296342314979761) (35635021590241195227939553323391644025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G032082P06LogArgument = N3.frac (46434755914090393554819558422296342314979761) (35635021590241195227939553323391644025000000) := by simp only [q11EdgeS005G032082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (35635021590241195227939553323391644025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (35635021590241195227939553323391644025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (46434755914090393554819558422296342314979761 : Int) * 35635021590241195227939553323391644025000000 = (46434755914090393554819558422296342314979761 : Int) * 35635021590241195227939553323391644025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G032082P06U ^ 2) + (q11EdgeS005G032082Y ^ 2)) = q11EdgeS005G032082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G032082P06AtanArgument_exact : q11EdgeS005G032082P06U / q11EdgeS005G032082Y = q11EdgeS005G032082P06AtanArgument := by
  have hBridge1 : q11EdgeS005G032082P06U = N3.frac (-6354807699688256981319) (5969507650572297845000) := by simp only [q11EdgeS005G032082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082Y = N3.frac (2148396174000000) (5213543799626461) := by simp only [q11EdgeS005G032082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5213543799626461 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (819971206410000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2148396174000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-6354807699688256981319 : Int) * 5213543799626461 * (819971206410000000000 : Int) = (-2118269233229418993773 : Int) * 5969507650572297845000 * (2148396174000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082P06U / q11EdgeS005G032082Y) = N3.frac (-2118269233229418993773) (819971206410000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G032082P06AtanArgument = N3.frac (-2118269233229418993773) (819971206410000000000) := by simp only [q11EdgeS005G032082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (819971206410000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (819971206410000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-2118269233229418993773 : Int) * 819971206410000000000 = (-2118269233229418993773 : Int) * 819971206410000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G032082P06U / q11EdgeS005G032082Y) = q11EdgeS005G032082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G032082P06LogK : Int := 0
def q11EdgeS005G032082P06LogDown : Rat := ((1432735319977 : Rat) / 1099511627776)
def q11EdgeS005G032082P06LogUp : Rat := ((716367659989 : Rat) / 549755813888)
def q11EdgeS005G032082P06LogY : Rat := ((333223692201 : Rat) / 2532246947753)
theorem q11EdgeS005G032082P06LogK_exact : logRed q11EdgeS005G032082P06LogArgument = q11EdgeS005G032082P06LogK := by
  have hBridge1 : q11EdgeS005G032082P06LogArgument = N3.frac (46434755914090393554819558422296342314979761) (35635021590241195227939553323391644025000000) := by simp only [q11EdgeS005G032082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (35635021590241195227939553323391644025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (5229677530441632741601639703919302905661841 : Int) * 46434755914090393554819558422296342314979761 + (-6814610705945600032956216663448807625324729 : Int) * 35635021590241195227939553323391644025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G032082P06LogArgument.num = (46434755914090393554819558422296342314979761 : Int) ∧ q11EdgeS005G032082P06LogArgument.den = (35635021590241195227939553323391644025000000 : Nat) := N3.canonical hInt2 (5229677530441632741601639703919302905661841) (-6814610705945600032956216663448807625324729) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 46434755914090393554819558422296342314979761 := by decide +kernel
  have hInt6 : (46434755914090393554819558422296342314979761 : Nat) < 2 ^ (145 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 46434755914090393554819558422296342314979761 = 145 := N3.log2 hInt5 hInt6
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
  have hInt21 : (46434755914090393554819558422296342314979761 : Int) * 1 * (71270043180482390455879106646783288050000000 : Int) = (46434755914090393554819558422296342314979761 : Int) * 35635021590241195227939553323391644025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G032082P06LogArgument / pow2z (1 : Int)) = N3.frac (46434755914090393554819558422296342314979761) (71270043180482390455879106646783288050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (46434755914090393554819558422296342314979761 : Int) * 3 ≤ (4 : Int) * 71270043180482390455879106646783288050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G032082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (71270043180482390455879106646783288050000000 : Int) := by decide +kernel
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : (46434755914090393554819558422296342314979761 : Int) * 3 < (2 : Int) * 71270043180482390455879106646783288050000000 := by decide +kernel
  have hBridge46 : (q11EdgeS005G032082P06LogArgument / pow2z (1 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G032082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G032082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 46434755914090393554819558422296342314979761 : Int) - (Nat.log2 35635021590241195227939553323391644025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS005G032082P06LogArgument 1 he hBridge42 hBridge46
theorem q11EdgeS005G032082P06LogDown_exact : rdn (q11EdgeS005G032082P06LogArgument / pow2z q11EdgeS005G032082P06LogK) = q11EdgeS005G032082P06LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G032082P06LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G032082P06LogK]
  have hBridge8 : pow2z q11EdgeS005G032082P06LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082P06LogArgument = N3.frac (46434755914090393554819558422296342314979761) (35635021590241195227939553323391644025000000) := by simp only [q11EdgeS005G032082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (35635021590241195227939553323391644025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (35635021590241195227939553323391644025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (46434755914090393554819558422296342314979761 : Int) * 1 * (35635021590241195227939553323391644025000000 : Int) = (46434755914090393554819558422296342314979761 : Int) * 35635021590241195227939553323391644025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082P06LogArgument / pow2z q11EdgeS005G032082P06LogK) = N3.frac (46434755914090393554819558422296342314979761) (35635021590241195227939553323391644025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (35635021590241195227939553323391644025000000 : Nat) := by decide +kernel
  have hInt17 : (1432735319977 : Int) * 35635021590241195227939553323391644025000000 ≤ (46434755914090393554819558422296342314979761 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (46434755914090393554819558422296342314979761 : Int) * 1099511627776 < ((1432735319977 : Int)+1) * 35635021590241195227939553323391644025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G032082P06LogArgument / pow2z q11EdgeS005G032082P06LogK)) = N3.frac (1432735319977) 1099511627776 := root129_rdn_cert (1432735319977 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G032082P06LogDown = N3.frac (1432735319977) (1099511627776) := by simp only [q11EdgeS005G032082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1432735319977 : Int) * 1099511627776 = (1432735319977 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G032082P06LogArgument / pow2z q11EdgeS005G032082P06LogK)) = q11EdgeS005G032082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G032082P06LogUp_exact : rup (q11EdgeS005G032082P06LogArgument / pow2z q11EdgeS005G032082P06LogK) = q11EdgeS005G032082P06LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G032082P06LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G032082P06LogK]
  have hBridge8 : pow2z q11EdgeS005G032082P06LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082P06LogArgument = N3.frac (46434755914090393554819558422296342314979761) (35635021590241195227939553323391644025000000) := by simp only [q11EdgeS005G032082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (35635021590241195227939553323391644025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (35635021590241195227939553323391644025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (46434755914090393554819558422296342314979761 : Int) * 1 * (35635021590241195227939553323391644025000000 : Int) = (46434755914090393554819558422296342314979761 : Int) * 35635021590241195227939553323391644025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082P06LogArgument / pow2z q11EdgeS005G032082P06LogK) = N3.frac (46434755914090393554819558422296342314979761) (35635021590241195227939553323391644025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (35635021590241195227939553323391644025000000 : Nat) := by decide +kernel
  have hInt17 : ((1432735319978 : Int)-1) * 35635021590241195227939553323391644025000000 < (46434755914090393554819558422296342314979761 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (46434755914090393554819558422296342314979761 : Int) * 1099511627776 ≤ (1432735319978 : Int) * 35635021590241195227939553323391644025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G032082P06LogArgument / pow2z q11EdgeS005G032082P06LogK)) = N3.frac (1432735319978) 1099511627776 := root129_rup_cert (1432735319978 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G032082P06LogUp = N3.frac (716367659989) (549755813888) := by simp only [q11EdgeS005G032082P06LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1432735319978 : Int) * 549755813888 = (716367659989 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G032082P06LogArgument / pow2z q11EdgeS005G032082P06LogK)) = q11EdgeS005G032082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G032082P06LogY_exact : logCoordinate q11EdgeS005G032082P06LogDown = q11EdgeS005G032082P06LogY := by
  have hBridge1 : q11EdgeS005G032082P06LogDown = N3.frac (1432735319977) (1099511627776) := by simp only [q11EdgeS005G032082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1432735319977 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (333223692201 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G032082P06LogDown - (1 : Rat)) = N3.frac (333223692201) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1432735319977 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2532246947753 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G032082P06LogDown + (1 : Rat)) = N3.frac (2532246947753) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2532246947753 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2532246947753 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (333223692201 : Int) * 1099511627776 * (2532246947753 : Int) = (333223692201 : Int) * 1099511627776 * (2532246947753 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G032082P06LogDown - (1 : Rat)) / (q11EdgeS005G032082P06LogDown + (1 : Rat))) = N3.frac (333223692201) (2532246947753) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G032082P06LogDown = ((q11EdgeS005G032082P06LogDown - (1 : Rat)) / (q11EdgeS005G032082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G032082P06LogDown = N3.frac (333223692201) (2532246947753) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G032082P06LogY = N3.frac (333223692201) (2532246947753) := by simp only [q11EdgeS005G032082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2532246947753 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2532246947753 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (333223692201 : Int) * 2532246947753 = (333223692201 : Int) * 2532246947753 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G032082P06LogDown = q11EdgeS005G032082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G032082P06LogH0 : Rat := ((4198045322254928344061809560942634470152755586709867122101173482700980141107603613545298734661027286460369293718006199453976268 : Rat) / 4173700609763898347495084343579374644852529659915551215391484295823039619181361214189339177612625928551027681613333343161558865)
def q11EdgeS005G032082P06LogH1 : Rat := ((657739858153511592538960713867827728687441243123131431491039592823604458830427576443506818899923792609 : Rat) / 1952677107853639618252220817637444794820831647155822969093126996864449468697969282913767310327734597955)
def q11EdgeS005G032082P06LogH2 : Rat := ((20555987073124121989680727448615992350752292939232981445260428080751907047008 : Rat) / 101507251239282477691683002333298496231724625791131958281546971222488072975665)
def q11EdgeS005G032082P06LogH3 : Rat := ((458467837476852954288605223259192433045625778340375 : Rat) / 3166029451376284450723272326884002484512413561120237)
def q11EdgeS005G032082P06LogH4 : Rat := ((71534362909844832923258708 : Rat) / 634815185836034086463151891)
def q11EdgeS005G032082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G032082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G032082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G032082P06LogP1 : Rat := ((111038029044066788224401 : Rat) / 6412274604404384711749009)
def q11EdgeS005G032082P06LogP2 : Rat := ((12329443893991019619537675315672206638331808801 : Rat) / 41117265602289408450951588660831201097563812482081)
def q11EdgeS005G032082P06LogP3 : Rat := ((1369037149198166755254929633027680824993513983203612562938497414753201 : Rat) / 263655198024110331666709096969606483718765261795147943588433691486982007729)
def q11EdgeS005G032082P06LogP4 : Rat := ((152015186735072437041886068694771669387883804106567131550567888145812245831268139156421057601 : Rat) / 1690629530609211790694563478473978177334053374160885687526516880402120752119453924600664337946090561)
def q11EdgeS005G032082P06LogP5 : Rat := ((16879466719828209622104828676731179227832469653512742990066908849528213674775686735085507566253415707879097334722001 : Rat) / 10840780804581554149337881411894479597019557558222210949068790378761141868003535621271010850941885528703968004190476216004049)
def q11EdgeS005G032082P06LogP6 : Rat := ((1874262715884643500320849328879931970788038440438418397643209660133948044139427376953361718364130297554942945996495104120365778011739746401 : Rat) / 69514063445132832539445022032924310355707301334682357170458118230276289499426162151613579089500425443372144091072323262445624648283471329767815737441)
theorem q11EdgeS005G032082P06LogH6_exact : hsum (q11EdgeS005G032082P06LogY ^ 2) 6 0 = q11EdgeS005G032082P06LogH6 := by
  have hBridge1 : q11EdgeS005G032082P06LogY = N3.frac (333223692201) (2532246947753) := by simp only [q11EdgeS005G032082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2532246947753 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2532246947753 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6412274604404384711749009 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (333223692201 : Int) * (333223692201 : Int) * (6412274604404384711749009 : Int) = (111038029044066788224401 : Int) * 2532246947753 * 2532246947753 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082P06LogY * q11EdgeS005G032082P06LogY) = N3.frac (111038029044066788224401) (6412274604404384711749009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P06LogY ^ 2) = (q11EdgeS005G032082P06LogY * q11EdgeS005G032082P06LogY) := pow_two q11EdgeS005G032082P06LogY
  have hBridge8 : (q11EdgeS005G032082P06LogY ^ 2) = N3.frac (111038029044066788224401) (6412274604404384711749009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082P06LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G032082P06LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G032082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G032082P06LogH5_exact : hsum (q11EdgeS005G032082P06LogY ^ 2) 5 1 = q11EdgeS005G032082P06LogH5 := by
  have hBridge1 : q11EdgeS005G032082P06LogY = N3.frac (333223692201) (2532246947753) := by simp only [q11EdgeS005G032082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2532246947753 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2532246947753 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6412274604404384711749009 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (333223692201 : Int) * (333223692201 : Int) * (6412274604404384711749009 : Int) = (111038029044066788224401 : Int) * 2532246947753 * 2532246947753 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082P06LogY * q11EdgeS005G032082P06LogY) = N3.frac (111038029044066788224401) (6412274604404384711749009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P06LogY ^ 2) = (q11EdgeS005G032082P06LogY * q11EdgeS005G032082P06LogY) := pow_two q11EdgeS005G032082P06LogY
  have hBridge8 : (q11EdgeS005G032082P06LogY ^ 2) = N3.frac (111038029044066788224401) (6412274604404384711749009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082P06LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G032082P06LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G032082P06LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G032082P06LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6412274604404384711749009 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (111038029044066788224401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6412274604404384711749009 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G032082P06LogY ^ 2) * q11EdgeS005G032082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G032082P06LogY ^ 2) * q11EdgeS005G032082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G032082P06LogY ^ 2) * q11EdgeS005G032082P06LogH6)) = q11EdgeS005G032082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G032082P06LogY ^ 2) 5 0 q11EdgeS005G032082P06LogH6 q11EdgeS005G032082P06LogH5 q11EdgeS005G032082P06LogH6_exact hBridge32
theorem q11EdgeS005G032082P06LogH4_exact : hsum (q11EdgeS005G032082P06LogY ^ 2) 4 2 = q11EdgeS005G032082P06LogH4 := by
  have hBridge1 : q11EdgeS005G032082P06LogY = N3.frac (333223692201) (2532246947753) := by simp only [q11EdgeS005G032082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2532246947753 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2532246947753 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6412274604404384711749009 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (333223692201 : Int) * (333223692201 : Int) * (6412274604404384711749009 : Int) = (111038029044066788224401 : Int) * 2532246947753 * 2532246947753 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082P06LogY * q11EdgeS005G032082P06LogY) = N3.frac (111038029044066788224401) (6412274604404384711749009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P06LogY ^ 2) = (q11EdgeS005G032082P06LogY * q11EdgeS005G032082P06LogY) := pow_two q11EdgeS005G032082P06LogY
  have hBridge8 : (q11EdgeS005G032082P06LogY ^ 2) = N3.frac (111038029044066788224401) (6412274604404384711749009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082P06LogH4 = N3.frac (71534362909844832923258708) (634815185836034086463151891) := by simp only [q11EdgeS005G032082P06LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G032082P06LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G032082P06LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6412274604404384711749009 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (70535020648448231829239099 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (111038029044066788224401 : Int) * (1 : Int) * (70535020648448231829239099 : Int) = (111038029044066788224401 : Int) * 6412274604404384711749009 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G032082P06LogY ^ 2) * q11EdgeS005G032082P06LogH5) = N3.frac (111038029044066788224401) (70535020648448231829239099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (70535020648448231829239099 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (634815185836034086463151891 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 70535020648448231829239099 + (111038029044066788224401 : Int) * 9) * (634815185836034086463151891 : Int) = (71534362909844832923258708 : Int) * 9 * 70535020648448231829239099 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G032082P06LogY ^ 2) * q11EdgeS005G032082P06LogH5)) = N3.frac (71534362909844832923258708) (634815185836034086463151891) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (634815185836034086463151891 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (634815185836034086463151891 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (71534362909844832923258708 : Int) * 634815185836034086463151891 = (71534362909844832923258708 : Int) * 634815185836034086463151891 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G032082P06LogY ^ 2) * q11EdgeS005G032082P06LogH5)) = q11EdgeS005G032082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G032082P06LogY ^ 2) 4 1 q11EdgeS005G032082P06LogH5 q11EdgeS005G032082P06LogH4 q11EdgeS005G032082P06LogH5_exact hBridge32
theorem q11EdgeS005G032082P06LogH3_exact : hsum (q11EdgeS005G032082P06LogY ^ 2) 3 3 = q11EdgeS005G032082P06LogH3 := by
  have hBridge1 : q11EdgeS005G032082P06LogY = N3.frac (333223692201) (2532246947753) := by simp only [q11EdgeS005G032082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2532246947753 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2532246947753 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6412274604404384711749009 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (333223692201 : Int) * (333223692201 : Int) * (6412274604404384711749009 : Int) = (111038029044066788224401 : Int) * 2532246947753 * 2532246947753 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082P06LogY * q11EdgeS005G032082P06LogY) = N3.frac (111038029044066788224401) (6412274604404384711749009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P06LogY ^ 2) = (q11EdgeS005G032082P06LogY * q11EdgeS005G032082P06LogY) := pow_two q11EdgeS005G032082P06LogY
  have hBridge8 : (q11EdgeS005G032082P06LogY ^ 2) = N3.frac (111038029044066788224401) (6412274604404384711749009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082P06LogH3 = N3.frac (458467837476852954288605223259192433045625778340375) (3166029451376284450723272326884002484512413561120237) := by simp only [q11EdgeS005G032082P06LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G032082P06LogH4 = N3.frac (71534362909844832923258708) (634815185836034086463151891) := by simp only [q11EdgeS005G032082P06LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6412274604404384711749009 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (634815185836034086463151891 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (452289921625183492960467475269143212073201937302891 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (111038029044066788224401 : Int) * (71534362909844832923258708 : Int) * (452289921625183492960467475269143212073201937302891 : Int) = (882559407381351618305392570007031567489120148212 : Int) * 6412274604404384711749009 * 634815185836034086463151891 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G032082P06LogY ^ 2) * q11EdgeS005G032082P06LogH4) = N3.frac (882559407381351618305392570007031567489120148212) (452289921625183492960467475269143212073201937302891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (452289921625183492960467475269143212073201937302891 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3166029451376284450723272326884002484512413561120237 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 452289921625183492960467475269143212073201937302891 + (882559407381351618305392570007031567489120148212 : Int) * 7) * (3166029451376284450723272326884002484512413561120237 : Int) = (458467837476852954288605223259192433045625778340375 : Int) * 7 * 452289921625183492960467475269143212073201937302891 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G032082P06LogY ^ 2) * q11EdgeS005G032082P06LogH4)) = N3.frac (458467837476852954288605223259192433045625778340375) (3166029451376284450723272326884002484512413561120237) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3166029451376284450723272326884002484512413561120237 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3166029451376284450723272326884002484512413561120237 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (458467837476852954288605223259192433045625778340375 : Int) * 3166029451376284450723272326884002484512413561120237 = (458467837476852954288605223259192433045625778340375 : Int) * 3166029451376284450723272326884002484512413561120237 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G032082P06LogY ^ 2) * q11EdgeS005G032082P06LogH4)) = q11EdgeS005G032082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G032082P06LogY ^ 2) 3 2 q11EdgeS005G032082P06LogH4 q11EdgeS005G032082P06LogH3 q11EdgeS005G032082P06LogH4_exact hBridge32
theorem q11EdgeS005G032082P06LogH2_exact : hsum (q11EdgeS005G032082P06LogY ^ 2) 2 4 = q11EdgeS005G032082P06LogH2 := by
  have hBridge1 : q11EdgeS005G032082P06LogY = N3.frac (333223692201) (2532246947753) := by simp only [q11EdgeS005G032082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2532246947753 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2532246947753 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6412274604404384711749009 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (333223692201 : Int) * (333223692201 : Int) * (6412274604404384711749009 : Int) = (111038029044066788224401 : Int) * 2532246947753 * 2532246947753 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082P06LogY * q11EdgeS005G032082P06LogY) = N3.frac (111038029044066788224401) (6412274604404384711749009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P06LogY ^ 2) = (q11EdgeS005G032082P06LogY * q11EdgeS005G032082P06LogY) := pow_two q11EdgeS005G032082P06LogY
  have hBridge8 : (q11EdgeS005G032082P06LogY ^ 2) = N3.frac (111038029044066788224401) (6412274604404384711749009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082P06LogH2 = N3.frac (20555987073124121989680727448615992350752292939232981445260428080751907047008) (101507251239282477691683002333298496231724625791131958281546971222488072975665) := by simp only [q11EdgeS005G032082P06LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G032082P06LogH3 = N3.frac (458467837476852954288605223259192433045625778340375) (3166029451376284450723272326884002484512413561120237) := by simp only [q11EdgeS005G032082P06LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6412274604404384711749009 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3166029451376284450723272326884002484512413561120237 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (20301450247856495538336600466659699246344925158226391656309394244497614595133 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (111038029044066788224401 : Int) * (458467837476852954288605223259192433045625778340375 : Int) * (20301450247856495538336600466659699246344925158226391656309394244497614595133 : Int) = (50907365053525290268825396391258620881473556201317957790206767250858490375 : Int) * 6412274604404384711749009 * 3166029451376284450723272326884002484512413561120237 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G032082P06LogY ^ 2) * q11EdgeS005G032082P06LogH3) = N3.frac (50907365053525290268825396391258620881473556201317957790206767250858490375) (20301450247856495538336600466659699246344925158226391656309394244497614595133) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (20301450247856495538336600466659699246344925158226391656309394244497614595133 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (101507251239282477691683002333298496231724625791131958281546971222488072975665 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 20301450247856495538336600466659699246344925158226391656309394244497614595133 + (50907365053525290268825396391258620881473556201317957790206767250858490375 : Int) * 5) * (101507251239282477691683002333298496231724625791131958281546971222488072975665 : Int) = (20555987073124121989680727448615992350752292939232981445260428080751907047008 : Int) * 5 * 20301450247856495538336600466659699246344925158226391656309394244497614595133 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G032082P06LogY ^ 2) * q11EdgeS005G032082P06LogH3)) = N3.frac (20555987073124121989680727448615992350752292939232981445260428080751907047008) (101507251239282477691683002333298496231724625791131958281546971222488072975665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (101507251239282477691683002333298496231724625791131958281546971222488072975665 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (101507251239282477691683002333298496231724625791131958281546971222488072975665 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (20555987073124121989680727448615992350752292939232981445260428080751907047008 : Int) * 101507251239282477691683002333298496231724625791131958281546971222488072975665 = (20555987073124121989680727448615992350752292939232981445260428080751907047008 : Int) * 101507251239282477691683002333298496231724625791131958281546971222488072975665 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G032082P06LogY ^ 2) * q11EdgeS005G032082P06LogH3)) = q11EdgeS005G032082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G032082P06LogY ^ 2) 2 3 q11EdgeS005G032082P06LogH3 q11EdgeS005G032082P06LogH2 q11EdgeS005G032082P06LogH3_exact hBridge32
theorem q11EdgeS005G032082P06LogH1_exact : hsum (q11EdgeS005G032082P06LogY ^ 2) 1 5 = q11EdgeS005G032082P06LogH1 := by
  have hBridge1 : q11EdgeS005G032082P06LogY = N3.frac (333223692201) (2532246947753) := by simp only [q11EdgeS005G032082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2532246947753 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2532246947753 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6412274604404384711749009 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (333223692201 : Int) * (333223692201 : Int) * (6412274604404384711749009 : Int) = (111038029044066788224401 : Int) * 2532246947753 * 2532246947753 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082P06LogY * q11EdgeS005G032082P06LogY) = N3.frac (111038029044066788224401) (6412274604404384711749009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P06LogY ^ 2) = (q11EdgeS005G032082P06LogY * q11EdgeS005G032082P06LogY) := pow_two q11EdgeS005G032082P06LogY
  have hBridge8 : (q11EdgeS005G032082P06LogY ^ 2) = N3.frac (111038029044066788224401) (6412274604404384711749009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082P06LogH1 = N3.frac (657739858153511592538960713867827728687441243123131431491039592823604458830427576443506818899923792609) (1952677107853639618252220817637444794820831647155822969093126996864449468697969282913767310327734597955) := by simp only [q11EdgeS005G032082P06LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G032082P06LogH2 = N3.frac (20555987073124121989680727448615992350752292939232981445260428080751907047008) (101507251239282477691683002333298496231724625791131958281546971222488072975665) := by simp only [q11EdgeS005G032082P06LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6412274604404384711749009 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (101507251239282477691683002333298496231724625791131958281546971222488072975665 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (650892369284546539417406939212481598273610549051940989697708998954816489565989760971255770109244865985 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (111038029044066788224401 : Int) * (20555987073124121989680727448615992350752292939232981445260428080751907047008 : Int) * (650892369284546539417406939212481598273610549051940989697708998954816489565989760971255770109244865985 : Int) = (2282496289655017707184591551782043471276898023730147264443531289595989754812605157417016263559642208 : Int) * 6412274604404384711749009 * 101507251239282477691683002333298496231724625791131958281546971222488072975665 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G032082P06LogY ^ 2) * q11EdgeS005G032082P06LogH2) = N3.frac (2282496289655017707184591551782043471276898023730147264443531289595989754812605157417016263559642208) (650892369284546539417406939212481598273610549051940989697708998954816489565989760971255770109244865985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (650892369284546539417406939212481598273610549051940989697708998954816489565989760971255770109244865985 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1952677107853639618252220817637444794820831647155822969093126996864449468697969282913767310327734597955 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 650892369284546539417406939212481598273610549051940989697708998954816489565989760971255770109244865985 + (2282496289655017707184591551782043471276898023730147264443531289595989754812605157417016263559642208 : Int) * 3) * (1952677107853639618252220817637444794820831647155822969093126996864449468697969282913767310327734597955 : Int) = (657739858153511592538960713867827728687441243123131431491039592823604458830427576443506818899923792609 : Int) * 3 * 650892369284546539417406939212481598273610549051940989697708998954816489565989760971255770109244865985 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G032082P06LogY ^ 2) * q11EdgeS005G032082P06LogH2)) = N3.frac (657739858153511592538960713867827728687441243123131431491039592823604458830427576443506818899923792609) (1952677107853639618252220817637444794820831647155822969093126996864449468697969282913767310327734597955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1952677107853639618252220817637444794820831647155822969093126996864449468697969282913767310327734597955 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1952677107853639618252220817637444794820831647155822969093126996864449468697969282913767310327734597955 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (657739858153511592538960713867827728687441243123131431491039592823604458830427576443506818899923792609 : Int) * 1952677107853639618252220817637444794820831647155822969093126996864449468697969282913767310327734597955 = (657739858153511592538960713867827728687441243123131431491039592823604458830427576443506818899923792609 : Int) * 1952677107853639618252220817637444794820831647155822969093126996864449468697969282913767310327734597955 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G032082P06LogY ^ 2) * q11EdgeS005G032082P06LogH2)) = q11EdgeS005G032082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G032082P06LogY ^ 2) 1 4 q11EdgeS005G032082P06LogH2 q11EdgeS005G032082P06LogH1 q11EdgeS005G032082P06LogH2_exact hBridge32
theorem q11EdgeS005G032082P06LogH0_exact : hsum (q11EdgeS005G032082P06LogY ^ 2) 0 6 = q11EdgeS005G032082P06LogH0 := by
  have hBridge1 : q11EdgeS005G032082P06LogY = N3.frac (333223692201) (2532246947753) := by simp only [q11EdgeS005G032082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2532246947753 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2532246947753 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6412274604404384711749009 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (333223692201 : Int) * (333223692201 : Int) * (6412274604404384711749009 : Int) = (111038029044066788224401 : Int) * 2532246947753 * 2532246947753 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082P06LogY * q11EdgeS005G032082P06LogY) = N3.frac (111038029044066788224401) (6412274604404384711749009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P06LogY ^ 2) = (q11EdgeS005G032082P06LogY * q11EdgeS005G032082P06LogY) := pow_two q11EdgeS005G032082P06LogY
  have hBridge8 : (q11EdgeS005G032082P06LogY ^ 2) = N3.frac (111038029044066788224401) (6412274604404384711749009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082P06LogH0 = N3.frac (4198045322254928344061809560942634470152755586709867122101173482700980141107603613545298734661027286460369293718006199453976268) (4173700609763898347495084343579374644852529659915551215391484295823039619181361214189339177612625928551027681613333343161558865) := by simp only [q11EdgeS005G032082P06LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G032082P06LogH1 = N3.frac (657739858153511592538960713867827728687441243123131431491039592823604458830427576443506818899923792609) (1952677107853639618252220817637444794820831647155822969093126996864449468697969282913767310327734597955) := by simp only [q11EdgeS005G032082P06LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6412274604404384711749009 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1952677107853639618252220817637444794820831647155822969093126996864449468697969282913767310327734597955 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4173700609763898347495084343579374644852529659915551215391484295823039619181361214189339177612625928551027681613333343161558865 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (111038029044066788224401 : Int) * (657739858153511592538960713867827728687441243123131431491039592823604458830427576443506818899923792609 : Int) * (4173700609763898347495084343579374644852529659915551215391484295823039619181361214189339177612625928551027681613333343161558865 : Int) = (24344712491029996566725217363259825300225926794315906709689186877940521926242399355959557048401357909341612104672856292417403 : Int) * 6412274604404384711749009 * 1952677107853639618252220817637444794820831647155822969093126996864449468697969282913767310327734597955 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G032082P06LogY ^ 2) * q11EdgeS005G032082P06LogH1) = N3.frac (24344712491029996566725217363259825300225926794315906709689186877940521926242399355959557048401357909341612104672856292417403) (4173700609763898347495084343579374644852529659915551215391484295823039619181361214189339177612625928551027681613333343161558865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4173700609763898347495084343579374644852529659915551215391484295823039619181361214189339177612625928551027681613333343161558865 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (4173700609763898347495084343579374644852529659915551215391484295823039619181361214189339177612625928551027681613333343161558865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4173700609763898347495084343579374644852529659915551215391484295823039619181361214189339177612625928551027681613333343161558865 + (24344712491029996566725217363259825300225926794315906709689186877940521926242399355959557048401357909341612104672856292417403 : Int) * 1) * (4173700609763898347495084343579374644852529659915551215391484295823039619181361214189339177612625928551027681613333343161558865 : Int) = (4198045322254928344061809560942634470152755586709867122101173482700980141107603613545298734661027286460369293718006199453976268 : Int) * 1 * 4173700609763898347495084343579374644852529659915551215391484295823039619181361214189339177612625928551027681613333343161558865 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G032082P06LogY ^ 2) * q11EdgeS005G032082P06LogH1)) = N3.frac (4198045322254928344061809560942634470152755586709867122101173482700980141107603613545298734661027286460369293718006199453976268) (4173700609763898347495084343579374644852529659915551215391484295823039619181361214189339177612625928551027681613333343161558865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4173700609763898347495084343579374644852529659915551215391484295823039619181361214189339177612625928551027681613333343161558865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4173700609763898347495084343579374644852529659915551215391484295823039619181361214189339177612625928551027681613333343161558865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4198045322254928344061809560942634470152755586709867122101173482700980141107603613545298734661027286460369293718006199453976268 : Int) * 4173700609763898347495084343579374644852529659915551215391484295823039619181361214189339177612625928551027681613333343161558865 = (4198045322254928344061809560942634470152755586709867122101173482700980141107603613545298734661027286460369293718006199453976268 : Int) * 4173700609763898347495084343579374644852529659915551215391484295823039619181361214189339177612625928551027681613333343161558865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G032082P06LogY ^ 2) * q11EdgeS005G032082P06LogH1)) = q11EdgeS005G032082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G032082P06LogY ^ 2) 0 5 q11EdgeS005G032082P06LogH1 q11EdgeS005G032082P06LogH0 q11EdgeS005G032082P06LogH1_exact hBridge32
theorem q11EdgeS005G032082P06LogP0_exact : (q11EdgeS005G032082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G032082P06LogP0 := by
  have hBridge1 : q11EdgeS005G032082P06LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G032082P06LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G032082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G032082P06LogP1_exact : (q11EdgeS005G032082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G032082P06LogP1 := by
  have hBridge1 : q11EdgeS005G032082P06LogP1 = N3.frac (111038029044066788224401) (6412274604404384711749009) := by simp only [q11EdgeS005G032082P06LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082P06LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G032082P06LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082P06LogY = N3.frac (333223692201) (2532246947753) := by simp only [q11EdgeS005G032082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2532246947753 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2532246947753 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6412274604404384711749009 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (333223692201 : Int) * (333223692201 : Int) * (6412274604404384711749009 : Int) = (111038029044066788224401 : Int) * 2532246947753 * 2532246947753 := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082P06LogY * q11EdgeS005G032082P06LogY) = N3.frac (111038029044066788224401) (6412274604404384711749009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P06LogY ^ 2) = (q11EdgeS005G032082P06LogY * q11EdgeS005G032082P06LogY) := pow_two q11EdgeS005G032082P06LogY
  have hBridge10 : (q11EdgeS005G032082P06LogY ^ 2) = N3.frac (111038029044066788224401) (6412274604404384711749009) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6412274604404384711749009 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6412274604404384711749009 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (111038029044066788224401 : Int) * (6412274604404384711749009 : Int) = (111038029044066788224401 : Int) * 1 * 6412274604404384711749009 := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082P06LogP0 * (q11EdgeS005G032082P06LogY ^ 2)) = N3.frac (111038029044066788224401) (6412274604404384711749009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6412274604404384711749009 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6412274604404384711749009 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (111038029044066788224401 : Int) * 6412274604404384711749009 = (111038029044066788224401 : Int) * 6412274604404384711749009 := by decide +kernel
  have hBridge19 : (q11EdgeS005G032082P06LogP0 * (q11EdgeS005G032082P06LogY ^ 2)) = q11EdgeS005G032082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P06LogY ^ 2) 0 q11EdgeS005G032082P06LogP0 q11EdgeS005G032082P06LogP1 q11EdgeS005G032082P06LogP0_exact hBridge19
theorem q11EdgeS005G032082P06LogP2_exact : (q11EdgeS005G032082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G032082P06LogP2 := by
  have hBridge1 : q11EdgeS005G032082P06LogP2 = N3.frac (12329443893991019619537675315672206638331808801) (41117265602289408450951588660831201097563812482081) := by simp only [q11EdgeS005G032082P06LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082P06LogP1 = N3.frac (111038029044066788224401) (6412274604404384711749009) := by simp only [q11EdgeS005G032082P06LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082P06LogY = N3.frac (333223692201) (2532246947753) := by simp only [q11EdgeS005G032082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2532246947753 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2532246947753 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6412274604404384711749009 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (333223692201 : Int) * (333223692201 : Int) * (6412274604404384711749009 : Int) = (111038029044066788224401 : Int) * 2532246947753 * 2532246947753 := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082P06LogY * q11EdgeS005G032082P06LogY) = N3.frac (111038029044066788224401) (6412274604404384711749009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P06LogY ^ 2) = (q11EdgeS005G032082P06LogY * q11EdgeS005G032082P06LogY) := pow_two q11EdgeS005G032082P06LogY
  have hBridge10 : (q11EdgeS005G032082P06LogY ^ 2) = N3.frac (111038029044066788224401) (6412274604404384711749009) := hBridge9.trans hBridge8
  have hInt11 : (6412274604404384711749009 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6412274604404384711749009 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (41117265602289408450951588660831201097563812482081 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (111038029044066788224401 : Int) * (111038029044066788224401 : Int) * (41117265602289408450951588660831201097563812482081 : Int) = (12329443893991019619537675315672206638331808801 : Int) * 6412274604404384711749009 * 6412274604404384711749009 := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082P06LogP1 * (q11EdgeS005G032082P06LogY ^ 2)) = N3.frac (12329443893991019619537675315672206638331808801) (41117265602289408450951588660831201097563812482081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (41117265602289408450951588660831201097563812482081 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (41117265602289408450951588660831201097563812482081 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (12329443893991019619537675315672206638331808801 : Int) * 41117265602289408450951588660831201097563812482081 = (12329443893991019619537675315672206638331808801 : Int) * 41117265602289408450951588660831201097563812482081 := by decide +kernel
  have hBridge19 : (q11EdgeS005G032082P06LogP1 * (q11EdgeS005G032082P06LogY ^ 2)) = q11EdgeS005G032082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P06LogY ^ 2) 1 q11EdgeS005G032082P06LogP1 q11EdgeS005G032082P06LogP2 q11EdgeS005G032082P06LogP1_exact hBridge19
theorem q11EdgeS005G032082P06LogP3_exact : (q11EdgeS005G032082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G032082P06LogP3 := by
  have hBridge1 : q11EdgeS005G032082P06LogP3 = N3.frac (1369037149198166755254929633027680824993513983203612562938497414753201) (263655198024110331666709096969606483718765261795147943588433691486982007729) := by simp only [q11EdgeS005G032082P06LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082P06LogP2 = N3.frac (12329443893991019619537675315672206638331808801) (41117265602289408450951588660831201097563812482081) := by simp only [q11EdgeS005G032082P06LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082P06LogY = N3.frac (333223692201) (2532246947753) := by simp only [q11EdgeS005G032082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2532246947753 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2532246947753 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6412274604404384711749009 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (333223692201 : Int) * (333223692201 : Int) * (6412274604404384711749009 : Int) = (111038029044066788224401 : Int) * 2532246947753 * 2532246947753 := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082P06LogY * q11EdgeS005G032082P06LogY) = N3.frac (111038029044066788224401) (6412274604404384711749009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P06LogY ^ 2) = (q11EdgeS005G032082P06LogY * q11EdgeS005G032082P06LogY) := pow_two q11EdgeS005G032082P06LogY
  have hBridge10 : (q11EdgeS005G032082P06LogY ^ 2) = N3.frac (111038029044066788224401) (6412274604404384711749009) := hBridge9.trans hBridge8
  have hInt11 : (41117265602289408450951588660831201097563812482081 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6412274604404384711749009 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (263655198024110331666709096969606483718765261795147943588433691486982007729 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (12329443893991019619537675315672206638331808801 : Int) * (111038029044066788224401 : Int) * (263655198024110331666709096969606483718765261795147943588433691486982007729 : Int) = (1369037149198166755254929633027680824993513983203612562938497414753201 : Int) * 41117265602289408450951588660831201097563812482081 * 6412274604404384711749009 := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082P06LogP2 * (q11EdgeS005G032082P06LogY ^ 2)) = N3.frac (1369037149198166755254929633027680824993513983203612562938497414753201) (263655198024110331666709096969606483718765261795147943588433691486982007729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (263655198024110331666709096969606483718765261795147943588433691486982007729 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (263655198024110331666709096969606483718765261795147943588433691486982007729 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1369037149198166755254929633027680824993513983203612562938497414753201 : Int) * 263655198024110331666709096969606483718765261795147943588433691486982007729 = (1369037149198166755254929633027680824993513983203612562938497414753201 : Int) * 263655198024110331666709096969606483718765261795147943588433691486982007729 := by decide +kernel
  have hBridge19 : (q11EdgeS005G032082P06LogP2 * (q11EdgeS005G032082P06LogY ^ 2)) = q11EdgeS005G032082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P06LogY ^ 2) 2 q11EdgeS005G032082P06LogP2 q11EdgeS005G032082P06LogP3 q11EdgeS005G032082P06LogP2_exact hBridge19
theorem q11EdgeS005G032082P06LogP4_exact : (q11EdgeS005G032082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G032082P06LogP4 := by
  have hBridge1 : q11EdgeS005G032082P06LogP4 = N3.frac (152015186735072437041886068694771669387883804106567131550567888145812245831268139156421057601) (1690629530609211790694563478473978177334053374160885687526516880402120752119453924600664337946090561) := by simp only [q11EdgeS005G032082P06LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082P06LogP3 = N3.frac (1369037149198166755254929633027680824993513983203612562938497414753201) (263655198024110331666709096969606483718765261795147943588433691486982007729) := by simp only [q11EdgeS005G032082P06LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082P06LogY = N3.frac (333223692201) (2532246947753) := by simp only [q11EdgeS005G032082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2532246947753 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2532246947753 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6412274604404384711749009 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (333223692201 : Int) * (333223692201 : Int) * (6412274604404384711749009 : Int) = (111038029044066788224401 : Int) * 2532246947753 * 2532246947753 := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082P06LogY * q11EdgeS005G032082P06LogY) = N3.frac (111038029044066788224401) (6412274604404384711749009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P06LogY ^ 2) = (q11EdgeS005G032082P06LogY * q11EdgeS005G032082P06LogY) := pow_two q11EdgeS005G032082P06LogY
  have hBridge10 : (q11EdgeS005G032082P06LogY ^ 2) = N3.frac (111038029044066788224401) (6412274604404384711749009) := hBridge9.trans hBridge8
  have hInt11 : (263655198024110331666709096969606483718765261795147943588433691486982007729 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6412274604404384711749009 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1690629530609211790694563478473978177334053374160885687526516880402120752119453924600664337946090561 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1369037149198166755254929633027680824993513983203612562938497414753201 : Int) * (111038029044066788224401 : Int) * (1690629530609211790694563478473978177334053374160885687526516880402120752119453924600664337946090561 : Int) = (152015186735072437041886068694771669387883804106567131550567888145812245831268139156421057601 : Int) * 263655198024110331666709096969606483718765261795147943588433691486982007729 * 6412274604404384711749009 := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082P06LogP3 * (q11EdgeS005G032082P06LogY ^ 2)) = N3.frac (152015186735072437041886068694771669387883804106567131550567888145812245831268139156421057601) (1690629530609211790694563478473978177334053374160885687526516880402120752119453924600664337946090561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1690629530609211790694563478473978177334053374160885687526516880402120752119453924600664337946090561 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1690629530609211790694563478473978177334053374160885687526516880402120752119453924600664337946090561 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (152015186735072437041886068694771669387883804106567131550567888145812245831268139156421057601 : Int) * 1690629530609211790694563478473978177334053374160885687526516880402120752119453924600664337946090561 = (152015186735072437041886068694771669387883804106567131550567888145812245831268139156421057601 : Int) * 1690629530609211790694563478473978177334053374160885687526516880402120752119453924600664337946090561 := by decide +kernel
  have hBridge19 : (q11EdgeS005G032082P06LogP3 * (q11EdgeS005G032082P06LogY ^ 2)) = q11EdgeS005G032082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P06LogY ^ 2) 3 q11EdgeS005G032082P06LogP3 q11EdgeS005G032082P06LogP4 q11EdgeS005G032082P06LogP3_exact hBridge19
theorem q11EdgeS005G032082P06LogP5_exact : (q11EdgeS005G032082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G032082P06LogP5 := by
  have hBridge1 : q11EdgeS005G032082P06LogP5 = N3.frac (16879466719828209622104828676731179227832469653512742990066908849528213674775686735085507566253415707879097334722001) (10840780804581554149337881411894479597019557558222210949068790378761141868003535621271010850941885528703968004190476216004049) := by simp only [q11EdgeS005G032082P06LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082P06LogP4 = N3.frac (152015186735072437041886068694771669387883804106567131550567888145812245831268139156421057601) (1690629530609211790694563478473978177334053374160885687526516880402120752119453924600664337946090561) := by simp only [q11EdgeS005G032082P06LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082P06LogY = N3.frac (333223692201) (2532246947753) := by simp only [q11EdgeS005G032082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2532246947753 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2532246947753 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6412274604404384711749009 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (333223692201 : Int) * (333223692201 : Int) * (6412274604404384711749009 : Int) = (111038029044066788224401 : Int) * 2532246947753 * 2532246947753 := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082P06LogY * q11EdgeS005G032082P06LogY) = N3.frac (111038029044066788224401) (6412274604404384711749009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P06LogY ^ 2) = (q11EdgeS005G032082P06LogY * q11EdgeS005G032082P06LogY) := pow_two q11EdgeS005G032082P06LogY
  have hBridge10 : (q11EdgeS005G032082P06LogY ^ 2) = N3.frac (111038029044066788224401) (6412274604404384711749009) := hBridge9.trans hBridge8
  have hInt11 : (1690629530609211790694563478473978177334053374160885687526516880402120752119453924600664337946090561 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6412274604404384711749009 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (10840780804581554149337881411894479597019557558222210949068790378761141868003535621271010850941885528703968004190476216004049 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (152015186735072437041886068694771669387883804106567131550567888145812245831268139156421057601 : Int) * (111038029044066788224401 : Int) * (10840780804581554149337881411894479597019557558222210949068790378761141868003535621271010850941885528703968004190476216004049 : Int) = (16879466719828209622104828676731179227832469653512742990066908849528213674775686735085507566253415707879097334722001 : Int) * 1690629530609211790694563478473978177334053374160885687526516880402120752119453924600664337946090561 * 6412274604404384711749009 := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082P06LogP4 * (q11EdgeS005G032082P06LogY ^ 2)) = N3.frac (16879466719828209622104828676731179227832469653512742990066908849528213674775686735085507566253415707879097334722001) (10840780804581554149337881411894479597019557558222210949068790378761141868003535621271010850941885528703968004190476216004049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10840780804581554149337881411894479597019557558222210949068790378761141868003535621271010850941885528703968004190476216004049 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (10840780804581554149337881411894479597019557558222210949068790378761141868003535621271010850941885528703968004190476216004049 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (16879466719828209622104828676731179227832469653512742990066908849528213674775686735085507566253415707879097334722001 : Int) * 10840780804581554149337881411894479597019557558222210949068790378761141868003535621271010850941885528703968004190476216004049 = (16879466719828209622104828676731179227832469653512742990066908849528213674775686735085507566253415707879097334722001 : Int) * 10840780804581554149337881411894479597019557558222210949068790378761141868003535621271010850941885528703968004190476216004049 := by decide +kernel
  have hBridge19 : (q11EdgeS005G032082P06LogP4 * (q11EdgeS005G032082P06LogY ^ 2)) = q11EdgeS005G032082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P06LogY ^ 2) 4 q11EdgeS005G032082P06LogP4 q11EdgeS005G032082P06LogP5 q11EdgeS005G032082P06LogP4_exact hBridge19
theorem q11EdgeS005G032082P06LogP6_exact : (q11EdgeS005G032082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G032082P06LogP6 := by
  have hBridge1 : q11EdgeS005G032082P06LogP6 = N3.frac (1874262715884643500320849328879931970788038440438418397643209660133948044139427376953361718364130297554942945996495104120365778011739746401) (69514063445132832539445022032924310355707301334682357170458118230276289499426162151613579089500425443372144091072323262445624648283471329767815737441) := by simp only [q11EdgeS005G032082P06LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082P06LogP5 = N3.frac (16879466719828209622104828676731179227832469653512742990066908849528213674775686735085507566253415707879097334722001) (10840780804581554149337881411894479597019557558222210949068790378761141868003535621271010850941885528703968004190476216004049) := by simp only [q11EdgeS005G032082P06LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082P06LogY = N3.frac (333223692201) (2532246947753) := by simp only [q11EdgeS005G032082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2532246947753 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2532246947753 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6412274604404384711749009 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (333223692201 : Int) * (333223692201 : Int) * (6412274604404384711749009 : Int) = (111038029044066788224401 : Int) * 2532246947753 * 2532246947753 := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082P06LogY * q11EdgeS005G032082P06LogY) = N3.frac (111038029044066788224401) (6412274604404384711749009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P06LogY ^ 2) = (q11EdgeS005G032082P06LogY * q11EdgeS005G032082P06LogY) := pow_two q11EdgeS005G032082P06LogY
  have hBridge10 : (q11EdgeS005G032082P06LogY ^ 2) = N3.frac (111038029044066788224401) (6412274604404384711749009) := hBridge9.trans hBridge8
  have hInt11 : (10840780804581554149337881411894479597019557558222210949068790378761141868003535621271010850941885528703968004190476216004049 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6412274604404384711749009 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (69514063445132832539445022032924310355707301334682357170458118230276289499426162151613579089500425443372144091072323262445624648283471329767815737441 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (16879466719828209622104828676731179227832469653512742990066908849528213674775686735085507566253415707879097334722001 : Int) * (111038029044066788224401 : Int) * (69514063445132832539445022032924310355707301334682357170458118230276289499426162151613579089500425443372144091072323262445624648283471329767815737441 : Int) = (1874262715884643500320849328879931970788038440438418397643209660133948044139427376953361718364130297554942945996495104120365778011739746401 : Int) * 10840780804581554149337881411894479597019557558222210949068790378761141868003535621271010850941885528703968004190476216004049 * 6412274604404384711749009 := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082P06LogP5 * (q11EdgeS005G032082P06LogY ^ 2)) = N3.frac (1874262715884643500320849328879931970788038440438418397643209660133948044139427376953361718364130297554942945996495104120365778011739746401) (69514063445132832539445022032924310355707301334682357170458118230276289499426162151613579089500425443372144091072323262445624648283471329767815737441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (69514063445132832539445022032924310355707301334682357170458118230276289499426162151613579089500425443372144091072323262445624648283471329767815737441 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (69514063445132832539445022032924310355707301334682357170458118230276289499426162151613579089500425443372144091072323262445624648283471329767815737441 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1874262715884643500320849328879931970788038440438418397643209660133948044139427376953361718364130297554942945996495104120365778011739746401 : Int) * 69514063445132832539445022032924310355707301334682357170458118230276289499426162151613579089500425443372144091072323262445624648283471329767815737441 = (1874262715884643500320849328879931970788038440438418397643209660133948044139427376953361718364130297554942945996495104120365778011739746401 : Int) * 69514063445132832539445022032924310355707301334682357170458118230276289499426162151613579089500425443372144091072323262445624648283471329767815737441 := by decide +kernel
  have hBridge19 : (q11EdgeS005G032082P06LogP5 * (q11EdgeS005G032082P06LogY ^ 2)) = q11EdgeS005G032082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P06LogY ^ 2) 5 q11EdgeS005G032082P06LogP5 q11EdgeS005G032082P06LogP6 q11EdgeS005G032082P06LogP5_exact hBridge19
def q11EdgeS005G032082P06LogPositive : QI := ⟨((291061972497 : Rat) / 1099511627776), ((145530986257 : Rat) / 549755813888)⟩
theorem q11EdgeS005G032082P06LogPositive_exact : logPos q11EdgeS005G032082P06LogArgument q11EdgeS005G032082P06LogK = q11EdgeS005G032082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G032082P06LogArgument q11EdgeS005G032082P06LogK q11EdgeS005G032082P06LogDown q11EdgeS005G032082P06LogUp q11EdgeS005G032082P06LogY q11EdgeS005G032082P06LogH0 q11EdgeS005G032082P06LogP6 q11EdgeS005G032082P06LogPositive
    q11EdgeS005G032082P06LogDown_exact q11EdgeS005G032082P06LogUp_exact q11EdgeS005G032082P06LogY_exact q11EdgeS005G032082P06LogH0_exact q11EdgeS005G032082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082P06LogDown = N3.frac (1432735319977) (1099511627776) := by simp only [q11EdgeS005G032082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G032082P06LogUp = N3.frac (716367659989) (549755813888) := by simp only [q11EdgeS005G032082P06LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G032082P06LogY = N3.frac (333223692201) (2532246947753) := by simp only [q11EdgeS005G032082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G032082P06LogH0 = N3.frac (4198045322254928344061809560942634470152755586709867122101173482700980141107603613545298734661027286460369293718006199453976268) (4173700609763898347495084343579374644852529659915551215391484295823039619181361214189339177612625928551027681613333343161558865) := by simp only [q11EdgeS005G032082P06LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G032082P06LogP6 = N3.frac (1874262715884643500320849328879931970788038440438418397643209660133948044139427376953361718364130297554942945996495104120365778011739746401) (69514063445132832539445022032924310355707301334682357170458118230276289499426162151613579089500425443372144091072323262445624648283471329767815737441) := by simp only [q11EdgeS005G032082P06LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1432735319977 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G032082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2532246947753 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2532246947753 ≤ (333223692201 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G032082P06LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2532246947753 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4173700609763898347495084343579374644852529659915551215391484295823039619181361214189339177612625928551027681613333343161558865 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (10568840629909466540414987882200169007312296604122057676913635583086124602686793407178732206741635156968687304676775236969000771057688980345 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (333223692201 : Int) * (4198045322254928344061809560942634470152755586709867122101173482700980141107603613545298734661027286460369293718006199453976268 : Int) * (10568840629909466540414987882200169007312296604122057676913635583086124602686793407178732206741635156968687304676775236969000771057688980345 : Int) = (1398888162308924097776963055254627380100234549077791928184651116980454604661453653740733979929280926573932352314680660698261602193590685868 : Int) * 2532246947753 * 4173700609763898347495084343579374644852529659915551215391484295823039619181361214189339177612625928551027681613333343161558865 := by decide +kernel
  have hBridge21 : (q11EdgeS005G032082P06LogY * q11EdgeS005G032082P06LogH0) = N3.frac (1398888162308924097776963055254627380100234549077791928184651116980454604661453653740733979929280926573932352314680660698261602193590685868) (10568840629909466540414987882200169007312296604122057676913635583086124602686793407178732206741635156968687304676775236969000771057688980345) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (10568840629909466540414987882200169007312296604122057676913635583086124602686793407178732206741635156968687304676775236969000771057688980345 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (10568840629909466540414987882200169007312296604122057676913635583086124602686793407178732206741635156968687304676775236969000771057688980345 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (1398888162308924097776963055254627380100234549077791928184651116980454604661453653740733979929280926573932352314680660698261602193590685868 : Int) * (10568840629909466540414987882200169007312296604122057676913635583086124602686793407178732206741635156968687304676775236969000771057688980345 : Int) = (2797776324617848195553926110509254760200469098155583856369302233960909209322907307481467959858561853147864704629361321396523204387181371736 : Int) * 1 * 10568840629909466540414987882200169007312296604122057676913635583086124602686793407178732206741635156968687304676775236969000771057688980345 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G032082P06LogY * q11EdgeS005G032082P06LogH0)) = N3.frac (2797776324617848195553926110509254760200469098155583856369302233960909209322907307481467959858561853147864704629361321396523204387181371736) (10568840629909466540414987882200169007312296604122057676913635583086124602686793407178732206741635156968687304676775236969000771057688980345) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2532246947753 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (69514063445132832539445022032924310355707301334682357170458118230276289499426162151613579089500425443372144091072323262445624648283471329767815737441 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (176026774984846006981656937019422419971112303528206022064671943429337140078808103353418336873295517138574053618321205038102472185745324425524035531308691092920073 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (333223692201 : Int) * (1874262715884643500320849328879931970788038440438418397643209660133948044139427376953361718364130297554942945996495104120365778011739746401 : Int) * (176026774984846006981656937019422419971112303528206022064671943429337140078808103353418336873295517138574053618321205038102472185745324425524035531308691092920073 : Int) = (624548742341754759173529941509583871119692644689207603631516519606184523491242510186299806372385403511506851122852249800208212867717859019244621518601 : Int) * 2532246947753 * 69514063445132832539445022032924310355707301334682357170458118230276289499426162151613579089500425443372144091072323262445624648283471329767815737441 := by decide +kernel
  have hBridge31 : (q11EdgeS005G032082P06LogY * q11EdgeS005G032082P06LogP6) = N3.frac (624548742341754759173529941509583871119692644689207603631516519606184523491242510186299806372385403511506851122852249800208212867717859019244621518601) (176026774984846006981656937019422419971112303528206022064671943429337140078808103353418336873295517138574053618321205038102472185745324425524035531308691092920073) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2532246947753 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2532246947753 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (6412274604404384711749009 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (333223692201 : Int) * (333223692201 : Int) * (6412274604404384711749009 : Int) = (111038029044066788224401 : Int) * 2532246947753 * 2532246947753 := by decide +kernel
  have hBridge36 : (q11EdgeS005G032082P06LogY * q11EdgeS005G032082P06LogY) = N3.frac (111038029044066788224401) (6412274604404384711749009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G032082P06LogY ^ 2) = (q11EdgeS005G032082P06LogY * q11EdgeS005G032082P06LogY) := pow_two q11EdgeS005G032082P06LogY
  have hBridge38 : (q11EdgeS005G032082P06LogY ^ 2) = N3.frac (111038029044066788224401) (6412274604404384711749009) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (6412274604404384711749009 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (6412274604404384711749009 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 6412274604404384711749009 - (111038029044066788224401 : Int) * 1) * (6412274604404384711749009 : Int) = (6301236575360317923524608 : Int) * 1 * 6412274604404384711749009 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G032082P06LogY ^ 2)) = N3.frac (6301236575360317923524608) (6412274604404384711749009) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (176026774984846006981656937019422419971112303528206022064671943429337140078808103353418336873295517138574053618321205038102472185745324425524035531308691092920073 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (6412274604404384711749009 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (172978610743739512241644483970278872297860377503925221780189703921794104880270547453803756412524416677029951939907835839812968179341008090008074497288130711781376 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (6301236575360317923524608 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (624548742341754759173529941509583871119692644689207603631516519606184523491242510186299806372385403511506851122852249800208212867717859019244621518601 : Int) * 6412274604404384711749009 * (172978610743739512241644483970278872297860377503925221780189703921794104880270547453803756412524416677029951939907835839812968179341008090008074497288130711781376 : Int) = (624548742341754759173529941509583871119692644689207603631516519606184523491242510186299806372385403511506851122852249800208212867717859019244621518601 : Int) * 176026774984846006981656937019422419971112303528206022064671943429337140078808103353418336873295517138574053618321205038102472185745324425524035531308691092920073 * (6301236575360317923524608 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G032082P06LogY * q11EdgeS005G032082P06LogP6) / ((1 : Rat) - (q11EdgeS005G032082P06LogY ^ 2))) = N3.frac (624548742341754759173529941509583871119692644689207603631516519606184523491242510186299806372385403511506851122852249800208212867717859019244621518601) (172978610743739512241644483970278872297860377503925221780189703921794104880270547453803756412524416677029951939907835839812968179341008090008074497288130711781376) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (172978610743739512241644483970278872297860377503925221780189703921794104880270547453803756412524416677029951939907835839812968179341008090008074497288130711781376 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (86489305371869756120822241985139436148930188751962610890094851960897052440135273726901878206262208338514975969953917919906484089670504045004037248644065355890688 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (624548742341754759173529941509583871119692644689207603631516519606184523491242510186299806372385403511506851122852249800208212867717859019244621518601 : Int) * (86489305371869756120822241985139436148930188751962610890094851960897052440135273726901878206262208338514975969953917919906484089670504045004037248644065355890688 : Int) = (624548742341754759173529941509583871119692644689207603631516519606184523491242510186299806372385403511506851122852249800208212867717859019244621518601 : Int) * 1 * 172978610743739512241644483970278872297860377503925221780189703921794104880270547453803756412524416677029951939907835839812968179341008090008074497288130711781376 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G032082P06LogY * q11EdgeS005G032082P06LogP6) / ((1 : Rat) - (q11EdgeS005G032082P06LogY ^ 2)))) = N3.frac (624548742341754759173529941509583871119692644689207603631516519606184523491242510186299806372385403511506851122852249800208212867717859019244621518601) (86489305371869756120822241985139436148930188751962610890094851960897052440135273726901878206262208338514975969953917919906484089670504045004037248644065355890688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G032082P06LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G032082P06LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G032082P06LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G032082P06LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((716367659989 : Int) * 1099511627776 - (1432735319977 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G032082P06LogUp - q11EdgeS005G032082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1432735319977 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1432735319977 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1432735319977 : Int) = (1 : Int) * 1099511627776 * (1432735319977 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G032082P06LogUp - q11EdgeS005G032082P06LogDown) / q11EdgeS005G032082P06LogDown) = N3.frac (1) (1432735319977) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (10568840629909466540414987882200169007312296604122057676913635583086124602686793407178732206741635156968687304676775236969000771057688980345 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (86489305371869756120822241985139436148930188751962610890094851960897052440135273726901878206262208338514975969953917919906484089670504045004037248644065355890688 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (33298382568169856106516563164278682917338122669505605192686518004945365189452080384857223109410950210328265748432258399163996374523144057326554340727965162017914880 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((2797776324617848195553926110509254760200469098155583856369302233960909209322907307481467959858561853147864704629361321396523204387181371736 : Int) * 86489305371869756120822241985139436148930188751962610890094851960897052440135273726901878206262208338514975969953917919906484089670504045004037248644065355890688 - (624548742341754759173529941509583871119692644689207603631516519606184523491242510186299806372385403511506851122852249800208212867717859019244621518601 : Int) * 10568840629909466540414987882200169007312296604122057676913635583086124602686793407178732206741635156968687304676775236969000771057688980345) * (33298382568169856106516563164278682917338122669505605192686518004945365189452080384857223109410950210328265748432258399163996374523144057326554340727965162017914880 : Int) = (8814725252939122185895806550240599256406493924574200955067727443845971173782657101998653583172833789049444761718496570411380412041439040677346308825269255411178359 : Int) * 10568840629909466540414987882200169007312296604122057676913635583086124602686793407178732206741635156968687304676775236969000771057688980345 * 86489305371869756120822241985139436148930188751962610890094851960897052440135273726901878206262208338514975969953917919906484089670504045004037248644065355890688 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G032082P06LogY * q11EdgeS005G032082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G032082P06LogY * q11EdgeS005G032082P06LogP6) / ((1 : Rat) - (q11EdgeS005G032082P06LogY ^ 2))))) = N3.frac (8814725252939122185895806550240599256406493924574200955067727443845971173782657101998653583172833789049444761718496570411380412041439040677346308825269255411178359) (33298382568169856106516563164278682917338122669505605192686518004945365189452080384857223109410950210328265748432258399163996374523144057326554340727965162017914880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G032082P06LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (33298382568169856106516563164278682917338122669505605192686518004945365189452080384857223109410950210328265748432258399163996374523144057326554340727965162017914880 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (33298382568169856106516563164278682917338122669505605192686518004945365189452080384857223109410950210328265748432258399163996374523144057326554340727965162017914880 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((8814725252939122185895806550240599256406493924574200955067727443845971173782657101998653583172833789049444761718496570411380412041439040677346308825269255411178359 : Int) * 1 + (0 : Int) * 33298382568169856106516563164278682917338122669505605192686518004945365189452080384857223109410950210328265748432258399163996374523144057326554340727965162017914880) * (33298382568169856106516563164278682917338122669505605192686518004945365189452080384857223109410950210328265748432258399163996374523144057326554340727965162017914880 : Int) = (8814725252939122185895806550240599256406493924574200955067727443845971173782657101998653583172833789049444761718496570411380412041439040677346308825269255411178359 : Int) * 33298382568169856106516563164278682917338122669505605192686518004945365189452080384857223109410950210328265748432258399163996374523144057326554340727965162017914880 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G032082P06LogY * q11EdgeS005G032082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G032082P06LogY * q11EdgeS005G032082P06LogP6) / ((1 : Rat) - (q11EdgeS005G032082P06LogY ^ 2))))) + ((q11EdgeS005G032082P06LogK : Rat) * L2.lo)) = N3.frac (8814725252939122185895806550240599256406493924574200955067727443845971173782657101998653583172833789049444761718496570411380412041439040677346308825269255411178359) (33298382568169856106516563164278682917338122669505605192686518004945365189452080384857223109410950210328265748432258399163996374523144057326554340727965162017914880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (10568840629909466540414987882200169007312296604122057676913635583086124602686793407178732206741635156968687304676775236969000771057688980345 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (86489305371869756120822241985139436148930188751962610890094851960897052440135273726901878206262208338514975969953917919906484089670504045004037248644065355890688 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (33298382568169856106516563164278682917338122669505605192686518004945365189452080384857223109410950210328265748432258399163996374523144057326554340727965162017914880 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((2797776324617848195553926110509254760200469098155583856369302233960909209322907307481467959858561853147864704629361321396523204387181371736 : Int) * 86489305371869756120822241985139436148930188751962610890094851960897052440135273726901878206262208338514975969953917919906484089670504045004037248644065355890688 + (624548742341754759173529941509583871119692644689207603631516519606184523491242510186299806372385403511506851122852249800208212867717859019244621518601 : Int) * 10568840629909466540414987882200169007312296604122057676913635583086124602686793407178732206741635156968687304676775236969000771057688980345) * (33298382568169856106516563164278682917338122669505605192686518004945365189452080384857223109410950210328265748432258399163996374523144057326554340727965162017914880 : Int) = (8814725253420024717498957714804217311368873505336364291478417298642238893879419185086910316016284639956181522422356845775976644387599364585489060270087613980501129 : Int) * 10568840629909466540414987882200169007312296604122057676913635583086124602686793407178732206741635156968687304676775236969000771057688980345 * 86489305371869756120822241985139436148930188751962610890094851960897052440135273726901878206262208338514975969953917919906484089670504045004037248644065355890688 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G032082P06LogY * q11EdgeS005G032082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G032082P06LogY * q11EdgeS005G032082P06LogP6) / ((1 : Rat) - (q11EdgeS005G032082P06LogY ^ 2))))) = N3.frac (8814725253420024717498957714804217311368873505336364291478417298642238893879419185086910316016284639956181522422356845775976644387599364585489060270087613980501129) (33298382568169856106516563164278682917338122669505605192686518004945365189452080384857223109410950210328265748432258399163996374523144057326554340727965162017914880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (33298382568169856106516563164278682917338122669505605192686518004945365189452080384857223109410950210328265748432258399163996374523144057326554340727965162017914880 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1432735319977 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (33298382568169856106516563164278682917338122669505605192686518004945365189452080384857223109410950210328265748432258399163996374523144057326554340727965162017914880 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((8814725253420024717498957714804217311368873505336364291478417298642238893879419185086910316016284639956181522422356845775976644387599364585489060270087613980501129 : Int) * 1432735319977 + (1 : Int) * 33298382568169856106516563164278682917338122669505605192686518004945365189452080384857223109410950210328265748432258399163996374523144057326554340727965162017914880) * (33298382568169856106516563164278682917338122669505605192686518004945365189452080384857223109410950210328265748432258399163996374523144057326554340727965162017914880 : Int) = (8814725253443265843828351480298944292602683950859348790050375620057698630990877384597909750980734465980986506087377947072430858784283912925964737710047351220626569 : Int) * 33298382568169856106516563164278682917338122669505605192686518004945365189452080384857223109410950210328265748432258399163996374523144057326554340727965162017914880 * 1432735319977 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G032082P06LogY * q11EdgeS005G032082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G032082P06LogY * q11EdgeS005G032082P06LogP6) / ((1 : Rat) - (q11EdgeS005G032082P06LogY ^ 2))))) + ((q11EdgeS005G032082P06LogUp - q11EdgeS005G032082P06LogDown) / q11EdgeS005G032082P06LogDown)) = N3.frac (8814725253443265843828351480298944292602683950859348790050375620057698630990877384597909750980734465980986506087377947072430858784283912925964737710047351220626569) (33298382568169856106516563164278682917338122669505605192686518004945365189452080384857223109410950210328265748432258399163996374523144057326554340727965162017914880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G032082P06LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (33298382568169856106516563164278682917338122669505605192686518004945365189452080384857223109410950210328265748432258399163996374523144057326554340727965162017914880 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (33298382568169856106516563164278682917338122669505605192686518004945365189452080384857223109410950210328265748432258399163996374523144057326554340727965162017914880 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((8814725253443265843828351480298944292602683950859348790050375620057698630990877384597909750980734465980986506087377947072430858784283912925964737710047351220626569 : Int) * 1 + (0 : Int) * 33298382568169856106516563164278682917338122669505605192686518004945365189452080384857223109410950210328265748432258399163996374523144057326554340727965162017914880) * (33298382568169856106516563164278682917338122669505605192686518004945365189452080384857223109410950210328265748432258399163996374523144057326554340727965162017914880 : Int) = (8814725253443265843828351480298944292602683950859348790050375620057698630990877384597909750980734465980986506087377947072430858784283912925964737710047351220626569 : Int) * 33298382568169856106516563164278682917338122669505605192686518004945365189452080384857223109410950210328265748432258399163996374523144057326554340727965162017914880 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G032082P06LogY * q11EdgeS005G032082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G032082P06LogY * q11EdgeS005G032082P06LogP6) / ((1 : Rat) - (q11EdgeS005G032082P06LogY ^ 2))))) + ((q11EdgeS005G032082P06LogUp - q11EdgeS005G032082P06LogDown) / q11EdgeS005G032082P06LogDown)) + ((q11EdgeS005G032082P06LogK : Rat) * L2.hi)) = N3.frac (8814725253443265843828351480298944292602683950859348790050375620057698630990877384597909750980734465980986506087377947072430858784283912925964737710047351220626569) (33298382568169856106516563164278682917338122669505605192686518004945365189452080384857223109410950210328265748432258399163996374523144057326554340727965162017914880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (33298382568169856106516563164278682917338122669505605192686518004945365189452080384857223109410950210328265748432258399163996374523144057326554340727965162017914880 : Nat) := by decide +kernel
  have hInt113 : (291061972497 : Int) * 33298382568169856106516563164278682917338122669505605192686518004945365189452080384857223109410950210328265748432258399163996374523144057326554340727965162017914880 ≤ (8814725252939122185895806550240599256406493924574200955067727443845971173782657101998653583172833789049444761718496570411380412041439040677346308825269255411178359 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (8814725252939122185895806550240599256406493924574200955067727443845971173782657101998653583172833789049444761718496570411380412041439040677346308825269255411178359 : Int) * 1099511627776 < ((291061972497 : Int)+1) * 33298382568169856106516563164278682917338122669505605192686518004945365189452080384857223109410950210328265748432258399163996374523144057326554340727965162017914880 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G032082P06LogY * q11EdgeS005G032082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G032082P06LogY * q11EdgeS005G032082P06LogP6) / ((1 : Rat) - (q11EdgeS005G032082P06LogY ^ 2))))) + ((q11EdgeS005G032082P06LogK : Rat) * L2.lo))) = N3.frac (291061972497) 1099511627776 := root129_rdn_cert (291061972497 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (33298382568169856106516563164278682917338122669505605192686518004945365189452080384857223109410950210328265748432258399163996374523144057326554340727965162017914880 : Nat) := by decide +kernel
  have hInt117 : ((291061972514 : Int)-1) * 33298382568169856106516563164278682917338122669505605192686518004945365189452080384857223109410950210328265748432258399163996374523144057326554340727965162017914880 < (8814725253443265843828351480298944292602683950859348790050375620057698630990877384597909750980734465980986506087377947072430858784283912925964737710047351220626569 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (8814725253443265843828351480298944292602683950859348790050375620057698630990877384597909750980734465980986506087377947072430858784283912925964737710047351220626569 : Int) * 1099511627776 ≤ (291061972514 : Int) * 33298382568169856106516563164278682917338122669505605192686518004945365189452080384857223109410950210328265748432258399163996374523144057326554340727965162017914880 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G032082P06LogY * q11EdgeS005G032082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G032082P06LogY * q11EdgeS005G032082P06LogP6) / ((1 : Rat) - (q11EdgeS005G032082P06LogY ^ 2))))) + ((q11EdgeS005G032082P06LogUp - q11EdgeS005G032082P06LogDown) / q11EdgeS005G032082P06LogDown)) + ((q11EdgeS005G032082P06LogK : Rat) * L2.hi))) = N3.frac (291061972514) 1099511627776 := root129_rup_cert (291061972514 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G032082P06LogPositive.lo = N3.frac (291061972497) (1099511627776) := by simp only [q11EdgeS005G032082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G032082P06LogPositive.hi = N3.frac (145530986257) (549755813888) := by simp only [q11EdgeS005G032082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (291061972497 : Int) * 1099511627776 = (291061972497 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G032082P06LogY * q11EdgeS005G032082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G032082P06LogY * q11EdgeS005G032082P06LogP6) / ((1 : Rat) - (q11EdgeS005G032082P06LogY ^ 2))))) + ((q11EdgeS005G032082P06LogK : Rat) * L2.lo))) = q11EdgeS005G032082P06LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (291061972514 : Int) * 549755813888 = (145530986257 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G032082P06LogY * q11EdgeS005G032082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G032082P06LogY * q11EdgeS005G032082P06LogP6) / ((1 : Rat) - (q11EdgeS005G032082P06LogY ^ 2))))) + ((q11EdgeS005G032082P06LogUp - q11EdgeS005G032082P06LogDown) / q11EdgeS005G032082P06LogDown)) + ((q11EdgeS005G032082P06LogK : Rat) * L2.hi))) = q11EdgeS005G032082P06LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G032082P06LogValue : QI := ⟨((291061972497 : Rat) / 1099511627776), ((145530986257 : Rat) / 549755813888)⟩
theorem q11EdgeS005G032082P06LogValue_exact : logI q11EdgeS005G032082P06LogArgument = q11EdgeS005G032082P06LogValue := by
  refine q11LogI082_exact q11EdgeS005G032082P06LogArgument q11EdgeS005G032082P06LogK q11EdgeS005G032082P06LogPositive q11EdgeS005G032082P06LogValue q11EdgeS005G032082P06LogK_exact q11EdgeS005G032082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082P06LogArgument = N3.frac (46434755914090393554819558422296342314979761) (35635021590241195227939553323391644025000000) := by simp only [q11EdgeS005G032082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (35635021590241195227939553323391644025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 35635021590241195227939553323391644025000000 < (46434755914090393554819558422296342314979761 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G032082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G032082P06LogPositive.lo = N3.frac (291061972497) (1099511627776) := by simp only [q11EdgeS005G032082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G032082P06LogPositive.hi = N3.frac (145530986257) (549755813888) := by simp only [q11EdgeS005G032082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G032082P06LogValue.lo = N3.frac (291061972497) (1099511627776) := by simp only [q11EdgeS005G032082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G032082P06LogValue.hi = N3.frac (145530986257) (549755813888) := by simp only [q11EdgeS005G032082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (291061972497 : Int) * 1099511627776 = (291061972497 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G032082P06LogPositive.lo = q11EdgeS005G032082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (145530986257 : Int) * 549755813888 = (145530986257 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G032082P06LogPositive.hi = q11EdgeS005G032082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G032082P06AtanMagnitude : Rat := ((2118269233229418993773 : Rat) / 819971206410000000000)
def q11EdgeS005G032082P06AtanReduced : Rat := ((819971206410000000000 : Rat) / 2118269233229418993773)
def q11EdgeS005G032082P06AtanRatio : Rat := ((-478326820409418993773 : Rat) / 5056509672868837987546)
def q11EdgeS005G032082P06AtanDown : Rat := ((-52004834851 : Rat) / 549755813888)
def q11EdgeS005G032082P06AtanUp : Rat := ((-104009669701 : Rat) / 1099511627776)
def q11EdgeS005G032082P06AtanIndex : Nat := 2
theorem q11EdgeS005G032082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G032082P06AtanArgument = q11EdgeS005G032082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS005G032082P06AtanArgument = N3.frac (-2118269233229418993773) (819971206410000000000) := by simp only [q11EdgeS005G032082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (819971206410000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-2118269233229418993773 : Int) * 1 < (0 : Int) * 819971206410000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G032082P06AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G032082P06AtanArgument) = N3.frac (2118269233229418993773) (819971206410000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-2118269233229418993773) (819971206410000000000))
  have hBridge8 : q11EdgeS005G032082P06AtanMagnitude = N3.frac (2118269233229418993773) (819971206410000000000) := by simp only [q11EdgeS005G032082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (819971206410000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (819971206410000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2118269233229418993773 : Int) * 819971206410000000000 = (2118269233229418993773 : Int) * 819971206410000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G032082P06AtanArgument) = q11EdgeS005G032082P06AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G032082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS005G032082P06AtanMagnitude = q11EdgeS005G032082P06AtanReduced := by
  have hBridge1 : q11EdgeS005G032082P06AtanMagnitude = N3.frac (2118269233229418993773) (819971206410000000000) := by simp only [q11EdgeS005G032082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (819971206410000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 819971206410000000000 < (2118269233229418993773 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G032082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (819971206410000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (2118269233229418993773 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2118269233229418993773 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 819971206410000000000 * (2118269233229418993773 : Int) = (819971206410000000000 : Int) * 1 * (2118269233229418993773 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G032082P06AtanMagnitude) = N3.frac (819971206410000000000) (2118269233229418993773) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G032082P06AtanReduced = N3.frac (819971206410000000000) (2118269233229418993773) := by simp only [q11EdgeS005G032082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (2118269233229418993773 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (2118269233229418993773 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (819971206410000000000 : Int) * 2118269233229418993773 = (819971206410000000000 : Int) * 2118269233229418993773 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G032082P06AtanMagnitude) = q11EdgeS005G032082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G032082P06AtanIndex_exact : atIdx q11EdgeS005G032082P06AtanReduced = q11EdgeS005G032082P06AtanIndex := by
  have hBridge1 : q11EdgeS005G032082P06AtanReduced = N3.frac (819971206410000000000) (2118269233229418993773) := by simp only [q11EdgeS005G032082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (2118269233229418993773 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 2118269233229418993773 ≤ (819971206410000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G032082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (2118269233229418993773 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 2118269233229418993773 ≤ (819971206410000000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G032082P06AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (2118269233229418993773 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (819971206410000000000 : Int) * 8 < (5 : Int) * 2118269233229418993773 := by decide +kernel
  have hBridge37 : q11EdgeS005G032082P06AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G032082P06AtanIndex]
theorem q11EdgeS005G032082P06AtanRatio_exact : (q11EdgeS005G032082P06AtanReduced - (q11EdgeS005G032082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS005G032082P06AtanReduced * ((q11EdgeS005G032082P06AtanIndex : Rat) / 4)) = q11EdgeS005G032082P06AtanRatio := by
  have hBridge1 : q11EdgeS005G032082P06AtanReduced = N3.frac (819971206410000000000) (2118269233229418993773) := by simp only [q11EdgeS005G032082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G032082P06AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G032082P06AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G032082P06AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G032082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2118269233229418993773 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4236538466458837987546 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((819971206410000000000 : Int) * 2 - (1 : Int) * 2118269233229418993773) * (4236538466458837987546 : Int) = (-478326820409418993773 : Int) * 2118269233229418993773 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G032082P06AtanReduced - ((q11EdgeS005G032082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (-478326820409418993773) (4236538466458837987546) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2118269233229418993773 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2118269233229418993773 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (819971206410000000000 : Int) * (1 : Int) * (2118269233229418993773 : Int) = (409985603205000000000 : Int) * 2118269233229418993773 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G032082P06AtanReduced * ((q11EdgeS005G032082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (409985603205000000000) (2118269233229418993773) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2118269233229418993773 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2118269233229418993773 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 2118269233229418993773 + (409985603205000000000 : Int) * 1) * (2118269233229418993773 : Int) = (2528254836434418993773 : Int) * 1 * 2118269233229418993773 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G032082P06AtanReduced * ((q11EdgeS005G032082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2528254836434418993773) (2118269233229418993773) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4236538466458837987546 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (2118269233229418993773 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5056509672868837987546 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2528254836434418993773 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-478326820409418993773 : Int) * 2118269233229418993773 * (5056509672868837987546 : Int) = (-478326820409418993773 : Int) * 4236538466458837987546 * (2528254836434418993773 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G032082P06AtanReduced - ((q11EdgeS005G032082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G032082P06AtanReduced * ((q11EdgeS005G032082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-478326820409418993773) (5056509672868837987546) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G032082P06AtanRatio = N3.frac (-478326820409418993773) (5056509672868837987546) := by simp only [q11EdgeS005G032082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (5056509672868837987546 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (5056509672868837987546 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-478326820409418993773 : Int) * 5056509672868837987546 = (-478326820409418993773 : Int) * 5056509672868837987546 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G032082P06AtanReduced - ((q11EdgeS005G032082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G032082P06AtanReduced * ((q11EdgeS005G032082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G032082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G032082P06AtanDown_exact : rdn q11EdgeS005G032082P06AtanRatio = q11EdgeS005G032082P06AtanDown := by
  have hBridge1 : q11EdgeS005G032082P06AtanRatio = N3.frac (-478326820409418993773) (5056509672868837987546) := by simp only [q11EdgeS005G032082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (5056509672868837987546 : Nat) := by decide +kernel
  have hInt3 : (-104009669702 : Int) * 5056509672868837987546 ≤ (-478326820409418993773 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-478326820409418993773 : Int) * 1099511627776 < ((-104009669702 : Int)+1) * 5056509672868837987546 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G032082P06AtanRatio) = N3.frac (-104009669702) 1099511627776 := root129_rdn_cert (-104009669702 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G032082P06AtanDown = N3.frac (-52004834851) (549755813888) := by simp only [q11EdgeS005G032082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-104009669702 : Int) * 549755813888 = (-52004834851 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G032082P06AtanRatio) = q11EdgeS005G032082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G032082P06AtanUp_exact : rup q11EdgeS005G032082P06AtanRatio = q11EdgeS005G032082P06AtanUp := by
  have hBridge1 : q11EdgeS005G032082P06AtanRatio = N3.frac (-478326820409418993773) (5056509672868837987546) := by simp only [q11EdgeS005G032082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (5056509672868837987546 : Nat) := by decide +kernel
  have hInt3 : ((-104009669701 : Int)-1) * 5056509672868837987546 < (-478326820409418993773 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-478326820409418993773 : Int) * 1099511627776 ≤ (-104009669701 : Int) * 5056509672868837987546 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G032082P06AtanRatio) = N3.frac (-104009669701) 1099511627776 := root129_rup_cert (-104009669701 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G032082P06AtanUp = N3.frac (-104009669701) (1099511627776) := by simp only [q11EdgeS005G032082P06AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-104009669701 : Int) * 1099511627776 = (-104009669701 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G032082P06AtanRatio) = q11EdgeS005G032082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G032082P06AtanH0 : Rat := ((8711864720830355848420575122266028588058145951040335234323129715353686468427662643655171380440259512832378014227883016397 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS005G032082P06AtanH1 : Rat := ((9585559616772937296223043899137590233497322487363249547890958991436094354404264224297313906971163 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS005G032082P06AtanH2 : Rat := ((19010201075832465258092809341334423011459930119468364210122332097283872317 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS005G032082P06AtanH3 : Rat := ((8980563475182229805485495360178966989577513379439 : Rat) / (693 * 2 ^ 156))
def q11EdgeS005G032082P06AtanH4 : Rat := ((3300205478309312172712175 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G032082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G032082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G032082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G032082P06AtanP1 : Rat := ((2704502847879784192201 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G032082P06AtanP2 : Rat := ((7314335654189863114880419617340766109224401 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G032082P06AtanP3 : Rat := ((19781641607105129157742784521260588147312564909520114368423096601 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G032082P06AtanP4 : Rat := ((53499506062153052817134750309585299857874940250070986821145404132144770392301773808801 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G032082P06AtanP5 : Rat := ((144689566505254710017726128666456558527455808979036740226277069349699421982104128426230176095842406809361001 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G032082P06AtanP6 : Rat := ((391313344671952797090838117119415760438995835759629214241912559310153978756289960729875243634255210975419705284643137069777753201 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G032082P06AtanH6_exact : hsum (-q11EdgeS005G032082P06AtanDown ^ 2) 6 0 = q11EdgeS005G032082P06AtanH6 := by
  have hBridge1 : q11EdgeS005G032082P06AtanDown = N3.frac (-52004834851) (549755813888) := by simp only [q11EdgeS005G032082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-52004834851 : Int) * (-52004834851 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2704502847879784192201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G032082P06AtanDown * q11EdgeS005G032082P06AtanDown) = N3.frac (2704502847879784192201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P06AtanDown ^ 2) = (q11EdgeS005G032082P06AtanDown * q11EdgeS005G032082P06AtanDown) := pow_two q11EdgeS005G032082P06AtanDown
  have hBridge8 : (q11EdgeS005G032082P06AtanDown ^ 2) = N3.frac (2704502847879784192201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082P06AtanDown ^ 2)) = N3.frac (-2704502847879784192201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2704502847879784192201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082P06AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G032082P06AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G032082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G032082P06AtanH5_exact : hsum (-q11EdgeS005G032082P06AtanDown ^ 2) 5 1 = q11EdgeS005G032082P06AtanH5 := by
  have hBridge1 : q11EdgeS005G032082P06AtanDown = N3.frac (-52004834851) (549755813888) := by simp only [q11EdgeS005G032082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-52004834851 : Int) * (-52004834851 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2704502847879784192201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G032082P06AtanDown * q11EdgeS005G032082P06AtanDown) = N3.frac (2704502847879784192201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P06AtanDown ^ 2) = (q11EdgeS005G032082P06AtanDown * q11EdgeS005G032082P06AtanDown) := pow_two q11EdgeS005G032082P06AtanDown
  have hBridge8 : (q11EdgeS005G032082P06AtanDown ^ 2) = N3.frac (2704502847879784192201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082P06AtanDown ^ 2)) = N3.frac (-2704502847879784192201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2704502847879784192201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082P06AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G032082P06AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G032082P06AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G032082P06AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-2704502847879784192201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G032082P06AtanDown ^ 2)) * q11EdgeS005G032082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G032082P06AtanDown ^ 2)) * q11EdgeS005G032082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G032082P06AtanDown ^ 2)) * q11EdgeS005G032082P06AtanH6)) = q11EdgeS005G032082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G032082P06AtanDown ^ 2) 5 0 q11EdgeS005G032082P06AtanH6 q11EdgeS005G032082P06AtanH5 q11EdgeS005G032082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4d7288003c19469f : q11EdgeS005G032082P06AtanH4 = N3.frac (3300205478309312172712175) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G032082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P06AtanH4_exact : hsum (-q11EdgeS005G032082P06AtanDown ^ 2) 4 2 = q11EdgeS005G032082P06AtanH4 := by
  have hBridge1 : q11EdgeS005G032082P06AtanDown = N3.frac (-52004834851) (549755813888) := by simp only [q11EdgeS005G032082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-52004834851 : Int) * (-52004834851 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2704502847879784192201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G032082P06AtanDown * q11EdgeS005G032082P06AtanDown) = N3.frac (2704502847879784192201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P06AtanDown ^ 2) = (q11EdgeS005G032082P06AtanDown * q11EdgeS005G032082P06AtanDown) := pow_two q11EdgeS005G032082P06AtanDown
  have hBridge8 : (q11EdgeS005G032082P06AtanDown ^ 2) = N3.frac (2704502847879784192201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082P06AtanDown ^ 2)) = N3.frac (-2704502847879784192201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2704502847879784192201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082P06AtanH4 = N3.frac (3300205478309312172712175) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4d7288003c19469f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G032082P06AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G032082P06AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2704502847879784192201 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2704502847879784192201 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G032082P06AtanDown ^ 2)) * q11EdgeS005G032082P06AtanH5) = N3.frac (-2704502847879784192201) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2704502847879784192201 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3300205478309312172712175 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G032082P06AtanDown ^ 2)) * q11EdgeS005G032082P06AtanH5)) = N3.frac (3300205478309312172712175) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3300205478309312172712175 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3300205478309312172712175 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G032082P06AtanDown ^ 2)) * q11EdgeS005G032082P06AtanH5)) = q11EdgeS005G032082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G032082P06AtanDown ^ 2) 4 1 q11EdgeS005G032082P06AtanH5 q11EdgeS005G032082P06AtanH4 q11EdgeS005G032082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0ceabd298e65212c : q11EdgeS005G032082P06AtanH3 = N3.frac (8980563475182229805485495360178966989577513379439) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G032082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P06AtanH3_exact : hsum (-q11EdgeS005G032082P06AtanDown ^ 2) 3 3 = q11EdgeS005G032082P06AtanH3 := by
  have hBridge1 : q11EdgeS005G032082P06AtanDown = N3.frac (-52004834851) (549755813888) := by simp only [q11EdgeS005G032082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-52004834851 : Int) * (-52004834851 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2704502847879784192201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G032082P06AtanDown * q11EdgeS005G032082P06AtanDown) = N3.frac (2704502847879784192201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P06AtanDown ^ 2) = (q11EdgeS005G032082P06AtanDown * q11EdgeS005G032082P06AtanDown) := pow_two q11EdgeS005G032082P06AtanDown
  have hBridge8 : (q11EdgeS005G032082P06AtanDown ^ 2) = N3.frac (2704502847879784192201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082P06AtanDown ^ 2)) = N3.frac (-2704502847879784192201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2704502847879784192201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082P06AtanH3 = N3.frac (8980563475182229805485495360178966989577513379439) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0ceabd298e65212c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G032082P06AtanH4 = N3.frac (3300205478309312172712175) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4d7288003c19469f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2704502847879784192201 : Int) * (3300205478309312172712175 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-8925415114676000128543506036147742077652747175 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G032082P06AtanDown ^ 2)) * q11EdgeS005G032082P06AtanH4) = N3.frac (-8925415114676000128543506036147742077652747175) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-8925415114676000128543506036147742077652747175 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8980563475182229805485495360178966989577513379439 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G032082P06AtanDown ^ 2)) * q11EdgeS005G032082P06AtanH4)) = N3.frac (8980563475182229805485495360178966989577513379439) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8980563475182229805485495360178966989577513379439 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8980563475182229805485495360178966989577513379439 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G032082P06AtanDown ^ 2)) * q11EdgeS005G032082P06AtanH4)) = q11EdgeS005G032082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G032082P06AtanDown ^ 2) 3 2 q11EdgeS005G032082P06AtanH4 q11EdgeS005G032082P06AtanH3 q11EdgeS005G032082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7ab0b9414dc0e7bf : q11EdgeS005G032082P06AtanH2 = N3.frac (19010201075832465258092809341334423011459930119468364210122332097283872317) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G032082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P06AtanH2_exact : hsum (-q11EdgeS005G032082P06AtanDown ^ 2) 2 4 = q11EdgeS005G032082P06AtanH2 := by
  have hBridge1 : q11EdgeS005G032082P06AtanDown = N3.frac (-52004834851) (549755813888) := by simp only [q11EdgeS005G032082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-52004834851 : Int) * (-52004834851 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2704502847879784192201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G032082P06AtanDown * q11EdgeS005G032082P06AtanDown) = N3.frac (2704502847879784192201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P06AtanDown ^ 2) = (q11EdgeS005G032082P06AtanDown * q11EdgeS005G032082P06AtanDown) := pow_two q11EdgeS005G032082P06AtanDown
  have hBridge8 : (q11EdgeS005G032082P06AtanDown ^ 2) = N3.frac (2704502847879784192201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082P06AtanDown ^ 2)) = N3.frac (-2704502847879784192201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2704502847879784192201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082P06AtanH2 = N3.frac (19010201075832465258092809341334423011459930119468364210122332097283872317) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7ab0b9414dc0e7bf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G032082P06AtanH3 = N3.frac (8980563475182229805485495360178966989577513379439) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0ceabd298e65212c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2704502847879784192201 : Int) * (8980563475182229805485495360178966989577513379439 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-24287959494195512135266781779498308546908790277589464157637010217555239 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G032082P06AtanDown ^ 2)) * q11EdgeS005G032082P06AtanH3) = N3.frac (-24287959494195512135266781779498308546908790277589464157637010217555239) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-24287959494195512135266781779498308546908790277589464157637010217555239 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19010201075832465258092809341334423011459930119468364210122332097283872317 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G032082P06AtanDown ^ 2)) * q11EdgeS005G032082P06AtanH3)) = N3.frac (19010201075832465258092809341334423011459930119468364210122332097283872317) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19010201075832465258092809341334423011459930119468364210122332097283872317 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19010201075832465258092809341334423011459930119468364210122332097283872317 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G032082P06AtanDown ^ 2)) * q11EdgeS005G032082P06AtanH3)) = q11EdgeS005G032082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G032082P06AtanDown ^ 2) 2 3 q11EdgeS005G032082P06AtanH3 q11EdgeS005G032082P06AtanH2 q11EdgeS005G032082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d519aaf0bbbe32b4 : q11EdgeS005G032082P06AtanH1 = N3.frac (9585559616772937296223043899137590233497322487363249547890958991436094354404264224297313906971163) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G032082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P06AtanH1_exact : hsum (-q11EdgeS005G032082P06AtanDown ^ 2) 1 5 = q11EdgeS005G032082P06AtanH1 := by
  have hBridge1 : q11EdgeS005G032082P06AtanDown = N3.frac (-52004834851) (549755813888) := by simp only [q11EdgeS005G032082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-52004834851 : Int) * (-52004834851 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2704502847879784192201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G032082P06AtanDown * q11EdgeS005G032082P06AtanDown) = N3.frac (2704502847879784192201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P06AtanDown ^ 2) = (q11EdgeS005G032082P06AtanDown * q11EdgeS005G032082P06AtanDown) := pow_two q11EdgeS005G032082P06AtanDown
  have hBridge8 : (q11EdgeS005G032082P06AtanDown ^ 2) = N3.frac (2704502847879784192201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082P06AtanDown ^ 2)) = N3.frac (-2704502847879784192201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2704502847879784192201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082P06AtanH1 = N3.frac (9585559616772937296223043899137590233497322487363249547890958991436094354404264224297313906971163) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d519aaf0bbbe32b4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G032082P06AtanH2 = N3.frac (19010201075832465258092809341334423011459930119468364210122332097283872317) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7ab0b9414dc0e7bf
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2704502847879784192201 : Int) * (19010201075832465258092809341334423011459930119468364210122332097283872317 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-51413142948356239582620439244568721057848306863054941518545137605561049020110132251597071199717 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G032082P06AtanDown ^ 2)) * q11EdgeS005G032082P06AtanH2) = N3.frac (-51413142948356239582620439244568721057848306863054941518545137605561049020110132251597071199717) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-51413142948356239582620439244568721057848306863054941518545137605561049020110132251597071199717 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9585559616772937296223043899137590233497322487363249547890958991436094354404264224297313906971163 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G032082P06AtanDown ^ 2)) * q11EdgeS005G032082P06AtanH2)) = N3.frac (9585559616772937296223043899137590233497322487363249547890958991436094354404264224297313906971163) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9585559616772937296223043899137590233497322487363249547890958991436094354404264224297313906971163 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9585559616772937296223043899137590233497322487363249547890958991436094354404264224297313906971163 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G032082P06AtanDown ^ 2)) * q11EdgeS005G032082P06AtanH2)) = q11EdgeS005G032082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G032082P06AtanDown ^ 2) 1 4 q11EdgeS005G032082P06AtanH2 q11EdgeS005G032082P06AtanH1 q11EdgeS005G032082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2f86540e3421c008 : q11EdgeS005G032082P06AtanH0 = N3.frac (8711864720830355848420575122266028588058145951040335234323129715353686468427662643655171380440259512832378014227883016397) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G032082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P06AtanH0_exact : hsum (-q11EdgeS005G032082P06AtanDown ^ 2) 0 6 = q11EdgeS005G032082P06AtanH0 := by
  have hBridge1 : q11EdgeS005G032082P06AtanDown = N3.frac (-52004834851) (549755813888) := by simp only [q11EdgeS005G032082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-52004834851 : Int) * (-52004834851 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2704502847879784192201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G032082P06AtanDown * q11EdgeS005G032082P06AtanDown) = N3.frac (2704502847879784192201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P06AtanDown ^ 2) = (q11EdgeS005G032082P06AtanDown * q11EdgeS005G032082P06AtanDown) := pow_two q11EdgeS005G032082P06AtanDown
  have hBridge8 : (q11EdgeS005G032082P06AtanDown ^ 2) = N3.frac (2704502847879784192201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082P06AtanDown ^ 2)) = N3.frac (-2704502847879784192201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2704502847879784192201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082P06AtanH0 = N3.frac (8711864720830355848420575122266028588058145951040335234323129715353686468427662643655171380440259512832378014227883016397) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2f86540e3421c008
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G032082P06AtanH1 = N3.frac (9585559616772937296223043899137590233497322487363249547890958991436094354404264224297313906971163) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d519aaf0bbbe32b4
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2704502847879784192201 : Int) * (9585559616772937296223043899137590233497322487363249547890958991436094354404264224297313906971163 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-25924173282083861694424810341819209356337029578082218761083829971844791619558781532056304243019379672899808902556499763 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G032082P06AtanDown ^ 2)) * q11EdgeS005G032082P06AtanH1) = N3.frac (-25924173282083861694424810341819209356337029578082218761083829971844791619558781532056304243019379672899808902556499763) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-25924173282083861694424810341819209356337029578082218761083829971844791619558781532056304243019379672899808902556499763 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8711864720830355848420575122266028588058145951040335234323129715353686468427662643655171380440259512832378014227883016397 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G032082P06AtanDown ^ 2)) * q11EdgeS005G032082P06AtanH1)) = N3.frac (8711864720830355848420575122266028588058145951040335234323129715353686468427662643655171380440259512832378014227883016397) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8711864720830355848420575122266028588058145951040335234323129715353686468427662643655171380440259512832378014227883016397 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8711864720830355848420575122266028588058145951040335234323129715353686468427662643655171380440259512832378014227883016397 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G032082P06AtanDown ^ 2)) * q11EdgeS005G032082P06AtanH1)) = q11EdgeS005G032082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G032082P06AtanDown ^ 2) 0 5 q11EdgeS005G032082P06AtanH1 q11EdgeS005G032082P06AtanH0 q11EdgeS005G032082P06AtanH1_exact hBridge33
theorem q11EdgeS005G032082P06AtanP0_exact : (q11EdgeS005G032082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G032082P06AtanP0 := by
  have hBridge1 : q11EdgeS005G032082P06AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G032082P06AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G032082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_64b88956ca211f71 : q11EdgeS005G032082P06AtanP1 = N3.frac (2704502847879784192201) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G032082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P06AtanP1_exact : (q11EdgeS005G032082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G032082P06AtanP1 := by
  have hBridge1 : q11EdgeS005G032082P06AtanP1 = N3.frac (2704502847879784192201) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_64b88956ca211f71
  have hBridge2 : q11EdgeS005G032082P06AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G032082P06AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082P06AtanDown = N3.frac (-52004834851) (549755813888) := by simp only [q11EdgeS005G032082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-52004834851 : Int) * (-52004834851 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2704502847879784192201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G032082P06AtanDown * q11EdgeS005G032082P06AtanDown) = N3.frac (2704502847879784192201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P06AtanDown ^ 2) = (q11EdgeS005G032082P06AtanDown * q11EdgeS005G032082P06AtanDown) := pow_two q11EdgeS005G032082P06AtanDown
  have hBridge10 : (q11EdgeS005G032082P06AtanDown ^ 2) = N3.frac (2704502847879784192201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2704502847879784192201 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2704502847879784192201 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G032082P06AtanP0 * (q11EdgeS005G032082P06AtanDown ^ 2)) = N3.frac (2704502847879784192201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2704502847879784192201 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2704502847879784192201 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082P06AtanP0 * (q11EdgeS005G032082P06AtanDown ^ 2)) = q11EdgeS005G032082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P06AtanDown ^ 2) 0 q11EdgeS005G032082P06AtanP0 q11EdgeS005G032082P06AtanP1 q11EdgeS005G032082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7a282cc3fbefb13a : q11EdgeS005G032082P06AtanP2 = N3.frac (7314335654189863114880419617340766109224401) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G032082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P06AtanP2_exact : (q11EdgeS005G032082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G032082P06AtanP2 := by
  have hBridge1 : q11EdgeS005G032082P06AtanP2 = N3.frac (7314335654189863114880419617340766109224401) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7a282cc3fbefb13a
  have hBridge2 : q11EdgeS005G032082P06AtanP1 = N3.frac (2704502847879784192201) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_64b88956ca211f71
  have hBridge3 : q11EdgeS005G032082P06AtanDown = N3.frac (-52004834851) (549755813888) := by simp only [q11EdgeS005G032082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-52004834851 : Int) * (-52004834851 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2704502847879784192201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G032082P06AtanDown * q11EdgeS005G032082P06AtanDown) = N3.frac (2704502847879784192201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P06AtanDown ^ 2) = (q11EdgeS005G032082P06AtanDown * q11EdgeS005G032082P06AtanDown) := pow_two q11EdgeS005G032082P06AtanDown
  have hBridge10 : (q11EdgeS005G032082P06AtanDown ^ 2) = N3.frac (2704502847879784192201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2704502847879784192201 : Int) * (2704502847879784192201 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (7314335654189863114880419617340766109224401 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G032082P06AtanP1 * (q11EdgeS005G032082P06AtanDown ^ 2)) = N3.frac (7314335654189863114880419617340766109224401) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7314335654189863114880419617340766109224401 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (7314335654189863114880419617340766109224401 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082P06AtanP1 * (q11EdgeS005G032082P06AtanDown ^ 2)) = q11EdgeS005G032082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P06AtanDown ^ 2) 1 q11EdgeS005G032082P06AtanP1 q11EdgeS005G032082P06AtanP2 q11EdgeS005G032082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_adcc3b09f4e0a80e : q11EdgeS005G032082P06AtanP3 = N3.frac (19781641607105129157742784521260588147312564909520114368423096601) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G032082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P06AtanP3_exact : (q11EdgeS005G032082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G032082P06AtanP3 := by
  have hBridge1 : q11EdgeS005G032082P06AtanP3 = N3.frac (19781641607105129157742784521260588147312564909520114368423096601) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_adcc3b09f4e0a80e
  have hBridge2 : q11EdgeS005G032082P06AtanP2 = N3.frac (7314335654189863114880419617340766109224401) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7a282cc3fbefb13a
  have hBridge3 : q11EdgeS005G032082P06AtanDown = N3.frac (-52004834851) (549755813888) := by simp only [q11EdgeS005G032082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-52004834851 : Int) * (-52004834851 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2704502847879784192201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G032082P06AtanDown * q11EdgeS005G032082P06AtanDown) = N3.frac (2704502847879784192201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P06AtanDown ^ 2) = (q11EdgeS005G032082P06AtanDown * q11EdgeS005G032082P06AtanDown) := pow_two q11EdgeS005G032082P06AtanDown
  have hBridge10 : (q11EdgeS005G032082P06AtanDown ^ 2) = N3.frac (2704502847879784192201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7314335654189863114880419617340766109224401 : Int) * (2704502847879784192201 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (19781641607105129157742784521260588147312564909520114368423096601 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G032082P06AtanP2 * (q11EdgeS005G032082P06AtanDown ^ 2)) = N3.frac (19781641607105129157742784521260588147312564909520114368423096601) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19781641607105129157742784521260588147312564909520114368423096601 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (19781641607105129157742784521260588147312564909520114368423096601 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082P06AtanP2 * (q11EdgeS005G032082P06AtanDown ^ 2)) = q11EdgeS005G032082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P06AtanDown ^ 2) 2 q11EdgeS005G032082P06AtanP2 q11EdgeS005G032082P06AtanP3 q11EdgeS005G032082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_716c016cf9340602 : q11EdgeS005G032082P06AtanP4 = N3.frac (53499506062153052817134750309585299857874940250070986821145404132144770392301773808801) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G032082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P06AtanP4_exact : (q11EdgeS005G032082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G032082P06AtanP4 := by
  have hBridge1 : q11EdgeS005G032082P06AtanP4 = N3.frac (53499506062153052817134750309585299857874940250070986821145404132144770392301773808801) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_716c016cf9340602
  have hBridge2 : q11EdgeS005G032082P06AtanP3 = N3.frac (19781641607105129157742784521260588147312564909520114368423096601) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_adcc3b09f4e0a80e
  have hBridge3 : q11EdgeS005G032082P06AtanDown = N3.frac (-52004834851) (549755813888) := by simp only [q11EdgeS005G032082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-52004834851 : Int) * (-52004834851 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2704502847879784192201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G032082P06AtanDown * q11EdgeS005G032082P06AtanDown) = N3.frac (2704502847879784192201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P06AtanDown ^ 2) = (q11EdgeS005G032082P06AtanDown * q11EdgeS005G032082P06AtanDown) := pow_two q11EdgeS005G032082P06AtanDown
  have hBridge10 : (q11EdgeS005G032082P06AtanDown ^ 2) = N3.frac (2704502847879784192201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19781641607105129157742784521260588147312564909520114368423096601 : Int) * (2704502847879784192201 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (53499506062153052817134750309585299857874940250070986821145404132144770392301773808801 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G032082P06AtanP3 * (q11EdgeS005G032082P06AtanDown ^ 2)) = N3.frac (53499506062153052817134750309585299857874940250070986821145404132144770392301773808801) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (53499506062153052817134750309585299857874940250070986821145404132144770392301773808801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (53499506062153052817134750309585299857874940250070986821145404132144770392301773808801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082P06AtanP3 * (q11EdgeS005G032082P06AtanDown ^ 2)) = q11EdgeS005G032082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P06AtanDown ^ 2) 3 q11EdgeS005G032082P06AtanP3 q11EdgeS005G032082P06AtanP4 q11EdgeS005G032082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1751b7cba175d51f : q11EdgeS005G032082P06AtanP5 = N3.frac (144689566505254710017726128666456558527455808979036740226277069349699421982104128426230176095842406809361001) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G032082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P06AtanP5_exact : (q11EdgeS005G032082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G032082P06AtanP5 := by
  have hBridge1 : q11EdgeS005G032082P06AtanP5 = N3.frac (144689566505254710017726128666456558527455808979036740226277069349699421982104128426230176095842406809361001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1751b7cba175d51f
  have hBridge2 : q11EdgeS005G032082P06AtanP4 = N3.frac (53499506062153052817134750309585299857874940250070986821145404132144770392301773808801) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_716c016cf9340602
  have hBridge3 : q11EdgeS005G032082P06AtanDown = N3.frac (-52004834851) (549755813888) := by simp only [q11EdgeS005G032082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-52004834851 : Int) * (-52004834851 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2704502847879784192201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G032082P06AtanDown * q11EdgeS005G032082P06AtanDown) = N3.frac (2704502847879784192201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P06AtanDown ^ 2) = (q11EdgeS005G032082P06AtanDown * q11EdgeS005G032082P06AtanDown) := pow_two q11EdgeS005G032082P06AtanDown
  have hBridge10 : (q11EdgeS005G032082P06AtanDown ^ 2) = N3.frac (2704502847879784192201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (53499506062153052817134750309585299857874940250070986821145404132144770392301773808801 : Int) * (2704502847879784192201 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (144689566505254710017726128666456558527455808979036740226277069349699421982104128426230176095842406809361001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G032082P06AtanP4 * (q11EdgeS005G032082P06AtanDown ^ 2)) = N3.frac (144689566505254710017726128666456558527455808979036740226277069349699421982104128426230176095842406809361001) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (144689566505254710017726128666456558527455808979036740226277069349699421982104128426230176095842406809361001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (144689566505254710017726128666456558527455808979036740226277069349699421982104128426230176095842406809361001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082P06AtanP4 * (q11EdgeS005G032082P06AtanDown ^ 2)) = q11EdgeS005G032082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P06AtanDown ^ 2) 4 q11EdgeS005G032082P06AtanP4 q11EdgeS005G032082P06AtanP5 q11EdgeS005G032082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c6a0a5ca475fbd87 : q11EdgeS005G032082P06AtanP6 = N3.frac (391313344671952797090838117119415760438995835759629214241912559310153978756289960729875243634255210975419705284643137069777753201) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G032082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P06AtanP6_exact : (q11EdgeS005G032082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G032082P06AtanP6 := by
  have hBridge1 : q11EdgeS005G032082P06AtanP6 = N3.frac (391313344671952797090838117119415760438995835759629214241912559310153978756289960729875243634255210975419705284643137069777753201) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c6a0a5ca475fbd87
  have hBridge2 : q11EdgeS005G032082P06AtanP5 = N3.frac (144689566505254710017726128666456558527455808979036740226277069349699421982104128426230176095842406809361001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1751b7cba175d51f
  have hBridge3 : q11EdgeS005G032082P06AtanDown = N3.frac (-52004834851) (549755813888) := by simp only [q11EdgeS005G032082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-52004834851 : Int) * (-52004834851 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2704502847879784192201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G032082P06AtanDown * q11EdgeS005G032082P06AtanDown) = N3.frac (2704502847879784192201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P06AtanDown ^ 2) = (q11EdgeS005G032082P06AtanDown * q11EdgeS005G032082P06AtanDown) := pow_two q11EdgeS005G032082P06AtanDown
  have hBridge10 : (q11EdgeS005G032082P06AtanDown ^ 2) = N3.frac (2704502847879784192201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (144689566505254710017726128666456558527455808979036740226277069349699421982104128426230176095842406809361001 : Int) * (2704502847879784192201 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (391313344671952797090838117119415760438995835759629214241912559310153978756289960729875243634255210975419705284643137069777753201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G032082P06AtanP5 * (q11EdgeS005G032082P06AtanDown ^ 2)) = N3.frac (391313344671952797090838117119415760438995835759629214241912559310153978756289960729875243634255210975419705284643137069777753201) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (391313344671952797090838117119415760438995835759629214241912559310153978756289960729875243634255210975419705284643137069777753201 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (391313344671952797090838117119415760438995835759629214241912559310153978756289960729875243634255210975419705284643137069777753201 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082P06AtanP5 * (q11EdgeS005G032082P06AtanDown ^ 2)) = q11EdgeS005G032082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P06AtanDown ^ 2) 5 q11EdgeS005G032082P06AtanP5 q11EdgeS005G032082P06AtanP6 q11EdgeS005G032082P06AtanP5_exact hBridge19
def q11EdgeS005G032082P06AtanSeries : QI := ⟨((-1780073187548906412988486832275018460887693854732217884936506818865282325796062903399376989713928476684449504615658246976661859534919425815371589156512994699 : Rat) / (45045 * 2 ^ 507)), ((-1780073187531599960974738718041347702198302950781537025028134543168961896269913887454932701319169847168543324047812448136915719094947117003555760419313019509 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS005G032082P06AtanShifted : QI := ⟨((664770050055151201598605491090910954337339361859462788581862202398286591485914256449790407503725017238652253433442506833198726876875438901837353962710756124337650380287589 : Rat) / (4295825958251953125 * 2 ^ 507)), ((132954010011360334695953659307985009502222780982752649078300558264914918905374535974386453937129525807148746431305482949145552047430287013743743627821653699725836188179743 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS005G032082P06AtanPositive : QI := ⟨((432509197470585391133464520083260070012655949826132276651381627444865773335462906716253339707887255235006449515907727363604184658129578596781250805250000210027213609968353 : Rat) / (859165191650390625 * 2 ^ 507)), ((2162545987354577427557485032326049410921059671206787963346065244764142861749661803419173352399767613883056154361023224464367198514115169875800447262773820036371396433039771 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G032082P06AtanValue : QI := ⟨((-1321023971979 : Rat) / 1099511627776), ((-1321023971977 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_b4fe53e087d42bc1 : q11EdgeS005G032082P06AtanSeries.lo = N3.frac (-1780073187548906412988486832275018460887693854732217884936506818865282325796062903399376989713928476684449504615658246976661859534919425815371589156512994699) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G032082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8d23eaf99625fd66 : q11EdgeS005G032082P06AtanSeries.hi = N3.frac (-1780073187531599960974738718041347702198302950781537025028134543168961896269913887454932701319169847168543324047812448136915719094947117003555760419313019509) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G032082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P06AtanSeries_exact : atser q11EdgeS005G032082P06AtanRatio = q11EdgeS005G032082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G032082P06AtanRatio q11EdgeS005G032082P06AtanDown q11EdgeS005G032082P06AtanUp q11EdgeS005G032082P06AtanH0 q11EdgeS005G032082P06AtanP6 q11EdgeS005G032082P06AtanSeries
    q11EdgeS005G032082P06AtanDown_exact q11EdgeS005G032082P06AtanUp_exact q11EdgeS005G032082P06AtanH0_exact q11EdgeS005G032082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082P06AtanDown = N3.frac (-52004834851) (549755813888) := by simp only [q11EdgeS005G032082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G032082P06AtanUp = N3.frac (-104009669701) (1099511627776) := by simp only [q11EdgeS005G032082P06AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G032082P06AtanH0 = N3.frac (8711864720830355848420575122266028588058145951040335234323129715353686468427662643655171380440259512832378014227883016397) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2f86540e3421c008
  have hBridge7 : q11EdgeS005G032082P06AtanP6 = N3.frac (391313344671952797090838117119415760438995835759629214241912559310153978756289960729875243634255210975419705284643137069777753201) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c6a0a5ca475fbd87
  have hInt8 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-52004834851 : Int) * 1 < (0 : Int) * 549755813888 := by decide +kernel
  have hBridge11 : q11EdgeS005G032082P06AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-52004834851 : Int) * (8711864720830355848420575122266028588058145951040335234323129715353686468427662643655171380440259512832378014227883016397 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (-453059086051035875484673998423883949609608590969106965500650747616419103844614021423229250631897387636429533875524384547073710051847 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G032082P06AtanDown * q11EdgeS005G032082P06AtanH0) = N3.frac (-453059086051035875484673998423883949609608590969106965500650747616419103844614021423229250631897387636429533875524384547073710051847) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G032082P06AtanDown) = N3.frac (52004834851) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-52004834851) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (52004834851 : Int) * (391313344671952797090838117119415760438995835759629214241912559310153978756289960729875243634255210975419705284643137069777753201 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (20350185864657345984376549525971012467236557698956237419645559809307300152601421785226437467032831293162864393738958289784348118491841608051 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G032082P06AtanDown) * q11EdgeS005G032082P06AtanP6) = N3.frac (20350185864657345984376549525971012467236557698956237419645559809307300152601421785226437467032831293162864393738958289784348118491841608051) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (20350185864657345984376549525971012467236557698956237419645559809307300152601421785226437467032831293162864393738958289784348118491841608051 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (20350185864657345984376549525971012467236557698956237419645559809307300152601421785226437467032831293162864393738958289784348118491841608051 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G032082P06AtanDown) * q11EdgeS005G032082P06AtanP6) / (13 : Rat)) = N3.frac (20350185864657345984376549525971012467236557698956237419645559809307300152601421785226437467032831293162864393738958289784348118491841608051) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-453059086051035875484673998423883949609608590969106965500650747616419103844614021423229250631897387636429533875524384547073710051847 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (20350185864657345984376549525971012467236557698956237419645559809307300152601421785226437467032831293162864393738958289784348118491841608051 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1780073187548906412988486832275018460887693854732217884936506818865282325796062903399376989713928476684449504615658246976661859534919425815371589156512994699 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G032082P06AtanDown * q11EdgeS005G032082P06AtanH0) - (((-q11EdgeS005G032082P06AtanDown) * q11EdgeS005G032082P06AtanP6) / (13 : Rat))) = N3.frac (-1780073187548906412988486832275018460887693854732217884936506818865282325796062903399376989713928476684449504615658246976661859534919425815371589156512994699) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-453059086051035875484673998423883949609608590969106965500650747616419103844614021423229250631897387636429533875524384547073710051847 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (20350185864657345984376549525971012467236557698956237419645559809307300152601421785226437467032831293162864393738958289784348118491841608051 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1780073187548765386200444756867346731399478875615819935591653052139964182066584403809319461860956857472802967094796628326413248553971220282910440694169201269 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G032082P06AtanDown * q11EdgeS005G032082P06AtanH0) + (((-q11EdgeS005G032082P06AtanDown) * q11EdgeS005G032082P06AtanP6) / (13 : Rat))) = N3.frac (-1780073187548765386200444756867346731399478875615819935591653052139964182066584403809319461860956857472802967094796628326413248553971220282910440694169201269) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-104009669701 : Int) * 549755813888 - (-52004834851 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge44 : (q11EdgeS005G032082P06AtanUp - q11EdgeS005G032082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-1780073187548765386200444756867346731399478875615819935591653052139964182066584403809319461860956857472802967094796628326413248553971220282910440694169201269 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1780073187531599960974738718041347702198302950781537025028134543168961896269913887454932701319169847168543324047812448136915719094947117003555760419313019509 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G032082P06AtanDown * q11EdgeS005G032082P06AtanH0) + (((-q11EdgeS005G032082P06AtanDown) * q11EdgeS005G032082P06AtanP6) / (13 : Rat))) + (q11EdgeS005G032082P06AtanUp - q11EdgeS005G032082P06AtanDown)) = N3.frac (-1780073187531599960974738718041347702198302950781537025028134543168961896269913887454932701319169847168543324047812448136915719094947117003555760419313019509) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G032082P06AtanSeries.lo = N3.frac (-1780073187548906412988486832275018460887693854732217884936506818865282325796062903399376989713928476684449504615658246976661859534919425815371589156512994699) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b4fe53e087d42bc1
  have hBridge53 : q11EdgeS005G032082P06AtanSeries.hi = N3.frac (-1780073187531599960974738718041347702198302950781537025028134543168961896269913887454932701319169847168543324047812448136915719094947117003555760419313019509) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8d23eaf99625fd66
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-1780073187548906412988486832275018460887693854732217884936506818865282325796062903399376989713928476684449504615658246976661859534919425815371589156512994699 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-1780073187548906412988486832275018460887693854732217884936506818865282325796062903399376989713928476684449504615658246976661859534919425815371589156512994699 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G032082P06AtanDown * q11EdgeS005G032082P06AtanH0) - (((-q11EdgeS005G032082P06AtanDown) * q11EdgeS005G032082P06AtanP6) / (13 : Rat))) = q11EdgeS005G032082P06AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-1780073187531599960974738718041347702198302950781537025028134543168961896269913887454932701319169847168543324047812448136915719094947117003555760419313019509 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-1780073187531599960974738718041347702198302950781537025028134543168961896269913887454932701319169847168543324047812448136915719094947117003555760419313019509 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G032082P06AtanDown * q11EdgeS005G032082P06AtanH0) + (((-q11EdgeS005G032082P06AtanDown) * q11EdgeS005G032082P06AtanP6) / (13 : Rat))) + (q11EdgeS005G032082P06AtanUp - q11EdgeS005G032082P06AtanDown)) = q11EdgeS005G032082P06AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_9fadad0d91e22667 : q11EdgeS005G032082P06AtanShifted.lo = N3.frac (664770050055151201598605491090910954337339361859462788581862202398286591485914256449790407503725017238652253433442506833198726876875438901837353962710756124337650380287589) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G032082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_32df9a2a9e69dab8 : q11EdgeS005G032082P06AtanShifted.hi = N3.frac (132954010011360334695953659307985009502222780982752649078300558264914918905374535974386453937129525807148746431305482949145552047430287013743743627821653699725836188179743) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G032082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P06AtanShifted_exact : atanS q11EdgeS005G032082P06AtanReduced = q11EdgeS005G032082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G032082P06AtanReduced q11EdgeS005G032082P06AtanRatio q11EdgeS005G032082P06AtanIndex q11EdgeS005G032082P06AtanSeries q11EdgeS005G032082P06AtanShifted
    q11EdgeS005G032082P06AtanIndex_exact q11EdgeS005G032082P06AtanRatio_exact q11EdgeS005G032082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G032082P06AtanSeries.lo = N3.frac (-1780073187548906412988486832275018460887693854732217884936506818865282325796062903399376989713928476684449504615658246976661859534919425815371589156512994699) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b4fe53e087d42bc1
  have hBridge9 : q11EdgeS005G032082P06AtanSeries.hi = N3.frac (-1780073187531599960974738718041347702198302950781537025028134543168961896269913887454932701319169847168543324047812448136915719094947117003555760419313019509) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8d23eaf99625fd66
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-1780073187548906412988486832275018460887693854732217884936506818865282325796062903399376989713928476684449504615658246976661859534919425815371589156512994699 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (664770050055151201598605491090910954337339361859462788581862202398286591485914256449790407503725017238652253433442506833198726876875438901837353962710756124337650380287589 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G032082P06AtanSeries.lo) = N3.frac (664770050055151201598605491090910954337339361859462788581862202398286591485914256449790407503725017238652253433442506833198726876875438901837353962710756124337650380287589) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-1780073187531599960974738718041347702198302950781537025028134543168961896269913887454932701319169847168543324047812448136915719094947117003555760419313019509 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (132954010011360334695953659307985009502222780982752649078300558264914918905374535974386453937129525807148746431305482949145552047430287013743743627821653699725836188179743 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G032082P06AtanSeries.hi) = N3.frac (132954010011360334695953659307985009502222780982752649078300558264914918905374535974386453937129525807148746431305482949145552047430287013743743627821653699725836188179743) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G032082P06AtanShifted.lo = N3.frac (664770050055151201598605491090910954337339361859462788581862202398286591485914256449790407503725017238652253433442506833198726876875438901837353962710756124337650380287589) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9fadad0d91e22667
  have hBridge21 : q11EdgeS005G032082P06AtanShifted.hi = N3.frac (132954010011360334695953659307985009502222780982752649078300558264914918905374535974386453937129525807148746431305482949145552047430287013743743627821653699725836188179743) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_32df9a2a9e69dab8
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (664770050055151201598605491090910954337339361859462788581862202398286591485914256449790407503725017238652253433442506833198726876875438901837353962710756124337650380287589 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (664770050055151201598605491090910954337339361859462788581862202398286591485914256449790407503725017238652253433442506833198726876875438901837353962710756124337650380287589 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G032082P06AtanSeries.lo) = q11EdgeS005G032082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (132954010011360334695953659307985009502222780982752649078300558264914918905374535974386453937129525807148746431305482949145552047430287013743743627821653699725836188179743 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (132954010011360334695953659307985009502222780982752649078300558264914918905374535974386453937129525807148746431305482949145552047430287013743743627821653699725836188179743 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G032082P06AtanSeries.hi) = q11EdgeS005G032082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G032082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_b0c1a1eab5e84dec : q11EdgeS005G032082P06AtanPositive.lo = N3.frac (432509197470585391133464520083260070012655949826132276651381627444865773335462906716253339707887255235006449515907727363604184658129578596781250805250000210027213609968353) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G032082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_940344fd0ee5fd54 : q11EdgeS005G032082P06AtanPositive.hi = N3.frac (2162545987354577427557485032326049410921059671206787963346065244764142861749661803419173352399767613883056154361023224464367198514115169875800447262773820036371396433039771) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G032082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P06AtanPositive_exact : atanP q11EdgeS005G032082P06AtanMagnitude = q11EdgeS005G032082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G032082P06AtanMagnitude q11EdgeS005G032082P06AtanReduced q11EdgeS005G032082P06AtanShifted q11EdgeS005G032082P06AtanPositive
    q11EdgeS005G032082P06AtanReduced_exact q11EdgeS005G032082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082P06AtanMagnitude = N3.frac (2118269233229418993773) (819971206410000000000) := by simp only [q11EdgeS005G032082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (819971206410000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 819971206410000000000 < (2118269233229418993773 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G032082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G032082P06AtanShifted.lo = N3.frac (664770050055151201598605491090910954337339361859462788581862202398286591485914256449790407503725017238652253433442506833198726876875438901837353962710756124337650380287589) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9fadad0d91e22667
  have hBridge24 : q11EdgeS005G032082P06AtanShifted.hi = N3.frac (132954010011360334695953659307985009502222780982752649078300558264914918905374535974386453937129525807148746431305482949145552047430287013743743627821653699725836188179743) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_32df9a2a9e69dab8
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) - (132954010011360334695953659307985009502222780982752649078300558264914918905374535974386453937129525807148746431305482949145552047430287013743743627821653699725836188179743 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (432509197470585391133464520083260070012655949826132276651381627444865773335462906716253339707887255235006449515907727363604184658129578596781250805250000210027213609968353 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G032082P06AtanShifted.hi) = N3.frac (432509197470585391133464520083260070012655949826132276651381627444865773335462906716253339707887255235006449515907727363604184658129578596781250805250000210027213609968353) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (664770050055151201598605491090910954337339361859462788581862202398286591485914256449790407503725017238652253433442506833198726876875438901837353962710756124337650380287589 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2162545987354577427557485032326049410921059671206787963346065244764142861749661803419173352399767613883056154361023224464367198514115169875800447262773820036371396433039771 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G032082P06AtanShifted.lo) = N3.frac (2162545987354577427557485032326049410921059671206787963346065244764142861749661803419173352399767613883056154361023224464367198514115169875800447262773820036371396433039771) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G032082P06AtanPositive.lo = N3.frac (432509197470585391133464520083260070012655949826132276651381627444865773335462906716253339707887255235006449515907727363604184658129578596781250805250000210027213609968353) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b0c1a1eab5e84dec
  have hBridge46 : q11EdgeS005G032082P06AtanPositive.hi = N3.frac (2162545987354577427557485032326049410921059671206787963346065244764142861749661803419173352399767613883056154361023224464367198514115169875800447262773820036371396433039771) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_940344fd0ee5fd54
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (432509197470585391133464520083260070012655949826132276651381627444865773335462906716253339707887255235006449515907727363604184658129578596781250805250000210027213609968353 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (432509197470585391133464520083260070012655949826132276651381627444865773335462906716253339707887255235006449515907727363604184658129578596781250805250000210027213609968353 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G032082P06AtanShifted.hi) = q11EdgeS005G032082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2162545987354577427557485032326049410921059671206787963346065244764142861749661803419173352399767613883056154361023224464367198514115169875800447262773820036371396433039771 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2162545987354577427557485032326049410921059671206787963346065244764142861749661803419173352399767613883056154361023224464367198514115169875800447262773820036371396433039771 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G032082P06AtanShifted.lo) = q11EdgeS005G032082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G032082P06AtanValue_exact : atanI q11EdgeS005G032082P06AtanArgument = q11EdgeS005G032082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G032082P06AtanArgument q11EdgeS005G032082P06AtanMagnitude q11EdgeS005G032082P06AtanPositive q11EdgeS005G032082P06AtanValue
    q11EdgeS005G032082P06AtanMagnitude_exact q11EdgeS005G032082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082P06AtanArgument = N3.frac (-2118269233229418993773) (819971206410000000000) := by simp only [q11EdgeS005G032082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (819971206410000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-2118269233229418993773 : Int) * 1 < (0 : Int) * 819971206410000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G032082P06AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G032082P06AtanPositive.lo = N3.frac (432509197470585391133464520083260070012655949826132276651381627444865773335462906716253339707887255235006449515907727363604184658129578596781250805250000210027213609968353) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b0c1a1eab5e84dec
  have hBridge10 : q11EdgeS005G032082P06AtanPositive.hi = N3.frac (2162545987354577427557485032326049410921059671206787963346065244764142861749661803419173352399767613883056154361023224464367198514115169875800447262773820036371396433039771) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_940344fd0ee5fd54
  have hBridge11 : (-q11EdgeS005G032082P06AtanPositive.hi) = N3.frac (-2162545987354577427557485032326049410921059671206787963346065244764142861749661803419173352399767613883056154361023224464367198514115169875800447262773820036371396433039771) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (2162545987354577427557485032326049410921059671206787963346065244764142861749661803419173352399767613883056154361023224464367198514115169875800447262773820036371396433039771) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-1321023971979 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (-2162545987354577427557485032326049410921059671206787963346065244764142861749661803419173352399767613883056154361023224464367198514115169875800447262773820036371396433039771 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 794839249841380977250854352825583389035613653203326323157970086814646519631203490971014229065930370389469299537455999926495444965090780729069205498706383422241200043720704 rfl
  have hInt14 : (-2162545987354577427557485032326049410921059671206787963346065244764142861749661803419173352399767613883056154361023224464367198514115169875800447262773820036371396433039771 : Int) * 1099511627776 < ((-1321023971979 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1005086042305612559550221451539641266867690069501872083119799196338311816050541691215471382614005576373979073100800145076070367060170541659690359018669616577758799956279295 rfl
  have hBridge15 : (rdn (-q11EdgeS005G032082P06AtanPositive.hi)) = N3.frac (-1321023971979) 1099511627776 := root129_rdn_cert (-1321023971979 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G032082P06AtanPositive.lo) = N3.frac (-432509197470585391133464520083260070012655949826132276651381627444865773335462906716253339707887255235006449515907727363604184658129578596781250805250000210027213609968353) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (432509197470585391133464520083260070012655949826132276651381627444865773335462906716253339707887255235006449515907727363604184658129578596781250805250000210027213609968353) (((859165191650390625 * 2 ^ 507 : Nat) : Int)))
  have hInt17 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((-1321023971977 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (-432509197470585391133464520083260070012655949826132276651381627444865773335462906716253339707887255235006449515907727363604184658129578596781250805250000210027213609968353 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 161925398449082886116146555177049537724936678669458087156193850784775545715142192619766379087785837051805005557906708966586680603304768758580726066582086446035013124227071 rfl
  have hInt19 : (-432509197470585391133464520083260070012655949826132276651381627444865773335462906716253339707887255235006449515907727363604184658129578596781250805250000210027213609968353 : Int) * 1099511627776 ≤ (-1321023971977 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 198059659980315821244068605695995393455724065871581594099360005845816121421206843817530743248201352300884668969744520033926481801747495719171186836893113553964986875772928 rfl
  have hBridge20 : (rup (-q11EdgeS005G032082P06AtanPositive.lo)) = N3.frac (-1321023971977) 1099511627776 := root129_rup_cert (-1321023971977 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G032082P06AtanValue.lo = N3.frac (-1321023971979) (1099511627776) := by simp only [q11EdgeS005G032082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G032082P06AtanValue.hi = N3.frac (-1321023971977) (1099511627776) := by simp only [q11EdgeS005G032082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1321023971979 : Int) * 1099511627776 = (-1321023971979 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G032082P06AtanPositive.hi)) = q11EdgeS005G032082P06AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1321023971977 : Int) * 1099511627776 = (-1321023971977 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G032082P06AtanPositive.lo)) = q11EdgeS005G032082P06AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G032082P06 : EV := ⟨⟨((235593857209 : Rat) / 549755813888), ((471187714429 : Rat) / 1099511627776)⟩, ⟨((291061972497 : Rat) / 2199023255552), ((145530986257 : Rat) / 1099511627776)⟩, ⟨((-1321023971979 : Rat) / 1099511627776), ((-1321023971977 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G032082P06AtU_exact : edge q11EdgeS005G032082P06U q11EdgeS005G032082Y = q11EdgeS005G032082P06 := by
  refine q11Edge082_exact q11EdgeS005G032082P06U q11EdgeS005G032082Y q11EdgeS005G032082P06LogArgument q11EdgeS005G032082P06AtanArgument q11EdgeS005G032082P06LogValue q11EdgeS005G032082P06AtanValue q11EdgeS005G032082P06
    q11EdgeS005G032082P06LogArgument_exact q11EdgeS005G032082P06AtanArgument_exact q11EdgeS005G032082P06LogValue_exact q11EdgeS005G032082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082P06U = N3.frac (-6354807699688256981319) (5969507650572297845000) := by simp only [q11EdgeS005G032082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-6354807699688256981319 : Int) * 1 < (0 : Int) * 5969507650572297845000 := by decide +kernel
  have hBridge19 : q11EdgeS005G032082P06U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (5213543799626461 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 5213543799626461 ≤ (2148396174000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G032082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G032082P06LogValue.lo = N3.frac (291061972497) (1099511627776) := by simp only [q11EdgeS005G032082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G032082P06LogValue.hi = N3.frac (145530986257) (549755813888) := by simp only [q11EdgeS005G032082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (291061972497 : Int) * (2199023255552 : Int) = (291061972497 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P06LogValue.lo) = N3.frac (291061972497) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (145530986257 : Int) * (1099511627776 : Int) = (145530986257 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P06LogValue.hi) = N3.frac (145530986257) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G032082P06AtanValue.lo = N3.frac (-1321023971979) (1099511627776) := by simp only [q11EdgeS005G032082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G032082P06AtanValue.hi = N3.frac (-1321023971977) (1099511627776) := by simp only [q11EdgeS005G032082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((145530986257 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-953980641519 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P06LogValue.hi) - (1 : Rat)) = N3.frac (-953980641519) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (6563543073902032621528646942720000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-6354807699688256981319 : Int) * (-953980641519 : Int) * (6563543073902032621528646942720000 : Int) = (6062363526078484091349630018783561 : Int) * 5969507650572297845000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G032082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P06LogValue.hi) - (1 : Rat))) = N3.frac (6062363526078484091349630018783561) (6563543073902032621528646942720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (5213543799626461 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (44784000231318454022438912 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (2148396174000000 : Int) * (-1321023971979 : Int) * (44784000231318454022438912 : Int) = (-22172522243452865690203125 : Int) * 5213543799626461 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G032082Y * q11EdgeS005G032082P06AtanValue.lo) = N3.frac (-22172522243452865690203125) (44784000231318454022438912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (6563543073902032621528646942720000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (44784000231318454022438912 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (6563543073902032621528646942720000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((6062363526078484091349630018783561 : Int) * 44784000231318454022438912 + (-22172522243452865690203125 : Int) * 6563543073902032621528646942720000) * (6563543073902032621528646942720000 : Int) = (2812758666078032095793460018783561 : Int) * 6563543073902032621528646942720000 * 44784000231318454022438912 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G032082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G032082Y * q11EdgeS005G032082P06AtanValue.lo)) = N3.frac (2812758666078032095793460018783561) (6563543073902032621528646942720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((291061972497 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1907961283055 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1907961283055) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (2625417229560813048611458777088000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-6354807699688256981319 : Int) * (-1907961283055 : Int) * (2625417229560813048611458777088000 : Int) = (2424945410452999982718792081249909 : Int) * 5969507650572297845000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G032082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P06LogValue.lo) - (1 : Rat))) = N3.frac (2424945410452999982718792081249909) (2625417229560813048611458777088000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (5213543799626461 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (44784000231318454022438912 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (2148396174000000 : Int) * (-1321023971977 : Int) * (44784000231318454022438912 : Int) = (-22172522243419296999984375 : Int) * 5213543799626461 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G032082Y * q11EdgeS005G032082P06AtanValue.hi) = N3.frac (-22172522243419296999984375) (44784000231318454022438912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2625417229560813048611458777088000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (44784000231318454022438912 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (2625417229560813048611458777088000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((2424945410452999982718792081249909 : Int) * 44784000231318454022438912 + (-22172522243419296999984375 : Int) * 2625417229560813048611458777088000) * (2625417229560813048611458777088000 : Int) = (1125103466454787115391708081249909 : Int) * 2625417229560813048611458777088000 * 44784000231318454022438912 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G032082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G032082Y * q11EdgeS005G032082P06AtanValue.hi)) = N3.frac (1125103466454787115391708081249909) (2625417229560813048611458777088000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (6563543073902032621528646942720000 : Nat) := by decide +kernel
  have hInt79 : (471187714418 : Int) * 6563543073902032621528646942720000 ≤ (2812758666078032095793460018783561 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (2812758666078032095793460018783561 : Int) * 1099511627776 < ((471187714418 : Int)+1) * 6563543073902032621528646942720000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G032082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G032082Y * q11EdgeS005G032082P06AtanValue.lo))) = N3.frac (471187714418) 1099511627776 := root129_rdn_cert (471187714418 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2625417229560813048611458777088000 : Nat) := by decide +kernel
  have hInt83 : ((471187714429 : Int)-1) * 2625417229560813048611458777088000 < (1125103466454787115391708081249909 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (1125103466454787115391708081249909 : Int) * 1099511627776 ≤ (471187714429 : Int) * 2625417229560813048611458777088000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G032082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G032082Y * q11EdgeS005G032082P06AtanValue.hi))) = N3.frac (471187714429) 1099511627776 := root129_rup_cert (471187714429 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G032082P06.g.lo = N3.frac (235593857209) (549755813888) := by simp only [q11EdgeS005G032082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (471187714418 : Int) * 549755813888 = (235593857209 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G032082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G032082Y * q11EdgeS005G032082P06AtanValue.lo))) = q11EdgeS005G032082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G032082P06.g.hi = N3.frac (471187714429) (1099511627776) := by simp only [q11EdgeS005G032082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (471187714429 : Int) * 1099511627776 = (471187714429 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G032082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G032082Y * q11EdgeS005G032082P06AtanValue.hi))) = q11EdgeS005G032082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G032082P06.l.lo = N3.frac (291061972497) (2199023255552) := by simp only [q11EdgeS005G032082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (291061972497 : Int) * 2199023255552 = (291061972497 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P06LogValue.lo) = q11EdgeS005G032082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G032082P06.l.hi = N3.frac (145530986257) (1099511627776) := by simp only [q11EdgeS005G032082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (145530986257 : Int) * 1099511627776 = (145530986257 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P06LogValue.hi) = q11EdgeS005G032082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G032082P06.a.lo = N3.frac (-1321023971979) (1099511627776) := by simp only [q11EdgeS005G032082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-1321023971979 : Int) * 1099511627776 = (-1321023971979 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G032082P06AtanValue.lo = q11EdgeS005G032082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G032082P06.a.hi = N3.frac (-1321023971977) (1099511627776) := by simp only [q11EdgeS005G032082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-1321023971977 : Int) * 1099511627776 = (-1321023971977 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G032082P06AtanValue.hi = q11EdgeS005G032082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G032082P06_exact : edge (q11EdgeS005G032082X - pinnedEdge 6) q11EdgeS005G032082Y = q11EdgeS005G032082P06 := by
  rw [q11EdgeS005G032082P06U_exact]
  exact q11EdgeS005G032082P06AtU_exact

end Li2Lean.P0.Q11Data
end
