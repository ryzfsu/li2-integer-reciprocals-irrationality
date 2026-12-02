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

def q11EdgeS005G032082P07U : Rat := ((-887624519501224276493 : Rat) / 746188456321537230625)
def q11EdgeS005G032082P07LogArgument : Rat := ((882426897214673610695684101579931312379049 : Rat) / 556797212347518675436555520677994437890625)
def q11EdgeS005G032082P07AtanArgument : Rat := ((-887624519501224276493 : Rat) / 307489202403750000000)
theorem q11EdgeS005G032082P07U_exact : q11EdgeS005G032082X - pinnedEdge 7 = q11EdgeS005G032082P07U := by
  have hBridge1 : q11EdgeS005G032082X = N3.frac (-385300049115959136319) (5969507650572297845000) := by simp only [q11EdgeS005G032082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (746188456321537230625 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-385300049115959136319 : Int) * 32 - (36 : Int) * 5969507650572297845000) * (746188456321537230625 : Int) = (-887624519501224276493 : Int) * 5969507650572297845000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G032082X - pinnedEdge 7) = N3.frac (-887624519501224276493) (746188456321537230625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G032082P07U = N3.frac (-887624519501224276493) (746188456321537230625) := by simp only [q11EdgeS005G032082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (746188456321537230625 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (746188456321537230625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-887624519501224276493 : Int) * 746188456321537230625 = (-887624519501224276493 : Int) * 746188456321537230625 := by decide +kernel
  have hBridge12 : (q11EdgeS005G032082X - pinnedEdge 7) = q11EdgeS005G032082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G032082P07LogArgument_exact : q11EdgeS005G032082P07U ^ 2 + q11EdgeS005G032082Y ^ 2 = q11EdgeS005G032082P07LogArgument := by
  have hBridge1 : q11EdgeS005G032082P07U = N3.frac (-887624519501224276493) (746188456321537230625) := by simp only [q11EdgeS005G032082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (746188456321537230625 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (746188456321537230625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (556797212347518675436555520677994437890625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-887624519501224276493 : Int) * (-887624519501224276493 : Int) * (556797212347518675436555520677994437890625 : Int) = (787877287619779275917670039079931312379049 : Int) * 746188456321537230625 * 746188456321537230625 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082P07U * q11EdgeS005G032082P07U) = N3.frac (787877287619779275917670039079931312379049) (556797212347518675436555520677994437890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P07U ^ 2) = (q11EdgeS005G032082P07U * q11EdgeS005G032082P07U) := pow_two q11EdgeS005G032082P07U
  have hBridge8 : (q11EdgeS005G032082P07U ^ 2) = N3.frac (787877287619779275917670039079931312379049) (556797212347518675436555520677994437890625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082Y = N3.frac (2148396174000000) (5213543799626461) := by simp only [q11EdgeS005G032082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (5213543799626461 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (5213543799626461 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (27181038950623516125123131384521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2148396174000000 : Int) * (2148396174000000 : Int) * (27181038950623516125123131384521 : Int) = (4615606120457838276000000000000 : Int) * 5213543799626461 * 5213543799626461 := by decide +kernel
  have hBridge14 : (q11EdgeS005G032082Y * q11EdgeS005G032082Y) = N3.frac (4615606120457838276000000000000) (27181038950623516125123131384521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G032082Y ^ 2) = (q11EdgeS005G032082Y * q11EdgeS005G032082Y) := pow_two q11EdgeS005G032082Y
  have hBridge16 : (q11EdgeS005G032082Y ^ 2) = N3.frac (4615606120457838276000000000000) (27181038950623516125123131384521) := hBridge15.trans hBridge14
  have hInt17 : (556797212347518675436555520677994437890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (27181038950623516125123131384521 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (556797212347518675436555520677994437890625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((787877287619779275917670039079931312379049 : Int) * 27181038950623516125123131384521 + (4615606120457838276000000000000 : Int) * 556797212347518675436555520677994437890625) * (556797212347518675436555520677994437890625 : Int) = (882426897214673610695684101579931312379049 : Int) * 556797212347518675436555520677994437890625 * 27181038950623516125123131384521 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G032082P07U ^ 2) + (q11EdgeS005G032082Y ^ 2)) = N3.frac (882426897214673610695684101579931312379049) (556797212347518675436555520677994437890625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G032082P07LogArgument = N3.frac (882426897214673610695684101579931312379049) (556797212347518675436555520677994437890625) := by simp only [q11EdgeS005G032082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (556797212347518675436555520677994437890625 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (556797212347518675436555520677994437890625 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (882426897214673610695684101579931312379049 : Int) * 556797212347518675436555520677994437890625 = (882426897214673610695684101579931312379049 : Int) * 556797212347518675436555520677994437890625 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G032082P07U ^ 2) + (q11EdgeS005G032082Y ^ 2)) = q11EdgeS005G032082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G032082P07AtanArgument_exact : q11EdgeS005G032082P07U / q11EdgeS005G032082Y = q11EdgeS005G032082P07AtanArgument := by
  have hBridge1 : q11EdgeS005G032082P07U = N3.frac (-887624519501224276493) (746188456321537230625) := by simp only [q11EdgeS005G032082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082Y = N3.frac (2148396174000000) (5213543799626461) := by simp only [q11EdgeS005G032082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (746188456321537230625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5213543799626461 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (307489202403750000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2148396174000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-887624519501224276493 : Int) * 5213543799626461 * (307489202403750000000 : Int) = (-887624519501224276493 : Int) * 746188456321537230625 * (2148396174000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082P07U / q11EdgeS005G032082Y) = N3.frac (-887624519501224276493) (307489202403750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G032082P07AtanArgument = N3.frac (-887624519501224276493) (307489202403750000000) := by simp only [q11EdgeS005G032082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (307489202403750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (307489202403750000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-887624519501224276493 : Int) * 307489202403750000000 = (-887624519501224276493 : Int) * 307489202403750000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G032082P07U / q11EdgeS005G032082Y) = q11EdgeS005G032082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G032082P07LogK : Int := 1
def q11EdgeS005G032082P07LogDown : Rat := ((871267503351 : Rat) / 1099511627776)
def q11EdgeS005G032082P07LogUp : Rat := ((108908437919 : Rat) / 137438953472)
def q11EdgeS005G032082P07LogY : Rat := ((-228244124425 : Rat) / 1970779131127)
theorem q11EdgeS005G032082P07LogK_exact : logRed q11EdgeS005G032082P07LogArgument = q11EdgeS005G032082P07LogK := by
  have hBridge1 : q11EdgeS005G032082P07LogArgument = N3.frac (882426897214673610695684101579931312379049) (556797212347518675436555520677994437890625) := by simp only [q11EdgeS005G032082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (556797212347518675436555520677994437890625 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (63196444198764894076578596260674483280949 : Int) * 882426897214673610695684101579931312379049 + (-100155390387462099875823652242359525903356 : Int) * 556797212347518675436555520677994437890625 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G032082P07LogArgument.num = (882426897214673610695684101579931312379049 : Int) ∧ q11EdgeS005G032082P07LogArgument.den = (556797212347518675436555520677994437890625 : Nat) := N3.canonical hInt2 (63196444198764894076578596260674483280949) (-100155390387462099875823652242359525903356) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 882426897214673610695684101579931312379049 := by decide +kernel
  have hInt6 : (882426897214673610695684101579931312379049 : Nat) < 2 ^ (139 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 882426897214673610695684101579931312379049 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 556797212347518675436555520677994437890625 := by decide +kernel
  have hInt9 : (556797212347518675436555520677994437890625 : Nat) < 2 ^ (138 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 556797212347518675436555520677994437890625 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (556797212347518675436555520677994437890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1113594424695037350873111041355988875781250 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (882426897214673610695684101579931312379049 : Int) * 1 * (1113594424695037350873111041355988875781250 : Int) = (882426897214673610695684101579931312379049 : Int) * 556797212347518675436555520677994437890625 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G032082P07LogArgument / pow2z (1 : Int)) = N3.frac (882426897214673610695684101579931312379049) (1113594424695037350873111041355988875781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1113594424695037350873111041355988875781250 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (882426897214673610695684101579931312379049 : Int) * 3 ≤ (4 : Int) * 1113594424695037350873111041355988875781250 := by decide +kernel
  have hBridge42 : (q11EdgeS005G032082P07LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (1113594424695037350873111041355988875781250 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 1113594424695037350873111041355988875781250 ≤ (882426897214673610695684101579931312379049 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G032082P07LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 138 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G032082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G032082P07LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 882426897214673610695684101579931312379049 : Int) - (Nat.log2 556797212347518675436555520677994437890625 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G032082P07LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G032082P07LogDown_exact : rdn (q11EdgeS005G032082P07LogArgument / pow2z q11EdgeS005G032082P07LogK) = q11EdgeS005G032082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G032082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G032082P07LogK]
  have hBridge8 : pow2z q11EdgeS005G032082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082P07LogArgument = N3.frac (882426897214673610695684101579931312379049) (556797212347518675436555520677994437890625) := by simp only [q11EdgeS005G032082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (556797212347518675436555520677994437890625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1113594424695037350873111041355988875781250 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (882426897214673610695684101579931312379049 : Int) * 1 * (1113594424695037350873111041355988875781250 : Int) = (882426897214673610695684101579931312379049 : Int) * 556797212347518675436555520677994437890625 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082P07LogArgument / pow2z q11EdgeS005G032082P07LogK) = N3.frac (882426897214673610695684101579931312379049) (1113594424695037350873111041355988875781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1113594424695037350873111041355988875781250 : Nat) := by decide +kernel
  have hInt17 : (871267503351 : Int) * 1113594424695037350873111041355988875781250 ≤ (882426897214673610695684101579931312379049 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (882426897214673610695684101579931312379049 : Int) * 1099511627776 < ((871267503351 : Int)+1) * 1113594424695037350873111041355988875781250 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G032082P07LogArgument / pow2z q11EdgeS005G032082P07LogK)) = N3.frac (871267503351) 1099511627776 := root129_rdn_cert (871267503351 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G032082P07LogDown = N3.frac (871267503351) (1099511627776) := by simp only [q11EdgeS005G032082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (871267503351 : Int) * 1099511627776 = (871267503351 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G032082P07LogArgument / pow2z q11EdgeS005G032082P07LogK)) = q11EdgeS005G032082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G032082P07LogUp_exact : rup (q11EdgeS005G032082P07LogArgument / pow2z q11EdgeS005G032082P07LogK) = q11EdgeS005G032082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G032082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G032082P07LogK]
  have hBridge8 : pow2z q11EdgeS005G032082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082P07LogArgument = N3.frac (882426897214673610695684101579931312379049) (556797212347518675436555520677994437890625) := by simp only [q11EdgeS005G032082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (556797212347518675436555520677994437890625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1113594424695037350873111041355988875781250 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (882426897214673610695684101579931312379049 : Int) * 1 * (1113594424695037350873111041355988875781250 : Int) = (882426897214673610695684101579931312379049 : Int) * 556797212347518675436555520677994437890625 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082P07LogArgument / pow2z q11EdgeS005G032082P07LogK) = N3.frac (882426897214673610695684101579931312379049) (1113594424695037350873111041355988875781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1113594424695037350873111041355988875781250 : Nat) := by decide +kernel
  have hInt17 : ((871267503352 : Int)-1) * 1113594424695037350873111041355988875781250 < (882426897214673610695684101579931312379049 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (882426897214673610695684101579931312379049 : Int) * 1099511627776 ≤ (871267503352 : Int) * 1113594424695037350873111041355988875781250 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G032082P07LogArgument / pow2z q11EdgeS005G032082P07LogK)) = N3.frac (871267503352) 1099511627776 := root129_rup_cert (871267503352 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G032082P07LogUp = N3.frac (108908437919) (137438953472) := by simp only [q11EdgeS005G032082P07LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (871267503352 : Int) * 137438953472 = (108908437919 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G032082P07LogArgument / pow2z q11EdgeS005G032082P07LogK)) = q11EdgeS005G032082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G032082P07LogY_exact : logCoordinate q11EdgeS005G032082P07LogDown = q11EdgeS005G032082P07LogY := by
  have hBridge1 : q11EdgeS005G032082P07LogDown = N3.frac (871267503351) (1099511627776) := by simp only [q11EdgeS005G032082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((871267503351 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-228244124425 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G032082P07LogDown - (1 : Rat)) = N3.frac (-228244124425) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((871267503351 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1970779131127 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G032082P07LogDown + (1 : Rat)) = N3.frac (1970779131127) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1970779131127 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1970779131127 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-228244124425 : Int) * 1099511627776 * (1970779131127 : Int) = (-228244124425 : Int) * 1099511627776 * (1970779131127 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G032082P07LogDown - (1 : Rat)) / (q11EdgeS005G032082P07LogDown + (1 : Rat))) = N3.frac (-228244124425) (1970779131127) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G032082P07LogDown = ((q11EdgeS005G032082P07LogDown - (1 : Rat)) / (q11EdgeS005G032082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G032082P07LogDown = N3.frac (-228244124425) (1970779131127) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G032082P07LogY = N3.frac (-228244124425) (1970779131127) := by simp only [q11EdgeS005G032082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1970779131127 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1970779131127 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-228244124425 : Int) * 1970779131127 = (-228244124425 : Int) * 1970779131127 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G032082P07LogDown = q11EdgeS005G032082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G032082P07LogH0 : Rat := ((615270200265713972010955047280325199207873968323082881614607032712620237773096964444526046388109389318290559421179508578467132 : Rat) / 612509434863803205334201363211513024956046068142999057285535926763514122217721286516021819564791587534392450423091674947642757)
def q11EdgeS005G032082P07LogH1 : Rat := ((52994437974773936660619590778436496497821871390483705948790675314947949865484082164654332079432901511 : Rat) / 157701880899143849111827271348803741708261416663447965956223699731817901606583044951383806510540876533)
def q11EdgeS005G032082P07LogH2 : Rat := ((40996374244994807219018509949964306576816375119081786166767246032683213312352 : Rat) / 203016327778345048846871965012703890318681427894283718931450207951614764827385)
def q11EdgeS005G032082P07LogH3 : Rat := ((1509188288103155494505810316112746191874056075034959 : Rat) / 10454061577353879707464586526864197543199702801792213)
def q11EdgeS005G032082P07LogH4 : Rat := ((43192532643553437597417044 : Rat) / 384513067984883612968722771)
def q11EdgeS005G032082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G032082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G032082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G032082P07LogP1 : Rat := ((52095380334534881580625 : Rat) / 3883970383685693060290129)
def q11EdgeS005G032082P07LogP2 : Rat := ((2713928652199843670308907019162791898375390625 : Rat) / 15085225941347589765461163819428856483693654836641)
def q11EdgeS005G032082P07LogP3 : Rat := ((141383145337142492227277142696880599775585802609983942057101806640625 : Rat) / 58590570787401168498375747478413821159792619882910164193780723795559816689)
def q11EdgeS005G032082P07LogP4 : Rat := ((7365408729231260029584306392782163095520818605082626681482674424035257258811230621337890625 : Rat) / 227564041701506275774642527198850998136019360264715679590510389223402455420754754619601452396162881)
def q11EdgeS005G032082P07LogP5 : Rat := ((383703769068605736146286922455358816937441432534641500780656702169729369237785571822506003777910580539703369140625 : Rat) / 883851998360466385763638330752544047555622031952379592042620384940135818495990312432931918563912824724953030913552200501649)
def q11EdgeS005G032082P07LogP6 : Rat := ((19989193785423556842126054507417150350103981642746979308686362155823494340574403760077514805939934034307867035701046009123325347900390625 : Rat) / 3432854985193467181972358390480172538391202173261426845133270050077114707863603033606841105504521609193201988094246346120896560399194224235282922721)
theorem q11EdgeS005G032082P07LogH6_exact : hsum (q11EdgeS005G032082P07LogY ^ 2) 6 0 = q11EdgeS005G032082P07LogH6 := by
  have hBridge1 : q11EdgeS005G032082P07LogY = N3.frac (-228244124425) (1970779131127) := by simp only [q11EdgeS005G032082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1970779131127 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1970779131127 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3883970383685693060290129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-228244124425 : Int) * (-228244124425 : Int) * (3883970383685693060290129 : Int) = (52095380334534881580625 : Int) * 1970779131127 * 1970779131127 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082P07LogY * q11EdgeS005G032082P07LogY) = N3.frac (52095380334534881580625) (3883970383685693060290129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P07LogY ^ 2) = (q11EdgeS005G032082P07LogY * q11EdgeS005G032082P07LogY) := pow_two q11EdgeS005G032082P07LogY
  have hBridge8 : (q11EdgeS005G032082P07LogY ^ 2) = N3.frac (52095380334534881580625) (3883970383685693060290129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082P07LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G032082P07LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G032082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G032082P07LogH5_exact : hsum (q11EdgeS005G032082P07LogY ^ 2) 5 1 = q11EdgeS005G032082P07LogH5 := by
  have hBridge1 : q11EdgeS005G032082P07LogY = N3.frac (-228244124425) (1970779131127) := by simp only [q11EdgeS005G032082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1970779131127 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1970779131127 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3883970383685693060290129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-228244124425 : Int) * (-228244124425 : Int) * (3883970383685693060290129 : Int) = (52095380334534881580625 : Int) * 1970779131127 * 1970779131127 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082P07LogY * q11EdgeS005G032082P07LogY) = N3.frac (52095380334534881580625) (3883970383685693060290129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P07LogY ^ 2) = (q11EdgeS005G032082P07LogY * q11EdgeS005G032082P07LogY) := pow_two q11EdgeS005G032082P07LogY
  have hBridge8 : (q11EdgeS005G032082P07LogY ^ 2) = N3.frac (52095380334534881580625) (3883970383685693060290129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082P07LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G032082P07LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G032082P07LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G032082P07LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3883970383685693060290129 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (52095380334534881580625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3883970383685693060290129 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G032082P07LogY ^ 2) * q11EdgeS005G032082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G032082P07LogY ^ 2) * q11EdgeS005G032082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G032082P07LogY ^ 2) * q11EdgeS005G032082P07LogH6)) = q11EdgeS005G032082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G032082P07LogY ^ 2) 5 0 q11EdgeS005G032082P07LogH6 q11EdgeS005G032082P07LogH5 q11EdgeS005G032082P07LogH6_exact hBridge32
theorem q11EdgeS005G032082P07LogH4_exact : hsum (q11EdgeS005G032082P07LogY ^ 2) 4 2 = q11EdgeS005G032082P07LogH4 := by
  have hBridge1 : q11EdgeS005G032082P07LogY = N3.frac (-228244124425) (1970779131127) := by simp only [q11EdgeS005G032082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1970779131127 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1970779131127 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3883970383685693060290129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-228244124425 : Int) * (-228244124425 : Int) * (3883970383685693060290129 : Int) = (52095380334534881580625 : Int) * 1970779131127 * 1970779131127 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082P07LogY * q11EdgeS005G032082P07LogY) = N3.frac (52095380334534881580625) (3883970383685693060290129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P07LogY ^ 2) = (q11EdgeS005G032082P07LogY * q11EdgeS005G032082P07LogY) := pow_two q11EdgeS005G032082P07LogY
  have hBridge8 : (q11EdgeS005G032082P07LogY ^ 2) = N3.frac (52095380334534881580625) (3883970383685693060290129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082P07LogH4 = N3.frac (43192532643553437597417044) (384513067984883612968722771) := by simp only [q11EdgeS005G032082P07LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G032082P07LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G032082P07LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3883970383685693060290129 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (42723674220542623663191419 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (52095380334534881580625 : Int) * (1 : Int) * (42723674220542623663191419 : Int) = (52095380334534881580625 : Int) * 3883970383685693060290129 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G032082P07LogY ^ 2) * q11EdgeS005G032082P07LogH5) = N3.frac (52095380334534881580625) (42723674220542623663191419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (42723674220542623663191419 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (384513067984883612968722771 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 42723674220542623663191419 + (52095380334534881580625 : Int) * 9) * (384513067984883612968722771 : Int) = (43192532643553437597417044 : Int) * 9 * 42723674220542623663191419 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G032082P07LogY ^ 2) * q11EdgeS005G032082P07LogH5)) = N3.frac (43192532643553437597417044) (384513067984883612968722771) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (384513067984883612968722771 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (384513067984883612968722771 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (43192532643553437597417044 : Int) * 384513067984883612968722771 = (43192532643553437597417044 : Int) * 384513067984883612968722771 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G032082P07LogY ^ 2) * q11EdgeS005G032082P07LogH5)) = q11EdgeS005G032082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G032082P07LogY ^ 2) 4 1 q11EdgeS005G032082P07LogH5 q11EdgeS005G032082P07LogH4 q11EdgeS005G032082P07LogH5_exact hBridge32
theorem q11EdgeS005G032082P07LogH3_exact : hsum (q11EdgeS005G032082P07LogY ^ 2) 3 3 = q11EdgeS005G032082P07LogH3 := by
  have hBridge1 : q11EdgeS005G032082P07LogY = N3.frac (-228244124425) (1970779131127) := by simp only [q11EdgeS005G032082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1970779131127 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1970779131127 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3883970383685693060290129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-228244124425 : Int) * (-228244124425 : Int) * (3883970383685693060290129 : Int) = (52095380334534881580625 : Int) * 1970779131127 * 1970779131127 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082P07LogY * q11EdgeS005G032082P07LogY) = N3.frac (52095380334534881580625) (3883970383685693060290129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P07LogY ^ 2) = (q11EdgeS005G032082P07LogY * q11EdgeS005G032082P07LogY) := pow_two q11EdgeS005G032082P07LogY
  have hBridge8 : (q11EdgeS005G032082P07LogY ^ 2) = N3.frac (52095380334534881580625) (3883970383685693060290129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082P07LogH3 = N3.frac (1509188288103155494505810316112746191874056075034959) (10454061577353879707464586526864197543199702801792213) := by simp only [q11EdgeS005G032082P07LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G032082P07LogH4 = N3.frac (43192532643553437597417044) (384513067984883612968722771) := by simp only [q11EdgeS005G032082P07LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3883970383685693060290129 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (384513067984883612968722771 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1493437368193411386780655218123456791885671828827459 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (52095380334534881580625 : Int) * (43192532643553437597417044 : Int) * (1493437368193411386780655218123456791885671828827459 : Int) = (2250131415677729675022156855612771426912035172500 : Int) * 3883970383685693060290129 * 384513067984883612968722771 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G032082P07LogY ^ 2) * q11EdgeS005G032082P07LogH4) = N3.frac (2250131415677729675022156855612771426912035172500) (1493437368193411386780655218123456791885671828827459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1493437368193411386780655218123456791885671828827459 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (10454061577353879707464586526864197543199702801792213 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1493437368193411386780655218123456791885671828827459 + (2250131415677729675022156855612771426912035172500 : Int) * 7) * (10454061577353879707464586526864197543199702801792213 : Int) = (1509188288103155494505810316112746191874056075034959 : Int) * 7 * 1493437368193411386780655218123456791885671828827459 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G032082P07LogY ^ 2) * q11EdgeS005G032082P07LogH4)) = N3.frac (1509188288103155494505810316112746191874056075034959) (10454061577353879707464586526864197543199702801792213) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10454061577353879707464586526864197543199702801792213 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (10454061577353879707464586526864197543199702801792213 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1509188288103155494505810316112746191874056075034959 : Int) * 10454061577353879707464586526864197543199702801792213 = (1509188288103155494505810316112746191874056075034959 : Int) * 10454061577353879707464586526864197543199702801792213 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G032082P07LogY ^ 2) * q11EdgeS005G032082P07LogH4)) = q11EdgeS005G032082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G032082P07LogY ^ 2) 3 2 q11EdgeS005G032082P07LogH4 q11EdgeS005G032082P07LogH3 q11EdgeS005G032082P07LogH4_exact hBridge32
theorem q11EdgeS005G032082P07LogH2_exact : hsum (q11EdgeS005G032082P07LogY ^ 2) 2 4 = q11EdgeS005G032082P07LogH2 := by
  have hBridge1 : q11EdgeS005G032082P07LogY = N3.frac (-228244124425) (1970779131127) := by simp only [q11EdgeS005G032082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1970779131127 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1970779131127 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3883970383685693060290129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-228244124425 : Int) * (-228244124425 : Int) * (3883970383685693060290129 : Int) = (52095380334534881580625 : Int) * 1970779131127 * 1970779131127 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082P07LogY * q11EdgeS005G032082P07LogY) = N3.frac (52095380334534881580625) (3883970383685693060290129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P07LogY ^ 2) = (q11EdgeS005G032082P07LogY * q11EdgeS005G032082P07LogY) := pow_two q11EdgeS005G032082P07LogY
  have hBridge8 : (q11EdgeS005G032082P07LogY ^ 2) = N3.frac (52095380334534881580625) (3883970383685693060290129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082P07LogH2 = N3.frac (40996374244994807219018509949964306576816375119081786166767246032683213312352) (203016327778345048846871965012703890318681427894283718931450207951614764827385) := by simp only [q11EdgeS005G032082P07LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G032082P07LogH3 = N3.frac (1509188288103155494505810316112746191874056075034959) (10454061577353879707464586526864197543199702801792213) := by simp only [q11EdgeS005G032082P07LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3883970383685693060290129 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (10454061577353879707464586526864197543199702801792213 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (40603265555669009769374393002540778063736285578856743786290041590322952965477 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (52095380334534881580625 : Int) * (1509188288103155494505810316112746191874056075034959 : Int) * (40603265555669009769374393002540778063736285578856743786290041590322952965477 : Int) = (78621737865159489928823389484705702616017908045008476095440888472052069375 : Int) * 3883970383685693060290129 * 10454061577353879707464586526864197543199702801792213 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G032082P07LogY ^ 2) * q11EdgeS005G032082P07LogH3) = N3.frac (78621737865159489928823389484705702616017908045008476095440888472052069375) (40603265555669009769374393002540778063736285578856743786290041590322952965477) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (40603265555669009769374393002540778063736285578856743786290041590322952965477 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (203016327778345048846871965012703890318681427894283718931450207951614764827385 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 40603265555669009769374393002540778063736285578856743786290041590322952965477 + (78621737865159489928823389484705702616017908045008476095440888472052069375 : Int) * 5) * (203016327778345048846871965012703890318681427894283718931450207951614764827385 : Int) = (40996374244994807219018509949964306576816375119081786166767246032683213312352 : Int) * 5 * 40603265555669009769374393002540778063736285578856743786290041590322952965477 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G032082P07LogY ^ 2) * q11EdgeS005G032082P07LogH3)) = N3.frac (40996374244994807219018509949964306576816375119081786166767246032683213312352) (203016327778345048846871965012703890318681427894283718931450207951614764827385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (203016327778345048846871965012703890318681427894283718931450207951614764827385 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (203016327778345048846871965012703890318681427894283718931450207951614764827385 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (40996374244994807219018509949964306576816375119081786166767246032683213312352 : Int) * 203016327778345048846871965012703890318681427894283718931450207951614764827385 = (40996374244994807219018509949964306576816375119081786166767246032683213312352 : Int) * 203016327778345048846871965012703890318681427894283718931450207951614764827385 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G032082P07LogY ^ 2) * q11EdgeS005G032082P07LogH3)) = q11EdgeS005G032082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G032082P07LogY ^ 2) 2 3 q11EdgeS005G032082P07LogH3 q11EdgeS005G032082P07LogH2 q11EdgeS005G032082P07LogH3_exact hBridge32
theorem q11EdgeS005G032082P07LogH1_exact : hsum (q11EdgeS005G032082P07LogY ^ 2) 1 5 = q11EdgeS005G032082P07LogH1 := by
  have hBridge1 : q11EdgeS005G032082P07LogY = N3.frac (-228244124425) (1970779131127) := by simp only [q11EdgeS005G032082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1970779131127 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1970779131127 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3883970383685693060290129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-228244124425 : Int) * (-228244124425 : Int) * (3883970383685693060290129 : Int) = (52095380334534881580625 : Int) * 1970779131127 * 1970779131127 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082P07LogY * q11EdgeS005G032082P07LogY) = N3.frac (52095380334534881580625) (3883970383685693060290129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P07LogY ^ 2) = (q11EdgeS005G032082P07LogY * q11EdgeS005G032082P07LogY) := pow_two q11EdgeS005G032082P07LogY
  have hBridge8 : (q11EdgeS005G032082P07LogY ^ 2) = N3.frac (52095380334534881580625) (3883970383685693060290129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082P07LogH1 = N3.frac (52994437974773936660619590778436496497821871390483705948790675314947949865484082164654332079432901511) (157701880899143849111827271348803741708261416663447965956223699731817901606583044951383806510540876533) := by simp only [q11EdgeS005G032082P07LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G032082P07LogH2 = N3.frac (40996374244994807219018509949964306576816375119081786166767246032683213312352) (203016327778345048846871965012703890318681427894283718931450207951614764827385) := by simp only [q11EdgeS005G032082P07LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3883970383685693060290129 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (203016327778345048846871965012703890318681427894283718931450207951614764827385 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (157701880899143849111827271348803741708261416663447965956223699731817901606583044951383806510540876533 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (52095380334534881580625 : Int) * (40996374244994807219018509949964306576816375119081786166767246032683213312352 : Int) * (157701880899143849111827271348803741708261416663447965956223699731817901606583044951383806510540876533 : Int) = (427144341725986956677166995501915928401399169334383963382775404341982663289733847526396575919276000 : Int) * 3883970383685693060290129 * 203016327778345048846871965012703890318681427894283718931450207951614764827385 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G032082P07LogY ^ 2) * q11EdgeS005G032082P07LogH2) = N3.frac (427144341725986956677166995501915928401399169334383963382775404341982663289733847526396575919276000) (157701880899143849111827271348803741708261416663447965956223699731817901606583044951383806510540876533) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (157701880899143849111827271348803741708261416663447965956223699731817901606583044951383806510540876533 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (157701880899143849111827271348803741708261416663447965956223699731817901606583044951383806510540876533 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 157701880899143849111827271348803741708261416663447965956223699731817901606583044951383806510540876533 + (427144341725986956677166995501915928401399169334383963382775404341982663289733847526396575919276000 : Int) * 3) * (157701880899143849111827271348803741708261416663447965956223699731817901606583044951383806510540876533 : Int) = (52994437974773936660619590778436496497821871390483705948790675314947949865484082164654332079432901511 : Int) * 3 * 157701880899143849111827271348803741708261416663447965956223699731817901606583044951383806510540876533 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G032082P07LogY ^ 2) * q11EdgeS005G032082P07LogH2)) = N3.frac (52994437974773936660619590778436496497821871390483705948790675314947949865484082164654332079432901511) (157701880899143849111827271348803741708261416663447965956223699731817901606583044951383806510540876533) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (157701880899143849111827271348803741708261416663447965956223699731817901606583044951383806510540876533 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (157701880899143849111827271348803741708261416663447965956223699731817901606583044951383806510540876533 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (52994437974773936660619590778436496497821871390483705948790675314947949865484082164654332079432901511 : Int) * 157701880899143849111827271348803741708261416663447965956223699731817901606583044951383806510540876533 = (52994437974773936660619590778436496497821871390483705948790675314947949865484082164654332079432901511 : Int) * 157701880899143849111827271348803741708261416663447965956223699731817901606583044951383806510540876533 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G032082P07LogY ^ 2) * q11EdgeS005G032082P07LogH2)) = q11EdgeS005G032082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G032082P07LogY ^ 2) 1 4 q11EdgeS005G032082P07LogH2 q11EdgeS005G032082P07LogH1 q11EdgeS005G032082P07LogH2_exact hBridge32
theorem q11EdgeS005G032082P07LogH0_exact : hsum (q11EdgeS005G032082P07LogY ^ 2) 0 6 = q11EdgeS005G032082P07LogH0 := by
  have hBridge1 : q11EdgeS005G032082P07LogY = N3.frac (-228244124425) (1970779131127) := by simp only [q11EdgeS005G032082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1970779131127 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1970779131127 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3883970383685693060290129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-228244124425 : Int) * (-228244124425 : Int) * (3883970383685693060290129 : Int) = (52095380334534881580625 : Int) * 1970779131127 * 1970779131127 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082P07LogY * q11EdgeS005G032082P07LogY) = N3.frac (52095380334534881580625) (3883970383685693060290129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P07LogY ^ 2) = (q11EdgeS005G032082P07LogY * q11EdgeS005G032082P07LogY) := pow_two q11EdgeS005G032082P07LogY
  have hBridge8 : (q11EdgeS005G032082P07LogY ^ 2) = N3.frac (52095380334534881580625) (3883970383685693060290129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082P07LogH0 = N3.frac (615270200265713972010955047280325199207873968323082881614607032712620237773096964444526046388109389318290559421179508578467132) (612509434863803205334201363211513024956046068142999057285535926763514122217721286516021819564791587534392450423091674947642757) := by simp only [q11EdgeS005G032082P07LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G032082P07LogH1 = N3.frac (52994437974773936660619590778436496497821871390483705948790675314947949865484082164654332079432901511) (157701880899143849111827271348803741708261416663447965956223699731817901606583044951383806510540876533) := by simp only [q11EdgeS005G032082P07LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3883970383685693060290129 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (157701880899143849111827271348803741708261416663447965956223699731817901606583044951383806510540876533 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (612509434863803205334201363211513024956046068142999057285535926763514122217721286516021819564791587534392450423091674947642757 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (52095380334534881580625 : Int) * (52994437974773936660619590778436496497821871390483705948790675314947949865484082164654332079432901511 : Int) * (612509434863803205334201363211513024956046068142999057285535926763514122217721286516021819564791587534392450423091674947642757 : Int) = (2760765401910766676753684068812174251827900180083824329071105949106115555375677928504226823317801783898108998087833630824375 : Int) * 3883970383685693060290129 * 157701880899143849111827271348803741708261416663447965956223699731817901606583044951383806510540876533 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G032082P07LogY ^ 2) * q11EdgeS005G032082P07LogH1) = N3.frac (2760765401910766676753684068812174251827900180083824329071105949106115555375677928504226823317801783898108998087833630824375) (612509434863803205334201363211513024956046068142999057285535926763514122217721286516021819564791587534392450423091674947642757) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (612509434863803205334201363211513024956046068142999057285535926763514122217721286516021819564791587534392450423091674947642757 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (612509434863803205334201363211513024956046068142999057285535926763514122217721286516021819564791587534392450423091674947642757 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 612509434863803205334201363211513024956046068142999057285535926763514122217721286516021819564791587534392450423091674947642757 + (2760765401910766676753684068812174251827900180083824329071105949106115555375677928504226823317801783898108998087833630824375 : Int) * 1) * (612509434863803205334201363211513024956046068142999057285535926763514122217721286516021819564791587534392450423091674947642757 : Int) = (615270200265713972010955047280325199207873968323082881614607032712620237773096964444526046388109389318290559421179508578467132 : Int) * 1 * 612509434863803205334201363211513024956046068142999057285535926763514122217721286516021819564791587534392450423091674947642757 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G032082P07LogY ^ 2) * q11EdgeS005G032082P07LogH1)) = N3.frac (615270200265713972010955047280325199207873968323082881614607032712620237773096964444526046388109389318290559421179508578467132) (612509434863803205334201363211513024956046068142999057285535926763514122217721286516021819564791587534392450423091674947642757) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (612509434863803205334201363211513024956046068142999057285535926763514122217721286516021819564791587534392450423091674947642757 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (612509434863803205334201363211513024956046068142999057285535926763514122217721286516021819564791587534392450423091674947642757 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (615270200265713972010955047280325199207873968323082881614607032712620237773096964444526046388109389318290559421179508578467132 : Int) * 612509434863803205334201363211513024956046068142999057285535926763514122217721286516021819564791587534392450423091674947642757 = (615270200265713972010955047280325199207873968323082881614607032712620237773096964444526046388109389318290559421179508578467132 : Int) * 612509434863803205334201363211513024956046068142999057285535926763514122217721286516021819564791587534392450423091674947642757 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G032082P07LogY ^ 2) * q11EdgeS005G032082P07LogH1)) = q11EdgeS005G032082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G032082P07LogY ^ 2) 0 5 q11EdgeS005G032082P07LogH1 q11EdgeS005G032082P07LogH0 q11EdgeS005G032082P07LogH1_exact hBridge32
theorem q11EdgeS005G032082P07LogP0_exact : (q11EdgeS005G032082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G032082P07LogP0 := by
  have hBridge1 : q11EdgeS005G032082P07LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G032082P07LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G032082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G032082P07LogP1_exact : (q11EdgeS005G032082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G032082P07LogP1 := by
  have hBridge1 : q11EdgeS005G032082P07LogP1 = N3.frac (52095380334534881580625) (3883970383685693060290129) := by simp only [q11EdgeS005G032082P07LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082P07LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G032082P07LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082P07LogY = N3.frac (-228244124425) (1970779131127) := by simp only [q11EdgeS005G032082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1970779131127 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1970779131127 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3883970383685693060290129 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-228244124425 : Int) * (-228244124425 : Int) * (3883970383685693060290129 : Int) = (52095380334534881580625 : Int) * 1970779131127 * 1970779131127 := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082P07LogY * q11EdgeS005G032082P07LogY) = N3.frac (52095380334534881580625) (3883970383685693060290129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P07LogY ^ 2) = (q11EdgeS005G032082P07LogY * q11EdgeS005G032082P07LogY) := pow_two q11EdgeS005G032082P07LogY
  have hBridge10 : (q11EdgeS005G032082P07LogY ^ 2) = N3.frac (52095380334534881580625) (3883970383685693060290129) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3883970383685693060290129 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3883970383685693060290129 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (52095380334534881580625 : Int) * (3883970383685693060290129 : Int) = (52095380334534881580625 : Int) * 1 * 3883970383685693060290129 := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082P07LogP0 * (q11EdgeS005G032082P07LogY ^ 2)) = N3.frac (52095380334534881580625) (3883970383685693060290129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3883970383685693060290129 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3883970383685693060290129 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (52095380334534881580625 : Int) * 3883970383685693060290129 = (52095380334534881580625 : Int) * 3883970383685693060290129 := by decide +kernel
  have hBridge19 : (q11EdgeS005G032082P07LogP0 * (q11EdgeS005G032082P07LogY ^ 2)) = q11EdgeS005G032082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P07LogY ^ 2) 0 q11EdgeS005G032082P07LogP0 q11EdgeS005G032082P07LogP1 q11EdgeS005G032082P07LogP0_exact hBridge19
theorem q11EdgeS005G032082P07LogP2_exact : (q11EdgeS005G032082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G032082P07LogP2 := by
  have hBridge1 : q11EdgeS005G032082P07LogP2 = N3.frac (2713928652199843670308907019162791898375390625) (15085225941347589765461163819428856483693654836641) := by simp only [q11EdgeS005G032082P07LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082P07LogP1 = N3.frac (52095380334534881580625) (3883970383685693060290129) := by simp only [q11EdgeS005G032082P07LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082P07LogY = N3.frac (-228244124425) (1970779131127) := by simp only [q11EdgeS005G032082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1970779131127 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1970779131127 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3883970383685693060290129 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-228244124425 : Int) * (-228244124425 : Int) * (3883970383685693060290129 : Int) = (52095380334534881580625 : Int) * 1970779131127 * 1970779131127 := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082P07LogY * q11EdgeS005G032082P07LogY) = N3.frac (52095380334534881580625) (3883970383685693060290129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P07LogY ^ 2) = (q11EdgeS005G032082P07LogY * q11EdgeS005G032082P07LogY) := pow_two q11EdgeS005G032082P07LogY
  have hBridge10 : (q11EdgeS005G032082P07LogY ^ 2) = N3.frac (52095380334534881580625) (3883970383685693060290129) := hBridge9.trans hBridge8
  have hInt11 : (3883970383685693060290129 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3883970383685693060290129 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (15085225941347589765461163819428856483693654836641 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (52095380334534881580625 : Int) * (52095380334534881580625 : Int) * (15085225941347589765461163819428856483693654836641 : Int) = (2713928652199843670308907019162791898375390625 : Int) * 3883970383685693060290129 * 3883970383685693060290129 := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082P07LogP1 * (q11EdgeS005G032082P07LogY ^ 2)) = N3.frac (2713928652199843670308907019162791898375390625) (15085225941347589765461163819428856483693654836641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15085225941347589765461163819428856483693654836641 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (15085225941347589765461163819428856483693654836641 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2713928652199843670308907019162791898375390625 : Int) * 15085225941347589765461163819428856483693654836641 = (2713928652199843670308907019162791898375390625 : Int) * 15085225941347589765461163819428856483693654836641 := by decide +kernel
  have hBridge19 : (q11EdgeS005G032082P07LogP1 * (q11EdgeS005G032082P07LogY ^ 2)) = q11EdgeS005G032082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P07LogY ^ 2) 1 q11EdgeS005G032082P07LogP1 q11EdgeS005G032082P07LogP2 q11EdgeS005G032082P07LogP1_exact hBridge19
theorem q11EdgeS005G032082P07LogP3_exact : (q11EdgeS005G032082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G032082P07LogP3 := by
  have hBridge1 : q11EdgeS005G032082P07LogP3 = N3.frac (141383145337142492227277142696880599775585802609983942057101806640625) (58590570787401168498375747478413821159792619882910164193780723795559816689) := by simp only [q11EdgeS005G032082P07LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082P07LogP2 = N3.frac (2713928652199843670308907019162791898375390625) (15085225941347589765461163819428856483693654836641) := by simp only [q11EdgeS005G032082P07LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082P07LogY = N3.frac (-228244124425) (1970779131127) := by simp only [q11EdgeS005G032082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1970779131127 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1970779131127 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3883970383685693060290129 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-228244124425 : Int) * (-228244124425 : Int) * (3883970383685693060290129 : Int) = (52095380334534881580625 : Int) * 1970779131127 * 1970779131127 := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082P07LogY * q11EdgeS005G032082P07LogY) = N3.frac (52095380334534881580625) (3883970383685693060290129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P07LogY ^ 2) = (q11EdgeS005G032082P07LogY * q11EdgeS005G032082P07LogY) := pow_two q11EdgeS005G032082P07LogY
  have hBridge10 : (q11EdgeS005G032082P07LogY ^ 2) = N3.frac (52095380334534881580625) (3883970383685693060290129) := hBridge9.trans hBridge8
  have hInt11 : (15085225941347589765461163819428856483693654836641 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3883970383685693060290129 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (58590570787401168498375747478413821159792619882910164193780723795559816689 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2713928652199843670308907019162791898375390625 : Int) * (52095380334534881580625 : Int) * (58590570787401168498375747478413821159792619882910164193780723795559816689 : Int) = (141383145337142492227277142696880599775585802609983942057101806640625 : Int) * 15085225941347589765461163819428856483693654836641 * 3883970383685693060290129 := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082P07LogP2 * (q11EdgeS005G032082P07LogY ^ 2)) = N3.frac (141383145337142492227277142696880599775585802609983942057101806640625) (58590570787401168498375747478413821159792619882910164193780723795559816689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (58590570787401168498375747478413821159792619882910164193780723795559816689 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (58590570787401168498375747478413821159792619882910164193780723795559816689 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (141383145337142492227277142696880599775585802609983942057101806640625 : Int) * 58590570787401168498375747478413821159792619882910164193780723795559816689 = (141383145337142492227277142696880599775585802609983942057101806640625 : Int) * 58590570787401168498375747478413821159792619882910164193780723795559816689 := by decide +kernel
  have hBridge19 : (q11EdgeS005G032082P07LogP2 * (q11EdgeS005G032082P07LogY ^ 2)) = q11EdgeS005G032082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P07LogY ^ 2) 2 q11EdgeS005G032082P07LogP2 q11EdgeS005G032082P07LogP3 q11EdgeS005G032082P07LogP2_exact hBridge19
theorem q11EdgeS005G032082P07LogP4_exact : (q11EdgeS005G032082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G032082P07LogP4 := by
  have hBridge1 : q11EdgeS005G032082P07LogP4 = N3.frac (7365408729231260029584306392782163095520818605082626681482674424035257258811230621337890625) (227564041701506275774642527198850998136019360264715679590510389223402455420754754619601452396162881) := by simp only [q11EdgeS005G032082P07LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082P07LogP3 = N3.frac (141383145337142492227277142696880599775585802609983942057101806640625) (58590570787401168498375747478413821159792619882910164193780723795559816689) := by simp only [q11EdgeS005G032082P07LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082P07LogY = N3.frac (-228244124425) (1970779131127) := by simp only [q11EdgeS005G032082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1970779131127 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1970779131127 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3883970383685693060290129 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-228244124425 : Int) * (-228244124425 : Int) * (3883970383685693060290129 : Int) = (52095380334534881580625 : Int) * 1970779131127 * 1970779131127 := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082P07LogY * q11EdgeS005G032082P07LogY) = N3.frac (52095380334534881580625) (3883970383685693060290129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P07LogY ^ 2) = (q11EdgeS005G032082P07LogY * q11EdgeS005G032082P07LogY) := pow_two q11EdgeS005G032082P07LogY
  have hBridge10 : (q11EdgeS005G032082P07LogY ^ 2) = N3.frac (52095380334534881580625) (3883970383685693060290129) := hBridge9.trans hBridge8
  have hInt11 : (58590570787401168498375747478413821159792619882910164193780723795559816689 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3883970383685693060290129 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (227564041701506275774642527198850998136019360264715679590510389223402455420754754619601452396162881 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (141383145337142492227277142696880599775585802609983942057101806640625 : Int) * (52095380334534881580625 : Int) * (227564041701506275774642527198850998136019360264715679590510389223402455420754754619601452396162881 : Int) = (7365408729231260029584306392782163095520818605082626681482674424035257258811230621337890625 : Int) * 58590570787401168498375747478413821159792619882910164193780723795559816689 * 3883970383685693060290129 := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082P07LogP3 * (q11EdgeS005G032082P07LogY ^ 2)) = N3.frac (7365408729231260029584306392782163095520818605082626681482674424035257258811230621337890625) (227564041701506275774642527198850998136019360264715679590510389223402455420754754619601452396162881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (227564041701506275774642527198850998136019360264715679590510389223402455420754754619601452396162881 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (227564041701506275774642527198850998136019360264715679590510389223402455420754754619601452396162881 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (7365408729231260029584306392782163095520818605082626681482674424035257258811230621337890625 : Int) * 227564041701506275774642527198850998136019360264715679590510389223402455420754754619601452396162881 = (7365408729231260029584306392782163095520818605082626681482674424035257258811230621337890625 : Int) * 227564041701506275774642527198850998136019360264715679590510389223402455420754754619601452396162881 := by decide +kernel
  have hBridge19 : (q11EdgeS005G032082P07LogP3 * (q11EdgeS005G032082P07LogY ^ 2)) = q11EdgeS005G032082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P07LogY ^ 2) 3 q11EdgeS005G032082P07LogP3 q11EdgeS005G032082P07LogP4 q11EdgeS005G032082P07LogP3_exact hBridge19
theorem q11EdgeS005G032082P07LogP5_exact : (q11EdgeS005G032082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G032082P07LogP5 := by
  have hBridge1 : q11EdgeS005G032082P07LogP5 = N3.frac (383703769068605736146286922455358816937441432534641500780656702169729369237785571822506003777910580539703369140625) (883851998360466385763638330752544047555622031952379592042620384940135818495990312432931918563912824724953030913552200501649) := by simp only [q11EdgeS005G032082P07LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082P07LogP4 = N3.frac (7365408729231260029584306392782163095520818605082626681482674424035257258811230621337890625) (227564041701506275774642527198850998136019360264715679590510389223402455420754754619601452396162881) := by simp only [q11EdgeS005G032082P07LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082P07LogY = N3.frac (-228244124425) (1970779131127) := by simp only [q11EdgeS005G032082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1970779131127 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1970779131127 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3883970383685693060290129 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-228244124425 : Int) * (-228244124425 : Int) * (3883970383685693060290129 : Int) = (52095380334534881580625 : Int) * 1970779131127 * 1970779131127 := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082P07LogY * q11EdgeS005G032082P07LogY) = N3.frac (52095380334534881580625) (3883970383685693060290129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P07LogY ^ 2) = (q11EdgeS005G032082P07LogY * q11EdgeS005G032082P07LogY) := pow_two q11EdgeS005G032082P07LogY
  have hBridge10 : (q11EdgeS005G032082P07LogY ^ 2) = N3.frac (52095380334534881580625) (3883970383685693060290129) := hBridge9.trans hBridge8
  have hInt11 : (227564041701506275774642527198850998136019360264715679590510389223402455420754754619601452396162881 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3883970383685693060290129 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (883851998360466385763638330752544047555622031952379592042620384940135818495990312432931918563912824724953030913552200501649 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7365408729231260029584306392782163095520818605082626681482674424035257258811230621337890625 : Int) * (52095380334534881580625 : Int) * (883851998360466385763638330752544047555622031952379592042620384940135818495990312432931918563912824724953030913552200501649 : Int) = (383703769068605736146286922455358816937441432534641500780656702169729369237785571822506003777910580539703369140625 : Int) * 227564041701506275774642527198850998136019360264715679590510389223402455420754754619601452396162881 * 3883970383685693060290129 := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082P07LogP4 * (q11EdgeS005G032082P07LogY ^ 2)) = N3.frac (383703769068605736146286922455358816937441432534641500780656702169729369237785571822506003777910580539703369140625) (883851998360466385763638330752544047555622031952379592042620384940135818495990312432931918563912824724953030913552200501649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (883851998360466385763638330752544047555622031952379592042620384940135818495990312432931918563912824724953030913552200501649 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (883851998360466385763638330752544047555622031952379592042620384940135818495990312432931918563912824724953030913552200501649 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (383703769068605736146286922455358816937441432534641500780656702169729369237785571822506003777910580539703369140625 : Int) * 883851998360466385763638330752544047555622031952379592042620384940135818495990312432931918563912824724953030913552200501649 = (383703769068605736146286922455358816937441432534641500780656702169729369237785571822506003777910580539703369140625 : Int) * 883851998360466385763638330752544047555622031952379592042620384940135818495990312432931918563912824724953030913552200501649 := by decide +kernel
  have hBridge19 : (q11EdgeS005G032082P07LogP4 * (q11EdgeS005G032082P07LogY ^ 2)) = q11EdgeS005G032082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P07LogY ^ 2) 4 q11EdgeS005G032082P07LogP4 q11EdgeS005G032082P07LogP5 q11EdgeS005G032082P07LogP4_exact hBridge19
theorem q11EdgeS005G032082P07LogP6_exact : (q11EdgeS005G032082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G032082P07LogP6 := by
  have hBridge1 : q11EdgeS005G032082P07LogP6 = N3.frac (19989193785423556842126054507417150350103981642746979308686362155823494340574403760077514805939934034307867035701046009123325347900390625) (3432854985193467181972358390480172538391202173261426845133270050077114707863603033606841105504521609193201988094246346120896560399194224235282922721) := by simp only [q11EdgeS005G032082P07LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082P07LogP5 = N3.frac (383703769068605736146286922455358816937441432534641500780656702169729369237785571822506003777910580539703369140625) (883851998360466385763638330752544047555622031952379592042620384940135818495990312432931918563912824724953030913552200501649) := by simp only [q11EdgeS005G032082P07LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082P07LogY = N3.frac (-228244124425) (1970779131127) := by simp only [q11EdgeS005G032082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1970779131127 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1970779131127 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3883970383685693060290129 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-228244124425 : Int) * (-228244124425 : Int) * (3883970383685693060290129 : Int) = (52095380334534881580625 : Int) * 1970779131127 * 1970779131127 := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082P07LogY * q11EdgeS005G032082P07LogY) = N3.frac (52095380334534881580625) (3883970383685693060290129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P07LogY ^ 2) = (q11EdgeS005G032082P07LogY * q11EdgeS005G032082P07LogY) := pow_two q11EdgeS005G032082P07LogY
  have hBridge10 : (q11EdgeS005G032082P07LogY ^ 2) = N3.frac (52095380334534881580625) (3883970383685693060290129) := hBridge9.trans hBridge8
  have hInt11 : (883851998360466385763638330752544047555622031952379592042620384940135818495990312432931918563912824724953030913552200501649 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3883970383685693060290129 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3432854985193467181972358390480172538391202173261426845133270050077114707863603033606841105504521609193201988094246346120896560399194224235282922721 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (383703769068605736146286922455358816937441432534641500780656702169729369237785571822506003777910580539703369140625 : Int) * (52095380334534881580625 : Int) * (3432854985193467181972358390480172538391202173261426845133270050077114707863603033606841105504521609193201988094246346120896560399194224235282922721 : Int) = (19989193785423556842126054507417150350103981642746979308686362155823494340574403760077514805939934034307867035701046009123325347900390625 : Int) * 883851998360466385763638330752544047555622031952379592042620384940135818495990312432931918563912824724953030913552200501649 * 3883970383685693060290129 := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082P07LogP5 * (q11EdgeS005G032082P07LogY ^ 2)) = N3.frac (19989193785423556842126054507417150350103981642746979308686362155823494340574403760077514805939934034307867035701046009123325347900390625) (3432854985193467181972358390480172538391202173261426845133270050077114707863603033606841105504521609193201988094246346120896560399194224235282922721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3432854985193467181972358390480172538391202173261426845133270050077114707863603033606841105504521609193201988094246346120896560399194224235282922721 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3432854985193467181972358390480172538391202173261426845133270050077114707863603033606841105504521609193201988094246346120896560399194224235282922721 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (19989193785423556842126054507417150350103981642746979308686362155823494340574403760077514805939934034307867035701046009123325347900390625 : Int) * 3432854985193467181972358390480172538391202173261426845133270050077114707863603033606841105504521609193201988094246346120896560399194224235282922721 = (19989193785423556842126054507417150350103981642746979308686362155823494340574403760077514805939934034307867035701046009123325347900390625 : Int) * 3432854985193467181972358390480172538391202173261426845133270050077114707863603033606841105504521609193201988094246346120896560399194224235282922721 := by decide +kernel
  have hBridge19 : (q11EdgeS005G032082P07LogP5 * (q11EdgeS005G032082P07LogY ^ 2)) = q11EdgeS005G032082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P07LogY ^ 2) 5 q11EdgeS005G032082P07LogP5 q11EdgeS005G032082P07LogP6 q11EdgeS005G032082P07LogP5_exact hBridge19
def q11EdgeS005G032082P07LogPositive : QI := ⟨((506297448475 : Rat) / 1099511627776), ((15821795265 : Rat) / 34359738368)⟩
theorem q11EdgeS005G032082P07LogPositive_exact : logPos q11EdgeS005G032082P07LogArgument q11EdgeS005G032082P07LogK = q11EdgeS005G032082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G032082P07LogArgument q11EdgeS005G032082P07LogK q11EdgeS005G032082P07LogDown q11EdgeS005G032082P07LogUp q11EdgeS005G032082P07LogY q11EdgeS005G032082P07LogH0 q11EdgeS005G032082P07LogP6 q11EdgeS005G032082P07LogPositive
    q11EdgeS005G032082P07LogDown_exact q11EdgeS005G032082P07LogUp_exact q11EdgeS005G032082P07LogY_exact q11EdgeS005G032082P07LogH0_exact q11EdgeS005G032082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082P07LogDown = N3.frac (871267503351) (1099511627776) := by simp only [q11EdgeS005G032082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G032082P07LogUp = N3.frac (108908437919) (137438953472) := by simp only [q11EdgeS005G032082P07LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G032082P07LogY = N3.frac (-228244124425) (1970779131127) := by simp only [q11EdgeS005G032082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G032082P07LogH0 = N3.frac (615270200265713972010955047280325199207873968323082881614607032712620237773096964444526046388109389318290559421179508578467132) (612509434863803205334201363211513024956046068142999057285535926763514122217721286516021819564791587534392450423091674947642757) := by simp only [q11EdgeS005G032082P07LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G032082P07LogP6 = N3.frac (19989193785423556842126054507417150350103981642746979308686362155823494340574403760077514805939934034307867035701046009123325347900390625) (3432854985193467181972358390480172538391202173261426845133270050077114707863603033606841105504521609193201988094246346120896560399194224235282922721) := by simp only [q11EdgeS005G032082P07LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (871267503351 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G032082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1970779131127 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-228244124425 : Int) * 1 < (0 : Int) * 1970779131127 := by decide +kernel
  have hBridge16 : q11EdgeS005G032082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G032082P07LogY) = N3.frac (228244124425) (1970779131127) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-228244124425) (1970779131127))
  have hInt18 : (1970779131127 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (612509434863803205334201363211513024956046068142999057285535926763514122217721286516021819564791587534392450423091674947642757 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1207120811847975882591254934246444581645919937540244316505168592891541066989434843361898102526473534161868917674649034690382505857254797139 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-228244124425 : Int) * (615270200265713972010955047280325199207873968323082881614607032712620237773096964444526046388109389318290559421179508578467132 : Int) * (1207120811847975882591254934246444581645919937540244316505168592891541066989434843361898102526473534161868917674649034690382505857254797139 : Int) = (-140431808144442287889129391274532302622464897465652237830831912471939338818055828470266203941960961296074676372830551736244006951980899100 : Int) * 1970779131127 * 612509434863803205334201363211513024956046068142999057285535926763514122217721286516021819564791587534392450423091674947642757 := by decide +kernel
  have hBridge22 : (q11EdgeS005G032082P07LogY * q11EdgeS005G032082P07LogH0) = N3.frac (-140431808144442287889129391274532302622464897465652237830831912471939338818055828470266203941960961296074676372830551736244006951980899100) (1207120811847975882591254934246444581645919937540244316505168592891541066989434843361898102526473534161868917674649034690382505857254797139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1207120811847975882591254934246444581645919937540244316505168592891541066989434843361898102526473534161868917674649034690382505857254797139 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1207120811847975882591254934246444581645919937540244316505168592891541066989434843361898102526473534161868917674649034690382505857254797139 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-140431808144442287889129391274532302622464897465652237830831912471939338818055828470266203941960961296074676372830551736244006951980899100 : Int) * (1207120811847975882591254934246444581645919937540244316505168592891541066989434843361898102526473534161868917674649034690382505857254797139 : Int) = (-280863616288884575778258782549064605244929794931304475661663824943878677636111656940532407883921922592149352745661103472488013903961798200 : Int) * 1 * 1207120811847975882591254934246444581645919937540244316505168592891541066989434843361898102526473534161868917674649034690382505857254797139 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G032082P07LogY * q11EdgeS005G032082P07LogH0)) = N3.frac (-280863616288884575778258782549064605244929794931304475661663824943878677636111656940532407883921922592149352745661103472488013903961798200) (1207120811847975882591254934246444581645919937540244316505168592891541066989434843361898102526473534161868917674649034690382505857254797139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1970779131127 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3432854985193467181972358390480172538391202173261426845133270050077114707863603033606841105504521609193201988094246346120896560399194224235282922721 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6765398965004571702884073666921562623531659469441148909676018737811227903310544020999331694829349233935574469571387812596035030201766869509327684457113466636567 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (228244124425 : Int) * (19989193785423556842126054507417150350103981642746979308686362155823494340574403760077514805939934034307867035701046009123325347900390625 : Int) * (6765398965004571702884073666921562623531659469441148909676018737811227903310544020999331694829349233935574469571387812596035030201766869509327684457113466636567 : Int) = (4562416033515651059200279266525252149888065497755057444124710527194388880608347537785320137011734032802857022452905462408993955875933170318603515625 : Int) * 1970779131127 * 3432854985193467181972358390480172538391202173261426845133270050077114707863603033606841105504521609193201988094246346120896560399194224235282922721 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G032082P07LogY) * q11EdgeS005G032082P07LogP6) = N3.frac (4562416033515651059200279266525252149888065497755057444124710527194388880608347537785320137011734032802857022452905462408993955875933170318603515625) (6765398965004571702884073666921562623531659469441148909676018737811227903310544020999331694829349233935574469571387812596035030201766869509327684457113466636567) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1970779131127 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1970779131127 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3883970383685693060290129 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-228244124425 : Int) * (-228244124425 : Int) * (3883970383685693060290129 : Int) = (52095380334534881580625 : Int) * 1970779131127 * 1970779131127 := by decide +kernel
  have hBridge37 : (q11EdgeS005G032082P07LogY * q11EdgeS005G032082P07LogY) = N3.frac (52095380334534881580625) (3883970383685693060290129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G032082P07LogY ^ 2) = (q11EdgeS005G032082P07LogY * q11EdgeS005G032082P07LogY) := pow_two q11EdgeS005G032082P07LogY
  have hBridge39 : (q11EdgeS005G032082P07LogY ^ 2) = N3.frac (52095380334534881580625) (3883970383685693060290129) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3883970383685693060290129 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3883970383685693060290129 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3883970383685693060290129 - (52095380334534881580625 : Int) * 1) * (3883970383685693060290129 : Int) = (3831875003351158178709504 : Int) * 1 * 3883970383685693060290129 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G032082P07LogY ^ 2)) = N3.frac (3831875003351158178709504) (3883970383685693060290129) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6765398965004571702884073666921562623531659469441148909676018737811227903310544020999331694829349233935574469571387812596035030201766869509327684457113466636567 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3883970383685693060290129 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (6674655216371162144905001035133380831283275943342173745722350110570192696890424662918879739887845011118940628797400068420780613391173805119254095956474113032192 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3831875003351158178709504 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (4562416033515651059200279266525252149888065497755057444124710527194388880608347537785320137011734032802857022452905462408993955875933170318603515625 : Int) * 3883970383685693060290129 * (6674655216371162144905001035133380831283275943342173745722350110570192696890424662918879739887845011118940628797400068420780613391173805119254095956474113032192 : Int) = (4562416033515651059200279266525252149888065497755057444124710527194388880608347537785320137011734032802857022452905462408993955875933170318603515625 : Int) * 6765398965004571702884073666921562623531659469441148909676018737811227903310544020999331694829349233935574469571387812596035030201766869509327684457113466636567 * (3831875003351158178709504 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G032082P07LogY) * q11EdgeS005G032082P07LogP6) / ((1 : Rat) - (q11EdgeS005G032082P07LogY ^ 2))) = N3.frac (4562416033515651059200279266525252149888065497755057444124710527194388880608347537785320137011734032802857022452905462408993955875933170318603515625) (6674655216371162144905001035133380831283275943342173745722350110570192696890424662918879739887845011118940628797400068420780613391173805119254095956474113032192) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (6674655216371162144905001035133380831283275943342173745722350110570192696890424662918879739887845011118940628797400068420780613391173805119254095956474113032192 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (3337327608185581072452500517566690415641637971671086872861175055285096348445212331459439869943922505559470314398700034210390306695586902559627047978237056516096 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (4562416033515651059200279266525252149888065497755057444124710527194388880608347537785320137011734032802857022452905462408993955875933170318603515625 : Int) * (3337327608185581072452500517566690415641637971671086872861175055285096348445212331459439869943922505559470314398700034210390306695586902559627047978237056516096 : Int) = (4562416033515651059200279266525252149888065497755057444124710527194388880608347537785320137011734032802857022452905462408993955875933170318603515625 : Int) * 1 * 6674655216371162144905001035133380831283275943342173745722350110570192696890424662918879739887845011118940628797400068420780613391173805119254095956474113032192 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G032082P07LogY) * q11EdgeS005G032082P07LogP6) / ((1 : Rat) - (q11EdgeS005G032082P07LogY ^ 2)))) = N3.frac (4562416033515651059200279266525252149888065497755057444124710527194388880608347537785320137011734032802857022452905462408993955875933170318603515625) (3337327608185581072452500517566690415641637971671086872861175055285096348445212331459439869943922505559470314398700034210390306695586902559627047978237056516096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G032082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G032082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G032082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G032082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((108908437919 : Int) * 1099511627776 - (871267503351 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G032082P07LogUp - q11EdgeS005G032082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (871267503351 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (871267503351 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (871267503351 : Int) = (1 : Int) * 1099511627776 * (871267503351 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G032082P07LogUp - q11EdgeS005G032082P07LogDown) / q11EdgeS005G032082P07LogDown) = N3.frac (1) (871267503351) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1207120811847975882591254934246444581645919937540244316505168592891541066989434843361898102526473534161868917674649034690382505857254797139 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (3337327608185581072452500517566690415641637971671086872861175055285096348445212331459439869943922505559470314398700034210390306695586902559627047978237056516096 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (110131811070124175390932517079700783716174053065145866804418776824408179498692006938161515708149442683462520375157101128942880120954367784467692583281822865031168 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-280863616288884575778258782549064605244929794931304475661663824943878677636111656940532407883921922592149352745661103472488013903961798200 : Int) * 3337327608185581072452500517566690415641637971671086872861175055285096348445212331459439869943922505559470314398700034210390306695586902559627047978237056516096 - (4562416033515651059200279266525252149888065497755057444124710527194388880608347537785320137011734032802857022452905462408993955875933170318603515625 : Int) * 1207120811847975882591254934246444581645919937540244316505168592891541066989434843361898102526473534161868917674649034690382505857254797139) * (110131811070124175390932517079700783716174053065145866804418776824408179498692006938161515708149442683462520375157101128942880120954367784467692583281822865031168 : Int) = (-25624625490821702315742654299453569454259967019112307272750694996878783223925222154299732731488123196258635608409126250466881679474581487139344424487947041494025 : Int) * 1207120811847975882591254934246444581645919937540244316505168592891541066989434843361898102526473534161868917674649034690382505857254797139 * 3337327608185581072452500517566690415641637971671086872861175055285096348445212331459439869943922505559470314398700034210390306695586902559627047978237056516096 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G032082P07LogY * q11EdgeS005G032082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G032082P07LogY) * q11EdgeS005G032082P07LogP6) / ((1 : Rat) - (q11EdgeS005G032082P07LogY ^ 2))))) = N3.frac (-25624625490821702315742654299453569454259967019112307272750694996878783223925222154299732731488123196258635608409126250466881679474581487139344424487947041494025) (110131811070124175390932517079700783716174053065145866804418776824408179498692006938161515708149442683462520375157101128942880120954367784467692583281822865031168) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G032082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (110131811070124175390932517079700783716174053065145866804418776824408179498692006938161515708149442683462520375157101128942880120954367784467692583281822865031168 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (52514939818441474624124773540354148729407335789273198511323345577434625386568072766381032804560395566684017360285330357047500668027099506601187030449782784000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-25624625490821702315742654299453569454259967019112307272750694996878783223925222154299732731488123196258635608409126250466881679474581487139344424487947041494025 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 110131811070124175390932517079700783716174053065145866804418776824408179498692006938161515708149442683462520375157101128942880120954367784467692583281822865031168) * (52514939818441474624124773540354148729407335789273198511323345577434625386568072766381032804560395566684017360285330357047500668027099506601187030449782784000000000000000000000 : Int) = (24181808873365136686622087840333246819856496257731619759739814445518513954312735982288421648938620909059757507892173869335509285485114323994739697042533165382206943882895848803 : Int) * 110131811070124175390932517079700783716174053065145866804418776824408179498692006938161515708149442683462520375157101128942880120954367784467692583281822865031168 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G032082P07LogY * q11EdgeS005G032082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G032082P07LogY) * q11EdgeS005G032082P07LogP6) / ((1 : Rat) - (q11EdgeS005G032082P07LogY ^ 2))))) + ((q11EdgeS005G032082P07LogK : Rat) * L2.lo)) = N3.frac (24181808873365136686622087840333246819856496257731619759739814445518513954312735982288421648938620909059757507892173869335509285485114323994739697042533165382206943882895848803) (52514939818441474624124773540354148729407335789273198511323345577434625386568072766381032804560395566684017360285330357047500668027099506601187030449782784000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1207120811847975882591254934246444581645919937540244316505168592891541066989434843361898102526473534161868917674649034690382505857254797139 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (3337327608185581072452500517566690415641637971671086872861175055285096348445212331459439869943922505559470314398700034210390306695586902559627047978237056516096 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (110131811070124175390932517079700783716174053065145866804418776824408179498692006938161515708149442683462520375157101128942880120954367784467692583281822865031168 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-280863616288884575778258782549064605244929794931304475661663824943878677636111656940532407883921922592149352745661103472488013903961798200 : Int) * 3337327608185581072452500517566690415641637971671086872861175055285096348445212331459439869943922505559470314398700034210390306695586902559627047978237056516096 + (4562416033515651059200279266525252149888065497755057444124710527194388880608347537785320137011734032802857022452905462408993955875933170318603515625 : Int) * 1207120811847975882591254934246444581645919937540244316505168592891541066989434843361898102526473534161868917674649034690382505857254797139) * (110131811070124175390932517079700783716174053065145866804418776824408179498692006938161515708149442683462520375157101128942880120954367784467692583281822865031168 : Int) = (-25624625490520582857530621329546351022669300377219694949898861205566552329130392488179581793994292067215861162244137686984989918955587886051532835246919209462775 : Int) * 1207120811847975882591254934246444581645919937540244316505168592891541066989434843361898102526473534161868917674649034690382505857254797139 * 3337327608185581072452500517566690415641637971671086872861175055285096348445212331459439869943922505559470314398700034210390306695586902559627047978237056516096 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G032082P07LogY * q11EdgeS005G032082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G032082P07LogY) * q11EdgeS005G032082P07LogP6) / ((1 : Rat) - (q11EdgeS005G032082P07LogY ^ 2))))) = N3.frac (-25624625490520582857530621329546351022669300377219694949898861205566552329130392488179581793994292067215861162244137686984989918955587886051532835246919209462775) (110131811070124175390932517079700783716174053065145866804418776824408179498692006938161515708149442683462520375157101128942880120954367784467692583281822865031168) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (110131811070124175390932517079700783716174053065145866804418776824408179498692006938161515708149442683462520375157101128942880120954367784467692583281822865031168 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (871267503351 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (15733115867160596484418931011385826245167721866449409543488396689201168499813143848308787958307063240494645767879585875563268588707766826352527511897403266433024 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-25624625490520582857530621329546351022669300377219694949898861205566552329130392488179581793994292067215861162244137686984989918955587886051532835246919209462775 : Int) * 871267503351 + (1 : Int) * 110131811070124175390932517079700783716174053065145866804418776824408179498692006938161515708149442683462520375157101128942880120954367784467692583281822865031168) * (15733115867160596484418931011385826245167721866449409543488396689201168499813143848308787958307063240494645767879585875563268588707766826352527511897403266433024 : Int) = (-3660660784342025532453255365590720881148459235794567567484955052795911142758933759791821815952665775983681817005226471779586414314717595134066812160429457709201 : Int) * 110131811070124175390932517079700783716174053065145866804418776824408179498692006938161515708149442683462520375157101128942880120954367784467692583281822865031168 * 871267503351 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G032082P07LogY * q11EdgeS005G032082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G032082P07LogY) * q11EdgeS005G032082P07LogP6) / ((1 : Rat) - (q11EdgeS005G032082P07LogY ^ 2))))) + ((q11EdgeS005G032082P07LogUp - q11EdgeS005G032082P07LogDown) / q11EdgeS005G032082P07LogDown)) = N3.frac (-3660660784342025532453255365590720881148459235794567567484955052795911142758933759791821815952665775983681817005226471779586414314717595134066812160429457709201) (15733115867160596484418931011385826245167721866449409543488396689201168499813143848308787958307063240494645767879585875563268588707766826352527511897403266433024) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G032082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (15733115867160596484418931011385826245167721866449409543488396689201168499813143848308787958307063240494645767879585875563268588707766826352527511897403266433024 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (7502134259777353517732110505764878389915333684181885501617620796776375055224010395197290400651485080954859622897904336721071524003871358085883861492826112000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-3660660784342025532453255365590720881148459235794567567484955052795911142758933759791821815952665775983681817005226471779586414314717595134066812160429457709201 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 15733115867160596484418931011385826245167721866449409543488396689201168499813143848308787958307063240494645767879585875563268588707766826352527511897403266433024) * (7502134259777353517732110505764878389915333684181885501617620796776375055224010395197290400651485080954859622897904336721071524003871358085883861492826112000000000000000000000 : Int) = (3454544124795570831387580007138878733523735027689553460151812350710500558289934396969217316575260263714620929600291838313371199793161248964857099030224780911153503783170469691 : Int) * 15733115867160596484418931011385826245167721866449409543488396689201168499813143848308787958307063240494645767879585875563268588707766826352527511897403266433024 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G032082P07LogY * q11EdgeS005G032082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G032082P07LogY) * q11EdgeS005G032082P07LogP6) / ((1 : Rat) - (q11EdgeS005G032082P07LogY ^ 2))))) + ((q11EdgeS005G032082P07LogUp - q11EdgeS005G032082P07LogDown) / q11EdgeS005G032082P07LogDown)) + ((q11EdgeS005G032082P07LogK : Rat) * L2.hi)) = N3.frac (3454544124795570831387580007138878733523735027689553460151812350710500558289934396969217316575260263714620929600291838313371199793161248964857099030224780911153503783170469691) (7502134259777353517732110505764878389915333684181885501617620796776375055224010395197290400651485080954859622897904336721071524003871358085883861492826112000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (52514939818441474624124773540354148729407335789273198511323345577434625386568072766381032804560395566684017360285330357047500668027099506601187030449782784000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (506297448475 : Int) * 52514939818441474624124773540354148729407335789273198511323345577434625386568072766381032804560395566684017360285330357047500668027099506601187030449782784000000000000000000000 ≤ (24181808873365136686622087840333246819856496257731619759739814445518513954312735982288421648938620909059757507892173869335509285485114323994739697042533165382206943882895848803 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (24181808873365136686622087840333246819856496257731619759739814445518513954312735982288421648938620909059757507892173869335509285485114323994739697042533165382206943882895848803 : Int) * 1099511627776 < ((506297448475 : Int)+1) * 52514939818441474624124773540354148729407335789273198511323345577434625386568072766381032804560395566684017360285330357047500668027099506601187030449782784000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G032082P07LogY * q11EdgeS005G032082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G032082P07LogY) * q11EdgeS005G032082P07LogP6) / ((1 : Rat) - (q11EdgeS005G032082P07LogY ^ 2))))) + ((q11EdgeS005G032082P07LogK : Rat) * L2.lo))) = N3.frac (506297448475) 1099511627776 := root129_rdn_cert (506297448475 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (7502134259777353517732110505764878389915333684181885501617620796776375055224010395197290400651485080954859622897904336721071524003871358085883861492826112000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((506297448480 : Int)-1) * 7502134259777353517732110505764878389915333684181885501617620796776375055224010395197290400651485080954859622897904336721071524003871358085883861492826112000000000000000000000 < (3454544124795570831387580007138878733523735027689553460151812350710500558289934396969217316575260263714620929600291838313371199793161248964857099030224780911153503783170469691 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (3454544124795570831387580007138878733523735027689553460151812350710500558289934396969217316575260263714620929600291838313371199793161248964857099030224780911153503783170469691 : Int) * 1099511627776 ≤ (506297448480 : Int) * 7502134259777353517732110505764878389915333684181885501617620796776375055224010395197290400651485080954859622897904336721071524003871358085883861492826112000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G032082P07LogY * q11EdgeS005G032082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G032082P07LogY) * q11EdgeS005G032082P07LogP6) / ((1 : Rat) - (q11EdgeS005G032082P07LogY ^ 2))))) + ((q11EdgeS005G032082P07LogUp - q11EdgeS005G032082P07LogDown) / q11EdgeS005G032082P07LogDown)) + ((q11EdgeS005G032082P07LogK : Rat) * L2.hi))) = N3.frac (506297448480) 1099511627776 := root129_rup_cert (506297448480 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G032082P07LogPositive.lo = N3.frac (506297448475) (1099511627776) := by simp only [q11EdgeS005G032082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G032082P07LogPositive.hi = N3.frac (15821795265) (34359738368) := by simp only [q11EdgeS005G032082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (506297448475 : Int) * 1099511627776 = (506297448475 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G032082P07LogY * q11EdgeS005G032082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G032082P07LogY) * q11EdgeS005G032082P07LogP6) / ((1 : Rat) - (q11EdgeS005G032082P07LogY ^ 2))))) + ((q11EdgeS005G032082P07LogK : Rat) * L2.lo))) = q11EdgeS005G032082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (506297448480 : Int) * 34359738368 = (15821795265 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G032082P07LogY * q11EdgeS005G032082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G032082P07LogY) * q11EdgeS005G032082P07LogP6) / ((1 : Rat) - (q11EdgeS005G032082P07LogY ^ 2))))) + ((q11EdgeS005G032082P07LogUp - q11EdgeS005G032082P07LogDown) / q11EdgeS005G032082P07LogDown)) + ((q11EdgeS005G032082P07LogK : Rat) * L2.hi))) = q11EdgeS005G032082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G032082P07LogValue : QI := ⟨((506297448475 : Rat) / 1099511627776), ((15821795265 : Rat) / 34359738368)⟩
theorem q11EdgeS005G032082P07LogValue_exact : logI q11EdgeS005G032082P07LogArgument = q11EdgeS005G032082P07LogValue := by
  refine q11LogI082_exact q11EdgeS005G032082P07LogArgument q11EdgeS005G032082P07LogK q11EdgeS005G032082P07LogPositive q11EdgeS005G032082P07LogValue q11EdgeS005G032082P07LogK_exact q11EdgeS005G032082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082P07LogArgument = N3.frac (882426897214673610695684101579931312379049) (556797212347518675436555520677994437890625) := by simp only [q11EdgeS005G032082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (556797212347518675436555520677994437890625 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 556797212347518675436555520677994437890625 < (882426897214673610695684101579931312379049 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G032082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G032082P07LogPositive.lo = N3.frac (506297448475) (1099511627776) := by simp only [q11EdgeS005G032082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G032082P07LogPositive.hi = N3.frac (15821795265) (34359738368) := by simp only [q11EdgeS005G032082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G032082P07LogValue.lo = N3.frac (506297448475) (1099511627776) := by simp only [q11EdgeS005G032082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G032082P07LogValue.hi = N3.frac (15821795265) (34359738368) := by simp only [q11EdgeS005G032082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (506297448475 : Int) * 1099511627776 = (506297448475 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G032082P07LogPositive.lo = q11EdgeS005G032082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (15821795265 : Int) * 34359738368 = (15821795265 : Int) * 34359738368 := by decide +kernel
  have hBridge20 : q11EdgeS005G032082P07LogPositive.hi = q11EdgeS005G032082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G032082P07AtanMagnitude : Rat := ((887624519501224276493 : Rat) / 307489202403750000000)
def q11EdgeS005G032082P07AtanReduced : Rat := ((307489202403750000000 : Rat) / 887624519501224276493)
def q11EdgeS005G032082P07AtanRatio : Rat := ((342332290113775723507 : Rat) / 3857987280408647105972)
def q11EdgeS005G032082P07AtanDown : Rat := ((48781697059 : Rat) / 549755813888)
def q11EdgeS005G032082P07AtanUp : Rat := ((97563394119 : Rat) / 1099511627776)
def q11EdgeS005G032082P07AtanIndex : Nat := 1
theorem q11EdgeS005G032082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G032082P07AtanArgument = q11EdgeS005G032082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS005G032082P07AtanArgument = N3.frac (-887624519501224276493) (307489202403750000000) := by simp only [q11EdgeS005G032082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (307489202403750000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-887624519501224276493 : Int) * 1 < (0 : Int) * 307489202403750000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G032082P07AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G032082P07AtanArgument) = N3.frac (887624519501224276493) (307489202403750000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-887624519501224276493) (307489202403750000000))
  have hBridge8 : q11EdgeS005G032082P07AtanMagnitude = N3.frac (887624519501224276493) (307489202403750000000) := by simp only [q11EdgeS005G032082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (307489202403750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (307489202403750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (887624519501224276493 : Int) * 307489202403750000000 = (887624519501224276493 : Int) * 307489202403750000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G032082P07AtanArgument) = q11EdgeS005G032082P07AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G032082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS005G032082P07AtanMagnitude = q11EdgeS005G032082P07AtanReduced := by
  have hBridge1 : q11EdgeS005G032082P07AtanMagnitude = N3.frac (887624519501224276493) (307489202403750000000) := by simp only [q11EdgeS005G032082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (307489202403750000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 307489202403750000000 < (887624519501224276493 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G032082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (307489202403750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (887624519501224276493 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (887624519501224276493 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 307489202403750000000 * (887624519501224276493 : Int) = (307489202403750000000 : Int) * 1 * (887624519501224276493 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G032082P07AtanMagnitude) = N3.frac (307489202403750000000) (887624519501224276493) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G032082P07AtanReduced = N3.frac (307489202403750000000) (887624519501224276493) := by simp only [q11EdgeS005G032082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (887624519501224276493 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (887624519501224276493 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (307489202403750000000 : Int) * 887624519501224276493 = (307489202403750000000 : Int) * 887624519501224276493 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G032082P07AtanMagnitude) = q11EdgeS005G032082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G032082P07AtanIndex_exact : atIdx q11EdgeS005G032082P07AtanReduced = q11EdgeS005G032082P07AtanIndex := by
  have hBridge1 : q11EdgeS005G032082P07AtanReduced = N3.frac (307489202403750000000) (887624519501224276493) := by simp only [q11EdgeS005G032082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (887624519501224276493 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 887624519501224276493 ≤ (307489202403750000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G032082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (887624519501224276493 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (307489202403750000000 : Int) * 8 < (3 : Int) * 887624519501224276493 := by decide +kernel
  have hBridge25 : q11EdgeS005G032082P07AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G032082P07AtanIndex]
theorem q11EdgeS005G032082P07AtanRatio_exact : (q11EdgeS005G032082P07AtanReduced - (q11EdgeS005G032082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS005G032082P07AtanReduced * ((q11EdgeS005G032082P07AtanIndex : Rat) / 4)) = q11EdgeS005G032082P07AtanRatio := by
  have hBridge1 : q11EdgeS005G032082P07AtanReduced = N3.frac (307489202403750000000) (887624519501224276493) := by simp only [q11EdgeS005G032082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G032082P07AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G032082P07AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G032082P07AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G032082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (887624519501224276493 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3550498078004897105972 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((307489202403750000000 : Int) * 4 - (1 : Int) * 887624519501224276493) * (3550498078004897105972 : Int) = (342332290113775723507 : Int) * 887624519501224276493 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G032082P07AtanReduced - ((q11EdgeS005G032082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (342332290113775723507) (3550498078004897105972) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (887624519501224276493 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (887624519501224276493 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (307489202403750000000 : Int) * (1 : Int) * (887624519501224276493 : Int) = (76872300600937500000 : Int) * 887624519501224276493 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G032082P07AtanReduced * ((q11EdgeS005G032082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (76872300600937500000) (887624519501224276493) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (887624519501224276493 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (887624519501224276493 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 887624519501224276493 + (76872300600937500000 : Int) * 1) * (887624519501224276493 : Int) = (964496820102161776493 : Int) * 1 * 887624519501224276493 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G032082P07AtanReduced * ((q11EdgeS005G032082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (964496820102161776493) (887624519501224276493) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3550498078004897105972 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (887624519501224276493 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3857987280408647105972 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (964496820102161776493 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (342332290113775723507 : Int) * 887624519501224276493 * (3857987280408647105972 : Int) = (342332290113775723507 : Int) * 3550498078004897105972 * (964496820102161776493 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G032082P07AtanReduced - ((q11EdgeS005G032082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G032082P07AtanReduced * ((q11EdgeS005G032082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (342332290113775723507) (3857987280408647105972) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G032082P07AtanRatio = N3.frac (342332290113775723507) (3857987280408647105972) := by simp only [q11EdgeS005G032082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (3857987280408647105972 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (3857987280408647105972 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (342332290113775723507 : Int) * 3857987280408647105972 = (342332290113775723507 : Int) * 3857987280408647105972 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G032082P07AtanReduced - ((q11EdgeS005G032082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G032082P07AtanReduced * ((q11EdgeS005G032082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G032082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G032082P07AtanDown_exact : rdn q11EdgeS005G032082P07AtanRatio = q11EdgeS005G032082P07AtanDown := by
  have hBridge1 : q11EdgeS005G032082P07AtanRatio = N3.frac (342332290113775723507) (3857987280408647105972) := by simp only [q11EdgeS005G032082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (3857987280408647105972 : Nat) := by decide +kernel
  have hInt3 : (97563394118 : Int) * 3857987280408647105972 ≤ (342332290113775723507 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (342332290113775723507 : Int) * 1099511627776 < ((97563394118 : Int)+1) * 3857987280408647105972 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G032082P07AtanRatio) = N3.frac (97563394118) 1099511627776 := root129_rdn_cert (97563394118 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G032082P07AtanDown = N3.frac (48781697059) (549755813888) := by simp only [q11EdgeS005G032082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (97563394118 : Int) * 549755813888 = (48781697059 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G032082P07AtanRatio) = q11EdgeS005G032082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G032082P07AtanUp_exact : rup q11EdgeS005G032082P07AtanRatio = q11EdgeS005G032082P07AtanUp := by
  have hBridge1 : q11EdgeS005G032082P07AtanRatio = N3.frac (342332290113775723507) (3857987280408647105972) := by simp only [q11EdgeS005G032082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (3857987280408647105972 : Nat) := by decide +kernel
  have hInt3 : ((97563394119 : Int)-1) * 3857987280408647105972 < (342332290113775723507 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (342332290113775723507 : Int) * 1099511627776 ≤ (97563394119 : Int) * 3857987280408647105972 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G032082P07AtanRatio) = N3.frac (97563394119) 1099511627776 := root129_rup_cert (97563394119 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G032082P07AtanUp = N3.frac (97563394119) (1099511627776) := by simp only [q11EdgeS005G032082P07AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (97563394119 : Int) * 1099511627776 = (97563394119 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G032082P07AtanRatio) = q11EdgeS005G032082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G032082P07AtanH0 : Rat := ((8714963965817129374169713862300543278122348861139287612394256333187465900690991954026928634007971003896588656705933069517 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS005G032082P07AtanH1 : Rat := ((9591700559268833317878193109423873504921667254508688721291286159792061749780894881427698982642203 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS005G032082P07AtanH2 : Rat := ((19024698994932345443720652127253294152167436425201548773942496047832787517 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS005G032082P07AtanH3 : Rat := ((8988019250794914398012123572272702935299156807279 : Rat) / (693 * 2 ^ 156))
def q11EdgeS005G032082P07AtanH4 : Rat := ((3303129118228625787196655 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G032082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G032082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G032082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G032082P07AtanP1 : Rat := ((2379653967956049249481 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G032082P07AtanP2 : Rat := ((5662753007208969868263698849687183378769361 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G032082P07AtanP3 : Rat := ((13475392663159875507535589794836095362185408182602352333447951641 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G032082P07AtanP4 : Rat := ((32066771620654231548808977465859225026664540111669852474767740060387853066354832348321 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G032082P07AtanP5 : Rat := ((76307820326630274181664945462291127023917707042508713222403802426482462482488695569159435398456872820471401 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G032082P07AtanP6 : Rat := ((181586207426343002051502536043333751891596904023191858006055445159745434046942057378997630805379691428373645645255717578674592881 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G032082P07AtanH6_exact : hsum (-q11EdgeS005G032082P07AtanDown ^ 2) 6 0 = q11EdgeS005G032082P07AtanH6 := by
  have hBridge1 : q11EdgeS005G032082P07AtanDown = N3.frac (48781697059) (549755813888) := by simp only [q11EdgeS005G032082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48781697059 : Int) * (48781697059 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2379653967956049249481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G032082P07AtanDown * q11EdgeS005G032082P07AtanDown) = N3.frac (2379653967956049249481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P07AtanDown ^ 2) = (q11EdgeS005G032082P07AtanDown * q11EdgeS005G032082P07AtanDown) := pow_two q11EdgeS005G032082P07AtanDown
  have hBridge8 : (q11EdgeS005G032082P07AtanDown ^ 2) = N3.frac (2379653967956049249481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082P07AtanDown ^ 2)) = N3.frac (-2379653967956049249481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2379653967956049249481) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082P07AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G032082P07AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G032082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G032082P07AtanH5_exact : hsum (-q11EdgeS005G032082P07AtanDown ^ 2) 5 1 = q11EdgeS005G032082P07AtanH5 := by
  have hBridge1 : q11EdgeS005G032082P07AtanDown = N3.frac (48781697059) (549755813888) := by simp only [q11EdgeS005G032082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48781697059 : Int) * (48781697059 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2379653967956049249481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G032082P07AtanDown * q11EdgeS005G032082P07AtanDown) = N3.frac (2379653967956049249481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P07AtanDown ^ 2) = (q11EdgeS005G032082P07AtanDown * q11EdgeS005G032082P07AtanDown) := pow_two q11EdgeS005G032082P07AtanDown
  have hBridge8 : (q11EdgeS005G032082P07AtanDown ^ 2) = N3.frac (2379653967956049249481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082P07AtanDown ^ 2)) = N3.frac (-2379653967956049249481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2379653967956049249481) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082P07AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G032082P07AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G032082P07AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G032082P07AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-2379653967956049249481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G032082P07AtanDown ^ 2)) * q11EdgeS005G032082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G032082P07AtanDown ^ 2)) * q11EdgeS005G032082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G032082P07AtanDown ^ 2)) * q11EdgeS005G032082P07AtanH6)) = q11EdgeS005G032082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G032082P07AtanDown ^ 2) 5 0 q11EdgeS005G032082P07AtanH6 q11EdgeS005G032082P07AtanH5 q11EdgeS005G032082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_50fe6ee352b65e69 : q11EdgeS005G032082P07AtanH4 = N3.frac (3303129118228625787196655) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G032082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P07AtanH4_exact : hsum (-q11EdgeS005G032082P07AtanDown ^ 2) 4 2 = q11EdgeS005G032082P07AtanH4 := by
  have hBridge1 : q11EdgeS005G032082P07AtanDown = N3.frac (48781697059) (549755813888) := by simp only [q11EdgeS005G032082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48781697059 : Int) * (48781697059 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2379653967956049249481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G032082P07AtanDown * q11EdgeS005G032082P07AtanDown) = N3.frac (2379653967956049249481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P07AtanDown ^ 2) = (q11EdgeS005G032082P07AtanDown * q11EdgeS005G032082P07AtanDown) := pow_two q11EdgeS005G032082P07AtanDown
  have hBridge8 : (q11EdgeS005G032082P07AtanDown ^ 2) = N3.frac (2379653967956049249481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082P07AtanDown ^ 2)) = N3.frac (-2379653967956049249481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2379653967956049249481) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082P07AtanH4 = N3.frac (3303129118228625787196655) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_50fe6ee352b65e69
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G032082P07AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G032082P07AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2379653967956049249481 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2379653967956049249481 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G032082P07AtanDown ^ 2)) * q11EdgeS005G032082P07AtanH5) = N3.frac (-2379653967956049249481) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2379653967956049249481 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3303129118228625787196655 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G032082P07AtanDown ^ 2)) * q11EdgeS005G032082P07AtanH5)) = N3.frac (3303129118228625787196655) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3303129118228625787196655 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3303129118228625787196655 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G032082P07AtanDown ^ 2)) * q11EdgeS005G032082P07AtanH5)) = q11EdgeS005G032082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G032082P07AtanDown ^ 2) 4 1 q11EdgeS005G032082P07AtanH5 q11EdgeS005G032082P07AtanH4 q11EdgeS005G032082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_bc8f07d5214e02f1 : q11EdgeS005G032082P07AtanH3 = N3.frac (8988019250794914398012123572272702935299156807279) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G032082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P07AtanH3_exact : hsum (-q11EdgeS005G032082P07AtanDown ^ 2) 3 3 = q11EdgeS005G032082P07AtanH3 := by
  have hBridge1 : q11EdgeS005G032082P07AtanDown = N3.frac (48781697059) (549755813888) := by simp only [q11EdgeS005G032082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48781697059 : Int) * (48781697059 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2379653967956049249481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G032082P07AtanDown * q11EdgeS005G032082P07AtanDown) = N3.frac (2379653967956049249481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P07AtanDown ^ 2) = (q11EdgeS005G032082P07AtanDown * q11EdgeS005G032082P07AtanDown) := pow_two q11EdgeS005G032082P07AtanDown
  have hBridge8 : (q11EdgeS005G032082P07AtanDown ^ 2) = N3.frac (2379653967956049249481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082P07AtanDown ^ 2)) = N3.frac (-2379653967956049249481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2379653967956049249481) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082P07AtanH3 = N3.frac (8988019250794914398012123572272702935299156807279) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_bc8f07d5214e02f1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G032082P07AtanH4 = N3.frac (3303129118228625787196655) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_50fe6ee352b65e69
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2379653967956049249481 : Int) * (3303129118228625787196655 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-7860304312863915481882332879899749831703686055 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G032082P07AtanDown ^ 2)) * q11EdgeS005G032082P07AtanH4) = N3.frac (-7860304312863915481882332879899749831703686055) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-7860304312863915481882332879899749831703686055 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8988019250794914398012123572272702935299156807279 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G032082P07AtanDown ^ 2)) * q11EdgeS005G032082P07AtanH4)) = N3.frac (8988019250794914398012123572272702935299156807279) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8988019250794914398012123572272702935299156807279 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8988019250794914398012123572272702935299156807279 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G032082P07AtanDown ^ 2)) * q11EdgeS005G032082P07AtanH4)) = q11EdgeS005G032082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G032082P07AtanDown ^ 2) 3 2 q11EdgeS005G032082P07AtanH4 q11EdgeS005G032082P07AtanH3 q11EdgeS005G032082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_84a37aa4c0a7174c : q11EdgeS005G032082P07AtanH2 = N3.frac (19024698994932345443720652127253294152167436425201548773942496047832787517) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G032082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P07AtanH2_exact : hsum (-q11EdgeS005G032082P07AtanDown ^ 2) 2 4 = q11EdgeS005G032082P07AtanH2 := by
  have hBridge1 : q11EdgeS005G032082P07AtanDown = N3.frac (48781697059) (549755813888) := by simp only [q11EdgeS005G032082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48781697059 : Int) * (48781697059 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2379653967956049249481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G032082P07AtanDown * q11EdgeS005G032082P07AtanDown) = N3.frac (2379653967956049249481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P07AtanDown ^ 2) = (q11EdgeS005G032082P07AtanDown * q11EdgeS005G032082P07AtanDown) := pow_two q11EdgeS005G032082P07AtanDown
  have hBridge8 : (q11EdgeS005G032082P07AtanDown ^ 2) = N3.frac (2379653967956049249481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082P07AtanDown ^ 2)) = N3.frac (-2379653967956049249481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2379653967956049249481) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082P07AtanH2 = N3.frac (19024698994932345443720652127253294152167436425201548773942496047832787517) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_84a37aa4c0a7174c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G032082P07AtanH3 = N3.frac (8988019250794914398012123572272702935299156807279) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_bc8f07d5214e02f1
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2379653967956049249481 : Int) * (8988019250794914398012123572272702935299156807279 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-21388375674219475009698224595724080405407529130952551393604220107772199 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G032082P07AtanDown ^ 2)) * q11EdgeS005G032082P07AtanH3) = N3.frac (-21388375674219475009698224595724080405407529130952551393604220107772199) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-21388375674219475009698224595724080405407529130952551393604220107772199 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19024698994932345443720652127253294152167436425201548773942496047832787517 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G032082P07AtanDown ^ 2)) * q11EdgeS005G032082P07AtanH3)) = N3.frac (19024698994932345443720652127253294152167436425201548773942496047832787517) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19024698994932345443720652127253294152167436425201548773942496047832787517 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19024698994932345443720652127253294152167436425201548773942496047832787517 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G032082P07AtanDown ^ 2)) * q11EdgeS005G032082P07AtanH3)) = q11EdgeS005G032082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G032082P07AtanDown ^ 2) 2 3 q11EdgeS005G032082P07AtanH3 q11EdgeS005G032082P07AtanH2 q11EdgeS005G032082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_fae6cbc8ee9f6c44 : q11EdgeS005G032082P07AtanH1 = N3.frac (9591700559268833317878193109423873504921667254508688721291286159792061749780894881427698982642203) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G032082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P07AtanH1_exact : hsum (-q11EdgeS005G032082P07AtanDown ^ 2) 1 5 = q11EdgeS005G032082P07AtanH1 := by
  have hBridge1 : q11EdgeS005G032082P07AtanDown = N3.frac (48781697059) (549755813888) := by simp only [q11EdgeS005G032082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48781697059 : Int) * (48781697059 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2379653967956049249481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G032082P07AtanDown * q11EdgeS005G032082P07AtanDown) = N3.frac (2379653967956049249481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P07AtanDown ^ 2) = (q11EdgeS005G032082P07AtanDown * q11EdgeS005G032082P07AtanDown) := pow_two q11EdgeS005G032082P07AtanDown
  have hBridge8 : (q11EdgeS005G032082P07AtanDown ^ 2) = N3.frac (2379653967956049249481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082P07AtanDown ^ 2)) = N3.frac (-2379653967956049249481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2379653967956049249481) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082P07AtanH1 = N3.frac (9591700559268833317878193109423873504921667254508688721291286159792061749780894881427698982642203) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_fae6cbc8ee9f6c44
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G032082P07AtanH2 = N3.frac (19024698994932345443720652127253294152167436425201548773942496047832787517) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_84a37aa4c0a7174c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2379653967956049249481 : Int) * (19024698994932345443720652127253294152167436425201548773942496047832787517 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-45272200452460217927471228958285449633503539717615768118217969249593653643479475121211995528677 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G032082P07AtanDown ^ 2)) * q11EdgeS005G032082P07AtanH2) = N3.frac (-45272200452460217927471228958285449633503539717615768118217969249593653643479475121211995528677) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-45272200452460217927471228958285449633503539717615768118217969249593653643479475121211995528677 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9591700559268833317878193109423873504921667254508688721291286159792061749780894881427698982642203 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G032082P07AtanDown ^ 2)) * q11EdgeS005G032082P07AtanH2)) = N3.frac (9591700559268833317878193109423873504921667254508688721291286159792061749780894881427698982642203) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9591700559268833317878193109423873504921667254508688721291286159792061749780894881427698982642203 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9591700559268833317878193109423873504921667254508688721291286159792061749780894881427698982642203 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G032082P07AtanDown ^ 2)) * q11EdgeS005G032082P07AtanH2)) = q11EdgeS005G032082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G032082P07AtanDown ^ 2) 1 4 q11EdgeS005G032082P07AtanH2 q11EdgeS005G032082P07AtanH1 q11EdgeS005G032082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_36656354d760eb31 : q11EdgeS005G032082P07AtanH0 = N3.frac (8714963965817129374169713862300543278122348861139287612394256333187465900690991954026928634007971003896588656705933069517) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G032082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P07AtanH0_exact : hsum (-q11EdgeS005G032082P07AtanDown ^ 2) 0 6 = q11EdgeS005G032082P07AtanH0 := by
  have hBridge1 : q11EdgeS005G032082P07AtanDown = N3.frac (48781697059) (549755813888) := by simp only [q11EdgeS005G032082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48781697059 : Int) * (48781697059 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2379653967956049249481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G032082P07AtanDown * q11EdgeS005G032082P07AtanDown) = N3.frac (2379653967956049249481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P07AtanDown ^ 2) = (q11EdgeS005G032082P07AtanDown * q11EdgeS005G032082P07AtanDown) := pow_two q11EdgeS005G032082P07AtanDown
  have hBridge8 : (q11EdgeS005G032082P07AtanDown ^ 2) = N3.frac (2379653967956049249481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082P07AtanDown ^ 2)) = N3.frac (-2379653967956049249481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2379653967956049249481) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082P07AtanH0 = N3.frac (8714963965817129374169713862300543278122348861139287612394256333187465900690991954026928634007971003896588656705933069517) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_36656354d760eb31
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G032082P07AtanH1 = N3.frac (9591700559268833317878193109423873504921667254508688721291286159792061749780894881427698982642203) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_fae6cbc8ee9f6c44
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2379653967956049249481 : Int) * (9591700559268833317878193109423873504921667254508688721291286159792061749780894881427698982642203 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-22824928295310335945286070307304519292134119479129840689957212138065359356229471160299050675307888608689166424506446643 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G032082P07AtanDown ^ 2)) * q11EdgeS005G032082P07AtanH1) = N3.frac (-22824928295310335945286070307304519292134119479129840689957212138065359356229471160299050675307888608689166424506446643) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-22824928295310335945286070307304519292134119479129840689957212138065359356229471160299050675307888608689166424506446643 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8714963965817129374169713862300543278122348861139287612394256333187465900690991954026928634007971003896588656705933069517 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G032082P07AtanDown ^ 2)) * q11EdgeS005G032082P07AtanH1)) = N3.frac (8714963965817129374169713862300543278122348861139287612394256333187465900690991954026928634007971003896588656705933069517) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8714963965817129374169713862300543278122348861139287612394256333187465900690991954026928634007971003896588656705933069517 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8714963965817129374169713862300543278122348861139287612394256333187465900690991954026928634007971003896588656705933069517 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G032082P07AtanDown ^ 2)) * q11EdgeS005G032082P07AtanH1)) = q11EdgeS005G032082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G032082P07AtanDown ^ 2) 0 5 q11EdgeS005G032082P07AtanH1 q11EdgeS005G032082P07AtanH0 q11EdgeS005G032082P07AtanH1_exact hBridge33
theorem q11EdgeS005G032082P07AtanP0_exact : (q11EdgeS005G032082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G032082P07AtanP0 := by
  have hBridge1 : q11EdgeS005G032082P07AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G032082P07AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G032082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a753a1e2ff6f790f : q11EdgeS005G032082P07AtanP1 = N3.frac (2379653967956049249481) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G032082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P07AtanP1_exact : (q11EdgeS005G032082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G032082P07AtanP1 := by
  have hBridge1 : q11EdgeS005G032082P07AtanP1 = N3.frac (2379653967956049249481) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a753a1e2ff6f790f
  have hBridge2 : q11EdgeS005G032082P07AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G032082P07AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082P07AtanDown = N3.frac (48781697059) (549755813888) := by simp only [q11EdgeS005G032082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48781697059 : Int) * (48781697059 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2379653967956049249481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G032082P07AtanDown * q11EdgeS005G032082P07AtanDown) = N3.frac (2379653967956049249481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P07AtanDown ^ 2) = (q11EdgeS005G032082P07AtanDown * q11EdgeS005G032082P07AtanDown) := pow_two q11EdgeS005G032082P07AtanDown
  have hBridge10 : (q11EdgeS005G032082P07AtanDown ^ 2) = N3.frac (2379653967956049249481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2379653967956049249481 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2379653967956049249481 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G032082P07AtanP0 * (q11EdgeS005G032082P07AtanDown ^ 2)) = N3.frac (2379653967956049249481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2379653967956049249481 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2379653967956049249481 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082P07AtanP0 * (q11EdgeS005G032082P07AtanDown ^ 2)) = q11EdgeS005G032082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P07AtanDown ^ 2) 0 q11EdgeS005G032082P07AtanP0 q11EdgeS005G032082P07AtanP1 q11EdgeS005G032082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c45d4eb23842bad8 : q11EdgeS005G032082P07AtanP2 = N3.frac (5662753007208969868263698849687183378769361) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G032082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P07AtanP2_exact : (q11EdgeS005G032082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G032082P07AtanP2 := by
  have hBridge1 : q11EdgeS005G032082P07AtanP2 = N3.frac (5662753007208969868263698849687183378769361) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c45d4eb23842bad8
  have hBridge2 : q11EdgeS005G032082P07AtanP1 = N3.frac (2379653967956049249481) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a753a1e2ff6f790f
  have hBridge3 : q11EdgeS005G032082P07AtanDown = N3.frac (48781697059) (549755813888) := by simp only [q11EdgeS005G032082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48781697059 : Int) * (48781697059 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2379653967956049249481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G032082P07AtanDown * q11EdgeS005G032082P07AtanDown) = N3.frac (2379653967956049249481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P07AtanDown ^ 2) = (q11EdgeS005G032082P07AtanDown * q11EdgeS005G032082P07AtanDown) := pow_two q11EdgeS005G032082P07AtanDown
  have hBridge10 : (q11EdgeS005G032082P07AtanDown ^ 2) = N3.frac (2379653967956049249481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2379653967956049249481 : Int) * (2379653967956049249481 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (5662753007208969868263698849687183378769361 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G032082P07AtanP1 * (q11EdgeS005G032082P07AtanDown ^ 2)) = N3.frac (5662753007208969868263698849687183378769361) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5662753007208969868263698849687183378769361 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (5662753007208969868263698849687183378769361 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082P07AtanP1 * (q11EdgeS005G032082P07AtanDown ^ 2)) = q11EdgeS005G032082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P07AtanDown ^ 2) 1 q11EdgeS005G032082P07AtanP1 q11EdgeS005G032082P07AtanP2 q11EdgeS005G032082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e0e1ae2ec3c2b004 : q11EdgeS005G032082P07AtanP3 = N3.frac (13475392663159875507535589794836095362185408182602352333447951641) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G032082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P07AtanP3_exact : (q11EdgeS005G032082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G032082P07AtanP3 := by
  have hBridge1 : q11EdgeS005G032082P07AtanP3 = N3.frac (13475392663159875507535589794836095362185408182602352333447951641) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e0e1ae2ec3c2b004
  have hBridge2 : q11EdgeS005G032082P07AtanP2 = N3.frac (5662753007208969868263698849687183378769361) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c45d4eb23842bad8
  have hBridge3 : q11EdgeS005G032082P07AtanDown = N3.frac (48781697059) (549755813888) := by simp only [q11EdgeS005G032082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48781697059 : Int) * (48781697059 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2379653967956049249481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G032082P07AtanDown * q11EdgeS005G032082P07AtanDown) = N3.frac (2379653967956049249481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P07AtanDown ^ 2) = (q11EdgeS005G032082P07AtanDown * q11EdgeS005G032082P07AtanDown) := pow_two q11EdgeS005G032082P07AtanDown
  have hBridge10 : (q11EdgeS005G032082P07AtanDown ^ 2) = N3.frac (2379653967956049249481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5662753007208969868263698849687183378769361 : Int) * (2379653967956049249481 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (13475392663159875507535589794836095362185408182602352333447951641 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G032082P07AtanP2 * (q11EdgeS005G032082P07AtanDown ^ 2)) = N3.frac (13475392663159875507535589794836095362185408182602352333447951641) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13475392663159875507535589794836095362185408182602352333447951641 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (13475392663159875507535589794836095362185408182602352333447951641 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082P07AtanP2 * (q11EdgeS005G032082P07AtanDown ^ 2)) = q11EdgeS005G032082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P07AtanDown ^ 2) 2 q11EdgeS005G032082P07AtanP2 q11EdgeS005G032082P07AtanP3 q11EdgeS005G032082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5b6feb085e6e8192 : q11EdgeS005G032082P07AtanP4 = N3.frac (32066771620654231548808977465859225026664540111669852474767740060387853066354832348321) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G032082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P07AtanP4_exact : (q11EdgeS005G032082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G032082P07AtanP4 := by
  have hBridge1 : q11EdgeS005G032082P07AtanP4 = N3.frac (32066771620654231548808977465859225026664540111669852474767740060387853066354832348321) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5b6feb085e6e8192
  have hBridge2 : q11EdgeS005G032082P07AtanP3 = N3.frac (13475392663159875507535589794836095362185408182602352333447951641) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e0e1ae2ec3c2b004
  have hBridge3 : q11EdgeS005G032082P07AtanDown = N3.frac (48781697059) (549755813888) := by simp only [q11EdgeS005G032082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48781697059 : Int) * (48781697059 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2379653967956049249481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G032082P07AtanDown * q11EdgeS005G032082P07AtanDown) = N3.frac (2379653967956049249481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P07AtanDown ^ 2) = (q11EdgeS005G032082P07AtanDown * q11EdgeS005G032082P07AtanDown) := pow_two q11EdgeS005G032082P07AtanDown
  have hBridge10 : (q11EdgeS005G032082P07AtanDown ^ 2) = N3.frac (2379653967956049249481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13475392663159875507535589794836095362185408182602352333447951641 : Int) * (2379653967956049249481 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (32066771620654231548808977465859225026664540111669852474767740060387853066354832348321 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G032082P07AtanP3 * (q11EdgeS005G032082P07AtanDown ^ 2)) = N3.frac (32066771620654231548808977465859225026664540111669852474767740060387853066354832348321) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (32066771620654231548808977465859225026664540111669852474767740060387853066354832348321 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (32066771620654231548808977465859225026664540111669852474767740060387853066354832348321 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082P07AtanP3 * (q11EdgeS005G032082P07AtanDown ^ 2)) = q11EdgeS005G032082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P07AtanDown ^ 2) 3 q11EdgeS005G032082P07AtanP3 q11EdgeS005G032082P07AtanP4 q11EdgeS005G032082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a00656861f03e216 : q11EdgeS005G032082P07AtanP5 = N3.frac (76307820326630274181664945462291127023917707042508713222403802426482462482488695569159435398456872820471401) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G032082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P07AtanP5_exact : (q11EdgeS005G032082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G032082P07AtanP5 := by
  have hBridge1 : q11EdgeS005G032082P07AtanP5 = N3.frac (76307820326630274181664945462291127023917707042508713222403802426482462482488695569159435398456872820471401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a00656861f03e216
  have hBridge2 : q11EdgeS005G032082P07AtanP4 = N3.frac (32066771620654231548808977465859225026664540111669852474767740060387853066354832348321) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5b6feb085e6e8192
  have hBridge3 : q11EdgeS005G032082P07AtanDown = N3.frac (48781697059) (549755813888) := by simp only [q11EdgeS005G032082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48781697059 : Int) * (48781697059 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2379653967956049249481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G032082P07AtanDown * q11EdgeS005G032082P07AtanDown) = N3.frac (2379653967956049249481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P07AtanDown ^ 2) = (q11EdgeS005G032082P07AtanDown * q11EdgeS005G032082P07AtanDown) := pow_two q11EdgeS005G032082P07AtanDown
  have hBridge10 : (q11EdgeS005G032082P07AtanDown ^ 2) = N3.frac (2379653967956049249481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (32066771620654231548808977465859225026664540111669852474767740060387853066354832348321 : Int) * (2379653967956049249481 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (76307820326630274181664945462291127023917707042508713222403802426482462482488695569159435398456872820471401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G032082P07AtanP4 * (q11EdgeS005G032082P07AtanDown ^ 2)) = N3.frac (76307820326630274181664945462291127023917707042508713222403802426482462482488695569159435398456872820471401) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (76307820326630274181664945462291127023917707042508713222403802426482462482488695569159435398456872820471401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (76307820326630274181664945462291127023917707042508713222403802426482462482488695569159435398456872820471401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082P07AtanP4 * (q11EdgeS005G032082P07AtanDown ^ 2)) = q11EdgeS005G032082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P07AtanDown ^ 2) 4 q11EdgeS005G032082P07AtanP4 q11EdgeS005G032082P07AtanP5 q11EdgeS005G032082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c376e71eb9de9a23 : q11EdgeS005G032082P07AtanP6 = N3.frac (181586207426343002051502536043333751891596904023191858006055445159745434046942057378997630805379691428373645645255717578674592881) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G032082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P07AtanP6_exact : (q11EdgeS005G032082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G032082P07AtanP6 := by
  have hBridge1 : q11EdgeS005G032082P07AtanP6 = N3.frac (181586207426343002051502536043333751891596904023191858006055445159745434046942057378997630805379691428373645645255717578674592881) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c376e71eb9de9a23
  have hBridge2 : q11EdgeS005G032082P07AtanP5 = N3.frac (76307820326630274181664945462291127023917707042508713222403802426482462482488695569159435398456872820471401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a00656861f03e216
  have hBridge3 : q11EdgeS005G032082P07AtanDown = N3.frac (48781697059) (549755813888) := by simp only [q11EdgeS005G032082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48781697059 : Int) * (48781697059 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2379653967956049249481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G032082P07AtanDown * q11EdgeS005G032082P07AtanDown) = N3.frac (2379653967956049249481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P07AtanDown ^ 2) = (q11EdgeS005G032082P07AtanDown * q11EdgeS005G032082P07AtanDown) := pow_two q11EdgeS005G032082P07AtanDown
  have hBridge10 : (q11EdgeS005G032082P07AtanDown ^ 2) = N3.frac (2379653967956049249481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (76307820326630274181664945462291127023917707042508713222403802426482462482488695569159435398456872820471401 : Int) * (2379653967956049249481 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (181586207426343002051502536043333751891596904023191858006055445159745434046942057378997630805379691428373645645255717578674592881 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G032082P07AtanP5 * (q11EdgeS005G032082P07AtanDown ^ 2)) = N3.frac (181586207426343002051502536043333751891596904023191858006055445159745434046942057378997630805379691428373645645255717578674592881) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (181586207426343002051502536043333751891596904023191858006055445159745434046942057378997630805379691428373645645255717578674592881 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (181586207426343002051502536043333751891596904023191858006055445159745434046942057378997630805379691428373645645255717578674592881 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082P07AtanP5 * (q11EdgeS005G032082P07AtanDown ^ 2)) = q11EdgeS005G032082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P07AtanDown ^ 2) 5 q11EdgeS005G032082P07AtanP5 q11EdgeS005G032082P07AtanP6 q11EdgeS005G032082P07AtanP5_exact hBridge19
def q11EdgeS005G032082P07AtanSeries : QI := ⟨((1670342435774056121540705035184288717297371029629464173853352151819066496583547127466080237561835222953503389089959545593304955717672217073975980530737188981 : Rat) / (45045 * 2 ^ 507)), ((1670342435791282933284101172690937092513294174883324840253142686179714265491975090641569886298992965271529967571926203450502444290135208568702082228849635211 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS005G032082P07AtanShifted : QI := ⟨((600239559858518227555102680450365926134145672281389818144379604961261843420614597582262601766112011905210417839619650207921136486363885395812598587983486237842959138845797 : Rat) / (4295825958251953125 * 2 ^ 507)), ((600239559860161104350026778157104864762611099919121566970936744019130256524638562202139232313928686618455247515010338928954812766215191643978712505936639329054499263974299 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G032082P07AtanPositive : QI := ⟨((2227076477549567524797064118799120532811782554125303061677474184529773204679548651251059735911155218592320732221055712634793870761584136408646259659421630219710749726766181 : Rat) / (4295825958251953125 * 2 ^ 507)), ((2227076477551210401600987842966594439124253360784860933783547842201167609814961462286701158137380619216497989954846081089644788904626723381825202637501089922866087674481563 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G032082P07AtanValue : QI := ⟨((-1360443399345 : Rat) / 1099511627776), ((-1360443399343 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_cf45852cd847d4ef : q11EdgeS005G032082P07AtanSeries.lo = N3.frac (1670342435774056121540705035184288717297371029629464173853352151819066496583547127466080237561835222953503389089959545593304955717672217073975980530737188981) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G032082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2c2d6f0b9c9a9561 : q11EdgeS005G032082P07AtanSeries.hi = N3.frac (1670342435791282933284101172690937092513294174883324840253142686179714265491975090641569886298992965271529967571926203450502444290135208568702082228849635211) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G032082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P07AtanSeries_exact : atser q11EdgeS005G032082P07AtanRatio = q11EdgeS005G032082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G032082P07AtanRatio q11EdgeS005G032082P07AtanDown q11EdgeS005G032082P07AtanUp q11EdgeS005G032082P07AtanH0 q11EdgeS005G032082P07AtanP6 q11EdgeS005G032082P07AtanSeries
    q11EdgeS005G032082P07AtanDown_exact q11EdgeS005G032082P07AtanUp_exact q11EdgeS005G032082P07AtanH0_exact q11EdgeS005G032082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082P07AtanDown = N3.frac (48781697059) (549755813888) := by simp only [q11EdgeS005G032082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G032082P07AtanUp = N3.frac (97563394119) (1099511627776) := by simp only [q11EdgeS005G032082P07AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G032082P07AtanH0 = N3.frac (8714963965817129374169713862300543278122348861139287612394256333187465900690991954026928634007971003896588656705933069517) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_36656354d760eb31
  have hBridge7 : q11EdgeS005G032082P07AtanP6 = N3.frac (181586207426343002051502536043333751891596904023191858006055445159745434046942057378997630805379691428373645645255717578674592881) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c376e71eb9de9a23
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 549755813888 ≤ (48781697059 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G032082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (48781697059 : Int) * (8714963965817129374169713862300543278122348861139287612394256333187465900690991954026928634007971003896588656705933069517 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (425130732060592436523757241283457943004483204481610385910888026117143129423400548271548087752389526503339496414964575845108281450503 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G032082P07AtanDown * q11EdgeS005G032082P07AtanH0) = N3.frac (425130732060592436523757241283457943004483204481610385910888026117143129423400548271548087752389526503339496414964575845108281450503) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (48781697059 : Int) * (181586207426343002051502536043333751891596904023191858006055445159745434046942057378997630805379691428373645645255717578674592881 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (8858083360764600382301012229036135581205748379801643527486740513340089625236391828388457975026758294729822178926278995510564988661100036979 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G032082P07AtanDown * q11EdgeS005G032082P07AtanP6) = N3.frac (8858083360764600382301012229036135581205748379801643527486740513340089625236391828388457975026758294729822178926278995510564988661100036979) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (8858083360764600382301012229036135581205748379801643527486740513340089625236391828388457975026758294729822178926278995510564988661100036979 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (8858083360764600382301012229036135581205748379801643527486740513340089625236391828388457975026758294729822178926278995510564988661100036979 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G032082P07AtanDown * q11EdgeS005G032082P07AtanP6) / (13 : Rat)) = N3.frac (8858083360764600382301012229036135581205748379801643527486740513340089625236391828388457975026758294729822178926278995510564988661100036979) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((425130732060592436523757241283457943004483204481610385910888026117143129423400548271548087752389526503339496414964575845108281450503 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (8858083360764600382301012229036135581205748379801643527486740513340089625236391828388457975026758294729822178926278995510564988661100036979 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1670342435774056121540705035184288717297371029629464173853352151819066496583547127466080237561835222953503389089959545593304955717672217073975980530737188981 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G032082P07AtanDown * q11EdgeS005G032082P07AtanH0) - ((q11EdgeS005G032082P07AtanDown * q11EdgeS005G032082P07AtanP6) / (13 : Rat))) = N3.frac (1670342435774056121540705035184288717297371029629464173853352151819066496583547127466080237561835222953503389089959545593304955717672217073975980530737188981) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((425130732060592436523757241283457943004483204481610385910888026117143129423400548271548087752389526503339496414964575845108281450503 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (8858083360764600382301012229036135581205748379801643527486740513340089625236391828388457975026758294729822178926278995510564988661100036979 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1670342435774117508058395133864938063312118250049041929689624177208711979695304574287183125757205954967270324524942023261004914831111105289347401953993453451 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G032082P07AtanDown * q11EdgeS005G032082P07AtanH0) + ((q11EdgeS005G032082P07AtanDown * q11EdgeS005G032082P07AtanP6) / (13 : Rat))) = N3.frac (1670342435774117508058395133864938063312118250049041929689624177208711979695304574287183125757205954967270324524942023261004914831111105289347401953993453451) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((97563394119 : Int) * 549755813888 - (48781697059 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge43 : (q11EdgeS005G032082P07AtanUp - q11EdgeS005G032082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1670342435774117508058395133864938063312118250049041929689624177208711979695304574287183125757205954967270324524942023261004914831111105289347401953993453451 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1670342435791282933284101172690937092513294174883324840253142686179714265491975090641569886298992965271529967571926203450502444290135208568702082228849635211 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G032082P07AtanDown * q11EdgeS005G032082P07AtanH0) + ((q11EdgeS005G032082P07AtanDown * q11EdgeS005G032082P07AtanP6) / (13 : Rat))) + (q11EdgeS005G032082P07AtanUp - q11EdgeS005G032082P07AtanDown)) = N3.frac (1670342435791282933284101172690937092513294174883324840253142686179714265491975090641569886298992965271529967571926203450502444290135208568702082228849635211) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G032082P07AtanSeries.lo = N3.frac (1670342435774056121540705035184288717297371029629464173853352151819066496583547127466080237561835222953503389089959545593304955717672217073975980530737188981) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cf45852cd847d4ef
  have hBridge52 : q11EdgeS005G032082P07AtanSeries.hi = N3.frac (1670342435791282933284101172690937092513294174883324840253142686179714265491975090641569886298992965271529967571926203450502444290135208568702082228849635211) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2c2d6f0b9c9a9561
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1670342435774056121540705035184288717297371029629464173853352151819066496583547127466080237561835222953503389089959545593304955717672217073975980530737188981 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1670342435774056121540705035184288717297371029629464173853352151819066496583547127466080237561835222953503389089959545593304955717672217073975980530737188981 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G032082P07AtanDown * q11EdgeS005G032082P07AtanH0) - ((q11EdgeS005G032082P07AtanDown * q11EdgeS005G032082P07AtanP6) / (13 : Rat))) = q11EdgeS005G032082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1670342435791282933284101172690937092513294174883324840253142686179714265491975090641569886298992965271529967571926203450502444290135208568702082228849635211 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1670342435791282933284101172690937092513294174883324840253142686179714265491975090641569886298992965271529967571926203450502444290135208568702082228849635211 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G032082P07AtanDown * q11EdgeS005G032082P07AtanH0) + ((q11EdgeS005G032082P07AtanDown * q11EdgeS005G032082P07AtanP6) / (13 : Rat))) + (q11EdgeS005G032082P07AtanUp - q11EdgeS005G032082P07AtanDown)) = q11EdgeS005G032082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_4d8a65d48d86dd8a : q11EdgeS005G032082P07AtanShifted.lo = N3.frac (600239559858518227555102680450365926134145672281389818144379604961261843420614597582262601766112011905210417839619650207921136486363885395812598587983486237842959138845797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G032082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2ce64b8d553bc57f : q11EdgeS005G032082P07AtanShifted.hi = N3.frac (600239559860161104350026778157104864762611099919121566970936744019130256524638562202139232313928686618455247515010338928954812766215191643978712505936639329054499263974299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G032082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P07AtanShifted_exact : atanS q11EdgeS005G032082P07AtanReduced = q11EdgeS005G032082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G032082P07AtanReduced q11EdgeS005G032082P07AtanRatio q11EdgeS005G032082P07AtanIndex q11EdgeS005G032082P07AtanSeries q11EdgeS005G032082P07AtanShifted
    q11EdgeS005G032082P07AtanIndex_exact q11EdgeS005G032082P07AtanRatio_exact q11EdgeS005G032082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G032082P07AtanSeries.lo = N3.frac (1670342435774056121540705035184288717297371029629464173853352151819066496583547127466080237561835222953503389089959545593304955717672217073975980530737188981) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cf45852cd847d4ef
  have hBridge9 : q11EdgeS005G032082P07AtanSeries.hi = N3.frac (1670342435791282933284101172690937092513294174883324840253142686179714265491975090641569886298992965271529967571926203450502444290135208568702082228849635211) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2c2d6f0b9c9a9561
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1670342435774056121540705035184288717297371029629464173853352151819066496583547127466080237561835222953503389089959545593304955717672217073975980530737188981 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (600239559858518227555102680450365926134145672281389818144379604961261843420614597582262601766112011905210417839619650207921136486363885395812598587983486237842959138845797 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G032082P07AtanSeries.lo) = N3.frac (600239559858518227555102680450365926134145672281389818144379604961261843420614597582262601766112011905210417839619650207921136486363885395812598587983486237842959138845797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1670342435791282933284101172690937092513294174883324840253142686179714265491975090641569886298992965271529967571926203450502444290135208568702082228849635211 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (600239559860161104350026778157104864762611099919121566970936744019130256524638562202139232313928686618455247515010338928954812766215191643978712505936639329054499263974299 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G032082P07AtanSeries.hi) = N3.frac (600239559860161104350026778157104864762611099919121566970936744019130256524638562202139232313928686618455247515010338928954812766215191643978712505936639329054499263974299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G032082P07AtanShifted.lo = N3.frac (600239559858518227555102680450365926134145672281389818144379604961261843420614597582262601766112011905210417839619650207921136486363885395812598587983486237842959138845797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4d8a65d48d86dd8a
  have hBridge21 : q11EdgeS005G032082P07AtanShifted.hi = N3.frac (600239559860161104350026778157104864762611099919121566970936744019130256524638562202139232313928686618455247515010338928954812766215191643978712505936639329054499263974299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2ce64b8d553bc57f
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (600239559858518227555102680450365926134145672281389818144379604961261843420614597582262601766112011905210417839619650207921136486363885395812598587983486237842959138845797 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (600239559858518227555102680450365926134145672281389818144379604961261843420614597582262601766112011905210417839619650207921136486363885395812598587983486237842959138845797 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G032082P07AtanSeries.lo) = q11EdgeS005G032082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (600239559860161104350026778157104864762611099919121566970936744019130256524638562202139232313928686618455247515010338928954812766215191643978712505936639329054499263974299 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (600239559860161104350026778157104864762611099919121566970936744019130256524638562202139232313928686618455247515010338928954812766215191643978712505936639329054499263974299 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G032082P07AtanSeries.hi) = q11EdgeS005G032082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G032082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_50b54c093876ebc5 : q11EdgeS005G032082P07AtanPositive.lo = N3.frac (2227076477549567524797064118799120532811782554125303061677474184529773204679548651251059735911155218592320732221055712634793870761584136408646259659421630219710749726766181) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G032082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_657f22d427441a3c : q11EdgeS005G032082P07AtanPositive.hi = N3.frac (2227076477551210401600987842966594439124253360784860933783547842201167609814961462286701158137380619216497989954846081089644788904626723381825202637501089922866087674481563) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G032082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P07AtanPositive_exact : atanP q11EdgeS005G032082P07AtanMagnitude = q11EdgeS005G032082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G032082P07AtanMagnitude q11EdgeS005G032082P07AtanReduced q11EdgeS005G032082P07AtanShifted q11EdgeS005G032082P07AtanPositive
    q11EdgeS005G032082P07AtanReduced_exact q11EdgeS005G032082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082P07AtanMagnitude = N3.frac (887624519501224276493) (307489202403750000000) := by simp only [q11EdgeS005G032082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (307489202403750000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 307489202403750000000 < (887624519501224276493 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G032082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G032082P07AtanShifted.lo = N3.frac (600239559858518227555102680450365926134145672281389818144379604961261843420614597582262601766112011905210417839619650207921136486363885395812598587983486237842959138845797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4d8a65d48d86dd8a
  have hBridge24 : q11EdgeS005G032082P07AtanShifted.hi = N3.frac (600239559860161104350026778157104864762611099919121566970936744019130256524638562202139232313928686618455247515010338928954812766215191643978712505936639329054499263974299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2ce64b8d553bc57f
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (600239559860161104350026778157104864762611099919121566970936744019130256524638562202139232313928686618455247515010338928954812766215191643978712505936639329054499263974299 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2227076477549567524797064118799120532811782554125303061677474184529773204679548651251059735911155218592320732221055712634793870761584136408646259659421630219710749726766181 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G032082P07AtanShifted.hi) = N3.frac (2227076477549567524797064118799120532811782554125303061677474184529773204679548651251059735911155218592320732221055712634793870761584136408646259659421630219710749726766181) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (600239559858518227555102680450365926134145672281389818144379604961261843420614597582262601766112011905210417839619650207921136486363885395812598587983486237842959138845797 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2227076477551210401600987842966594439124253360784860933783547842201167609814961462286701158137380619216497989954846081089644788904626723381825202637501089922866087674481563 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G032082P07AtanShifted.lo) = N3.frac (2227076477551210401600987842966594439124253360784860933783547842201167609814961462286701158137380619216497989954846081089644788904626723381825202637501089922866087674481563) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G032082P07AtanPositive.lo = N3.frac (2227076477549567524797064118799120532811782554125303061677474184529773204679548651251059735911155218592320732221055712634793870761584136408646259659421630219710749726766181) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_50b54c093876ebc5
  have hBridge46 : q11EdgeS005G032082P07AtanPositive.hi = N3.frac (2227076477551210401600987842966594439124253360784860933783547842201167609814961462286701158137380619216497989954846081089644788904626723381825202637501089922866087674481563) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_657f22d427441a3c
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (2227076477549567524797064118799120532811782554125303061677474184529773204679548651251059735911155218592320732221055712634793870761584136408646259659421630219710749726766181 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2227076477549567524797064118799120532811782554125303061677474184529773204679548651251059735911155218592320732221055712634793870761584136408646259659421630219710749726766181 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G032082P07AtanShifted.hi) = q11EdgeS005G032082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2227076477551210401600987842966594439124253360784860933783547842201167609814961462286701158137380619216497989954846081089644788904626723381825202637501089922866087674481563 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2227076477551210401600987842966594439124253360784860933783547842201167609814961462286701158137380619216497989954846081089644788904626723381825202637501089922866087674481563 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G032082P07AtanShifted.lo) = q11EdgeS005G032082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G032082P07AtanValue_exact : atanI q11EdgeS005G032082P07AtanArgument = q11EdgeS005G032082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G032082P07AtanArgument q11EdgeS005G032082P07AtanMagnitude q11EdgeS005G032082P07AtanPositive q11EdgeS005G032082P07AtanValue
    q11EdgeS005G032082P07AtanMagnitude_exact q11EdgeS005G032082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082P07AtanArgument = N3.frac (-887624519501224276493) (307489202403750000000) := by simp only [q11EdgeS005G032082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (307489202403750000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-887624519501224276493 : Int) * 1 < (0 : Int) * 307489202403750000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G032082P07AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G032082P07AtanPositive.lo = N3.frac (2227076477549567524797064118799120532811782554125303061677474184529773204679548651251059735911155218592320732221055712634793870761584136408646259659421630219710749726766181) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_50b54c093876ebc5
  have hBridge10 : q11EdgeS005G032082P07AtanPositive.hi = N3.frac (2227076477551210401600987842966594439124253360784860933783547842201167609814961462286701158137380619216497989954846081089644788904626723381825202637501089922866087674481563) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_657f22d427441a3c
  have hBridge11 : (-q11EdgeS005G032082P07AtanPositive.hi) = N3.frac (-2227076477551210401600987842966594439124253360784860933783547842201167609814961462286701158137380619216497989954846081089644788904626723381825202637501089922866087674481563) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (2227076477551210401600987842966594439124253360784860933783547842201167609814961462286701158137380619216497989954846081089644788904626723381825202637501089922866087674481563) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-1360443399345 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (-2227076477551210401600987842966594439124253360784860933783547842201167609814961462286701158137380619216497989954846081089644788904626723381825202637501089922866087674481563 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1526449564035104673869096228960885495852328897064793449256292272571512158298799691887942679120123976912564541716033432564759799294109444040977917454077657762046248969306112 rfl
  have hInt14 : (-2227076477551210401600987842966594439124253360784860933783547842201167609814961462286701158137380619216497989954846081089644788904626723381825202637501089922866087674481563 : Int) * 1099511627776 < ((-1360443399345 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 273475728111888862931979575404339160050974825640404957021477010581446177382945490298542932559811969850883830922222712437806012731151878347781647063298342237953751030693887 rfl
  have hBridge15 : (rdn (-q11EdgeS005G032082P07AtanPositive.hi)) = N3.frac (-1360443399345) 1099511627776 := root129_rdn_cert (-1360443399345 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G032082P07AtanPositive.lo) = N3.frac (-2227076477549567524797064118799120532811782554125303061677474184529773204679548651251059735911155218592320732221055712634793870761584136408646259659421630219710749726766181) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (2227076477549567524797064118799120532811782554125303061677474184529773204679548651251059735911155218592320732221055712634793870761584136408646259659421630219710749726766181) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-1360443399343 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (-2227076477549567524797064118799120532811782554125303061677474184529773204679548651251059735911155218592320732221055712634793870761584136408646259659421630219710749726766181 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1532886420805717480191285588225759158679282202183467725407575091555507386139051013910253024007051101788849067221712258427079999438880568807450177423625048037969092142956543 rfl
  have hInt19 : (-2227076477549567524797064118799120532811782554125303061677474184529773204679548651251059735911155218592320732221055712634793870761584136408646259659421630219710749726766181 : Int) * 1099511627776 ≤ (-1360443399343 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 267038871341276056609790216139465497224021520521730680870194191597450949542694168276232587672884844974599305416543886575485812586380753581309387093750951962030907857043456 rfl
  have hBridge20 : (rup (-q11EdgeS005G032082P07AtanPositive.lo)) = N3.frac (-1360443399343) 1099511627776 := root129_rup_cert (-1360443399343 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G032082P07AtanValue.lo = N3.frac (-1360443399345) (1099511627776) := by simp only [q11EdgeS005G032082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G032082P07AtanValue.hi = N3.frac (-1360443399343) (1099511627776) := by simp only [q11EdgeS005G032082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1360443399345 : Int) * 1099511627776 = (-1360443399345 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G032082P07AtanPositive.hi)) = q11EdgeS005G032082P07AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1360443399343 : Int) * 1099511627776 = (-1360443399343 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G032082P07AtanPositive.lo)) = q11EdgeS005G032082P07AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G032082P07 : EV := ⟨⟨((446175234921 : Rat) / 1099511627776), ((223087617463 : Rat) / 549755813888)⟩, ⟨((506297448475 : Rat) / 2199023255552), ((15821795265 : Rat) / 68719476736)⟩, ⟨((-1360443399345 : Rat) / 1099511627776), ((-1360443399343 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G032082P07AtU_exact : edge q11EdgeS005G032082P07U q11EdgeS005G032082Y = q11EdgeS005G032082P07 := by
  refine q11Edge082_exact q11EdgeS005G032082P07U q11EdgeS005G032082Y q11EdgeS005G032082P07LogArgument q11EdgeS005G032082P07AtanArgument q11EdgeS005G032082P07LogValue q11EdgeS005G032082P07AtanValue q11EdgeS005G032082P07
    q11EdgeS005G032082P07LogArgument_exact q11EdgeS005G032082P07AtanArgument_exact q11EdgeS005G032082P07LogValue_exact q11EdgeS005G032082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082P07U = N3.frac (-887624519501224276493) (746188456321537230625) := by simp only [q11EdgeS005G032082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (746188456321537230625 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-887624519501224276493 : Int) * 1 < (0 : Int) * 746188456321537230625 := by decide +kernel
  have hBridge19 : q11EdgeS005G032082P07U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (5213543799626461 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 5213543799626461 ≤ (2148396174000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G032082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G032082P07LogValue.lo = N3.frac (506297448475) (1099511627776) := by simp only [q11EdgeS005G032082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G032082P07LogValue.hi = N3.frac (15821795265) (34359738368) := by simp only [q11EdgeS005G032082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (506297448475 : Int) * (2199023255552 : Int) = (506297448475 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P07LogValue.lo) = N3.frac (506297448475) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (15821795265 : Int) * (68719476736 : Int) = (15821795265 : Int) * 2 * 34359738368 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P07LogValue.hi) = N3.frac (15821795265) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G032082P07AtanValue.lo = N3.frac (-1360443399345) (1099511627776) := by simp only [q11EdgeS005G032082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G032082P07AtanValue.hi = N3.frac (-1360443399343) (1099511627776) := by simp only [q11EdgeS005G032082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((15821795265 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-52897681471 : Int) * 68719476736 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P07LogValue.hi) - (1 : Rat)) = N3.frac (-52897681471) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (746188456321537230625 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (51277680264859629855692554240000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-887624519501224276493 : Int) * (-52897681471 : Int) * (51277680264859629855692554240000 : Int) = (46953279098425189572459146961203 : Int) * 746188456321537230625 * 68719476736 := by decide +kernel
  have hBridge47 : (q11EdgeS005G032082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P07LogValue.hi) - (1 : Rat))) = N3.frac (46953279098425189572459146961203) (51277680264859629855692554240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (5213543799626461 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (44784000231318454022438912 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (2148396174000000 : Int) * (-1360443399345 : Int) * (44784000231318454022438912 : Int) = (-22834151516377750828359375 : Int) * 5213543799626461 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G032082Y * q11EdgeS005G032082P07AtanValue.lo) = N3.frac (-22834151516377750828359375) (44784000231318454022438912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (51277680264859629855692554240000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (44784000231318454022438912 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (51277680264859629855692554240000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((46953279098425189572459146961203 : Int) * 44784000231318454022438912 + (-22834151516377750828359375 : Int) * 51277680264859629855692554240000) * (51277680264859629855692554240000 : Int) = (20808175612172664873987662586203 : Int) * 51277680264859629855692554240000 * 44784000231318454022438912 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G032082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G032082Y * q11EdgeS005G032082P07AtanValue.lo)) = N3.frac (20808175612172664873987662586203) (51277680264859629855692554240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((506297448475 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1692725807077 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1692725807077) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (746188456321537230625 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (1640885768475508155382161735680000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-887624519501224276493 : Int) * (-1692725807077 : Int) * (1640885768475508155382161735680000 : Int) = (1502504931154044188916198824140961 : Int) * 746188456321537230625 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G032082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P07LogValue.lo) - (1 : Rat))) = N3.frac (1502504931154044188916198824140961) (1640885768475508155382161735680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (5213543799626461 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (44784000231318454022438912 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (2148396174000000 : Int) * (-1360443399343 : Int) * (44784000231318454022438912 : Int) = (-22834151516344182138140625 : Int) * 5213543799626461 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G032082Y * q11EdgeS005G032082P07AtanValue.hi) = N3.frac (-22834151516344182138140625) (44784000231318454022438912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1640885768475508155382161735680000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (44784000231318454022438912 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1640885768475508155382161735680000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((1502504931154044188916198824140961 : Int) * 44784000231318454022438912 + (-22834151516344182138140625 : Int) * 1640885768475508155382161735680000) * (1640885768475508155382161735680000 : Int) = (665861619595193355374726324140961 : Int) * 1640885768475508155382161735680000 * 44784000231318454022438912 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G032082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G032082Y * q11EdgeS005G032082P07AtanValue.hi)) = N3.frac (665861619595193355374726324140961) (1640885768475508155382161735680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (51277680264859629855692554240000 : Nat) := by decide +kernel
  have hInt79 : (446175234921 : Int) * 51277680264859629855692554240000 ≤ (20808175612172664873987662586203 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (20808175612172664873987662586203 : Int) * 1099511627776 < ((446175234921 : Int)+1) * 51277680264859629855692554240000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G032082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G032082Y * q11EdgeS005G032082P07AtanValue.lo))) = N3.frac (446175234921) 1099511627776 := root129_rdn_cert (446175234921 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1640885768475508155382161735680000 : Nat) := by decide +kernel
  have hInt83 : ((446175234926 : Int)-1) * 1640885768475508155382161735680000 < (665861619595193355374726324140961 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (665861619595193355374726324140961 : Int) * 1099511627776 ≤ (446175234926 : Int) * 1640885768475508155382161735680000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G032082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G032082Y * q11EdgeS005G032082P07AtanValue.hi))) = N3.frac (446175234926) 1099511627776 := root129_rup_cert (446175234926 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G032082P07.g.lo = N3.frac (446175234921) (1099511627776) := by simp only [q11EdgeS005G032082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (446175234921 : Int) * 1099511627776 = (446175234921 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G032082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G032082Y * q11EdgeS005G032082P07AtanValue.lo))) = q11EdgeS005G032082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G032082P07.g.hi = N3.frac (223087617463) (549755813888) := by simp only [q11EdgeS005G032082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (446175234926 : Int) * 549755813888 = (223087617463 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G032082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G032082Y * q11EdgeS005G032082P07AtanValue.hi))) = q11EdgeS005G032082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G032082P07.l.lo = N3.frac (506297448475) (2199023255552) := by simp only [q11EdgeS005G032082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (506297448475 : Int) * 2199023255552 = (506297448475 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P07LogValue.lo) = q11EdgeS005G032082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G032082P07.l.hi = N3.frac (15821795265) (68719476736) := by simp only [q11EdgeS005G032082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (15821795265 : Int) * 68719476736 = (15821795265 : Int) * 68719476736 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P07LogValue.hi) = q11EdgeS005G032082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G032082P07.a.lo = N3.frac (-1360443399345) (1099511627776) := by simp only [q11EdgeS005G032082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-1360443399345 : Int) * 1099511627776 = (-1360443399345 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G032082P07AtanValue.lo = q11EdgeS005G032082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G032082P07.a.hi = N3.frac (-1360443399343) (1099511627776) := by simp only [q11EdgeS005G032082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-1360443399343 : Int) * 1099511627776 = (-1360443399343 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G032082P07AtanValue.hi = q11EdgeS005G032082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G032082P07_exact : edge (q11EdgeS005G032082X - pinnedEdge 7) q11EdgeS005G032082Y = q11EdgeS005G032082P07 := by
  rw [q11EdgeS005G032082P07U_exact]
  exact q11EdgeS005G032082P07AtU_exact

end Li2Lean.P0.Q11Data
end
